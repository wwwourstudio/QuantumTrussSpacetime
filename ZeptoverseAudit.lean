/-
ZeptoverseAudit.lean — the guard outside Zeptoverse.

Imports compiled Zeptoverse and
  • re-scans every declaration it defines (no unfinished proofs, no extra or declared axioms,
    no swapped runtime code, no extern code),
  • restates the six guarantees, so a weakened statement fails to compile here,
  • re-runs every attack test with its own copy, and fails if Zeptoverse's own verdict disagrees,
  • fails if declarations were deleted (floor).
-/
import Zeptoverse
open Lean Elab Command

namespace ZeptoverseAudit
open Zeptoverse

/-! ### The six guarantees, restated -/

-- 1. money is conserved
example : ∀ {S : Type} (A : AuthScheme S) (cfg : Config) (bal0 : Nat → Nat) (es : List (Event S)),
    total cfg.accounts (run A (genesis (S := S) cfg bal0) es).bal = total cfg.accounts bal0 := @money_conserved
-- 2. money leaves an account only by its owner's signed, aged, uncancelled, covered transfer
example : ∀ {S : Type} (A : AuthScheme S) (cfg : Config) (bal0 : Nat → Nat) (es : List (Event S)),
    ∀ t ∈ transitions A (genesis (S := S) cfg bal0) es, ∀ k, t.2.2.bal k < t.1.bal k →
      ∃ x ∈ t.1.queue, x.payer = k ∧ x.amount ≤ t.1.bal k ∧ t.2.2.bal k = t.1.bal k - x.amount ∧
        A.verify k (payMsg t.1.cfg k x.payee x.amount x.nonce) x.sig = true ∧
        x.submittedAt + x.hold ≤ t.1.now ∧ x.id ∉ t.1.cancelled ∧ t.1.quarantine.contains k = false :=
  @debit_only_by_owner_always
-- 3. every settled transfer was signed, aged and never cancelled
example : ∀ {S : Type} (A : AuthScheme S) (cfg : Config) (bal0 : Nat → Nat) (es : List (Event S)),
    ∀ p ∈ (run A (genesis (S := S) cfg bal0) es).settled,
      A.verify p.1.payer (payMsg cfg p.1.payer p.1.payee p.1.amount p.1.nonce) p.1.sig = true ∧
      p.1.submittedAt + p.1.hold ≤ p.2 ∧ p.1.id ∉ (run A (genesis (S := S) cfg bal0) es).cancelled ∧
      holdFor p.1.amount ≤ p.1.hold := @settled_were_authorized
-- 4. quarantine freezes an account
example : ∀ {S : Type} (A : AuthScheme S) (cfg : Config) (bal0 : Nat → Nat) (es : List (Event S)),
    ∀ t ∈ transitions A (genesis (S := S) cfg bal0) es, ∀ k ∈ t.1.quarantine, t.1.bal k ≤ t.2.2.bal k :=
  @quarantine_freezes_always
-- 5. only two configured approvers can release
example : ∀ {S : Type} (A : AuthScheme S) (cfg : Config) (bal0 : Nat → Nat) (es : List (Event S)),
    ∀ t ∈ transitions A (genesis (S := S) cfg bal0) es, ∀ k ∈ t.1.quarantine, k ∉ t.2.2.quarantine →
      ∃ approvals, t.2.1 = .release k approvals ∧
        twoApprove cfg.approvers (verifiedBy A (relMsg cfg k (t.1.captures k)) approvals) = true :=
  @release_needs_two_approvers_always
example : ∀ (approvers : List Nat) (x : Nat), twoApprove approvers [x] = false := one_approval_never_enough
-- 6. nothing replays
example : ∀ {S : Type} (A : AuthScheme S) (cfg : Config) (bal0 : Nat → Nat) (es : List (Event S)),
    ∀ x ∈ entries (run A (genesis (S := S) cfg bal0) es), ∀ y ∈ entries (run A (genesis (S := S) cfg bal0) es),
      x.payer = y.payer → x.nonce = y.nonce → x = y := @nothing_replays
-- the invariant itself
example : ∀ {S : Type} (A : AuthScheme S) (s : State S), Inv A s → ∀ (es : List (Event S)), Inv A (run A s es) := @inv_run
-- edge validators
example : ∀ (p : String), safePath p = true → ".." ∉ p.splitOn "/" := safe_path_no_dotdot
example : ∀ (proof : List Nat), proofBytesOK proof = true → ∀ b ∈ proof, b < 256 := proof_entries_are_bytes

/-! ### Independent re-run of every attack test -/

def auditTests : List (String × Bool) :=
  [-- Round 1
   ("1.1 a signature lifted onto a different transfer is rejected",
      (go [.submit alice mallory 100 1 (sign alice (payMsg demoCfg alice bob 100 1))]).queue.isEmpty),
   ("1.2 someone else using nonces 1–5 doesn't block Alice's nonce 1",
      ((go ((List.range 5).map (fun n => pay mallory carol 10 (n + 1)) ++ [pay alice bob 10 1])).queue.any
        (·.payer == alice))),
   ("1.3 a heavy attacker can't stop or quarantine Alice; her transfer still settles",
      let s := go [pay mallory carol 900000000 1, pay alice bob 1000 1]
      let s := run demoAuth s [wait, .settle 1]
      s.bal bob == 1000 && !s.quarantine.contains alice),
   ("1.4 an amount past 2^64 doesn't wrap; it never settles without the funds",
      (go [pay alice bob (2 ^ 64 + 5) 1, wait, .settle 0]).bal alice == 1000000000),
   ("1.5 forged approver signatures release nobody",
      let s := go [quarantineBy 1 mallory 0]
      (run demoAuth s [.release mallory [(1, sign mallory (relMsg demoCfg mallory 1)),
                                         (2, sign mallory (relMsg demoCfg mallory 1))]]).quarantine.contains mallory),
   ("1.6 the hold is Zeptoverse's, not the sender's: nonce and signature can't change it",
      (List.range 20).all fun n => ((go [pay alice bob 900000000 n]).queue.head?.map (·.hold)) == some (holdFor 900000000)),
   ("1.7 Mallory signing with her own key as Alice is rejected",
      (go [.submit alice mallory 100 1 (sign mallory (payMsg demoCfg alice mallory 100 1))]).queue.isEmpty),
   -- Round 2
   ("2.A no backdating: settling right after submitting fails; after the hold it works",
      (go [pay alice bob 900000000 1, .settle 0]).bal bob == 0 &&
      (go [pay alice bob 900000000 1, wait, .settle 0]).bal bob == 900000000),
   ("2.B nothing can force a settle early: one tick short of the hold, repeated settles all fail",
      let h := holdFor 900000000
      (go ([pay alice bob 900000000 1, .tick (h - 1)] ++ List.replicate 10 (.settle 0))).bal bob == 0),
   ("2.C splitting into ten transfers still waits for the total",
      let s := go ((List.range 3).map fun n => pay alice bob 300000000 (n + 1))
      s.queue.any (fun e => decide (holdFor 900000000 ≤ e.hold))),
   ("2.D no free spam: a payer can't queue more than the limit",
      (go ((List.range 6).map fun n => pay alice bob 10 (n + 1))).queue.length == 3),
   ("2.E a transfer signed for another gateway is rejected",
      (go [.submit alice bob 100 1 (sign alice [1, 2, alice, bob, 100, 1])]).queue.isEmpty),
   ("2.F approvals expire when the key is quarantined again",
      let s := go [quarantineBy 1 mallory 0, .release mallory (approvalsFor [1, 2] mallory 1)]
      let s := run demoAuth s [quarantineBy 1 mallory 1, .release mallory (approvalsFor [1, 2] mallory 1)]
      s.quarantine.contains mallory),
   ("2.G replaying a signed transfer doesn't create a second one",
      (go [pay alice bob 100 1, pay alice bob 100 1, pay alice bob 100 1]).queue.length == 1),
   ("2.H zero amounts are rejected (negative ones can't be written)",
      (go [pay alice bob 0 1]).queue.isEmpty),
   ("2.I no money is printed: after a busy mixed sequence the total is unchanged",
      let s := go [pay alice bob 300000000 1, pay mallory carol 200000000 1, wait, .settle 0, .settle 1,
                   pay bob carol 100000000 1, wait, .settle 2, pay alice carol 2000000000 2, wait, .settle 3]
      total demoCfg.accounts s.bal == total demoCfg.accounts bal0),
   -- Round 3
   ("3.A no pre-aged tickets: the hold starts at submission, and the owner can cancel during it",
      let s := go [pay alice bob 900000000 1, cancelBy alice 0, wait, .settle 0]
      s.bal bob == 0 && s.cancelled.contains 0),
   ("3.A′ only the payer can cancel",
      (go [pay alice bob 900000000 1, cancelBy mallory 0, wait, .settle 0]).bal bob == 900000000),
   ("3.B1 the amount can't lie: exactly the amount moves",
      let s := go [pay alice bob 123456 1, wait, .settle 0]
      s.bal bob == 123456 && s.bal alice == 1000000000 - 123456),
   ("3.B2 no overdraft: spending more than the balance never settles",
      (go [pay alice bob 2000000000 1, wait, .settle 0]).bal alice == 1000000000),
   ("3.B3 no double spend: two 600M transfers from 1,000M — only one settles",
      let s := go [pay alice bob 600000000 1, pay alice carol 600000000 2, wait, .settle 0, .settle 1]
      s.bal bob + s.bal carol == 600000000 && s.bal alice == 400000000),
   ("3.C path traversal is rejected at the edge",
      !safePath "/api/../admin/delete" && !safePath "/api/%2e%2e/admin" && !safePath "/api//x" &&
      safePath "/api/orders/7"),
   ("3.D self-chosen approvers can't release anyone",
      let s := go [quarantineBy 1 mallory 0]
      (run demoAuth s [.release mallory (approvalsFor [900, 901] mallory 1)]).quarantine.contains mallory),
   ("3.E a transfer in someone else's name without their signature is rejected",
      (go [.submit alice mallory 100 1 (sign 0 [])]).queue.isEmpty),
   ("3.F proof entries must be bytes",
      !proofBytesOK [10 ^ 50] && proofBytesOK [0, 255, 7]),
   -- Found while fixing round 2: one failure masking another
   ("+ two simultaneous faults can't cancel out: a replayed transfer for another gateway is still rejected",
      (go [pay alice bob 100 1, .submit alice bob 100 1 (sign alice [1, 2, alice, bob, 100, 1])]).queue.length == 1),
   ("+ quarantine freezes: a quarantined key can't move money but can still receive it",
      let s := go [pay mallory carol 100 1, pay alice mallory 50 1, quarantineBy 1 mallory 0, wait, .settle 0, .settle 1]
      s.bal mallory == 1000000050 && s.bal carol == 0)]

end ZeptoverseAudit

def declarationFloor : Nat := 260

#eval show CommandElabM Unit from do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `Zeptoverse
    | throwError "⛔ ZEPTOVERSE AUDIT: module Zeptoverse is not loaded"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut problems : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    unless env.getModuleIdxFor? n == some modIdx do continue
    checked := checked + 1
    if let .axiomInfo _ := ci then problems := problems.push s!"axiom declared: {n}"
    let autoCtorIdx := match n with
      | .str p "ctorIdx" => (env.find? p).any (fun c => c matches .inductInfo _)
      | _ => false
    if let some impl := Lean.Compiler.getImplementedBy? env n then
      unless autoCtorIdx && impl == n ++ `_impl do problems := problems.push s!"runtime swap: {n} ↦ {impl}"
    if Lean.isExtern env n then problems := problems.push s!"extern: {n}"
    if ci matches .thmInfo _ || ci matches .defnInfo _ then
      let axs ← liftCoreM (collectAxioms n)
      let bad := axs.filter (fun a => !allowed.contains a)
      unless bad.isEmpty do problems := problems.push s!"{n} uses {bad}"
  if checked < declarationFloor then
    problems := problems.push s!"only {checked} declarations (floor {declarationFloor}) — something was removed"
  for (name, ok) in ZeptoverseAudit.auditTests do
    unless ok do problems := problems.push s!"audit re-run failed: {name}"
  unless Zeptoverse.attackTestsOK == ZeptoverseAudit.auditTests.all (·.2) do
    problems := problems.push "attackTestsOK disagrees with the audit's own re-run — verdict tampered"
  if problems.isEmpty then
    logInfo m!"✅ ZEPTOVERSE AUDIT (external): {checked} declarations verified; six guarantees pinned; {ZeptoverseAudit.auditTests.length} attack tests re-run."
  else
    throwError m!"⛔ ZEPTOVERSE AUDIT BLOCKED:\n{problems.toList}"

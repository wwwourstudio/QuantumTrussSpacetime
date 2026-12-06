/-
  Zeptoverse — the verified core.

  One small state machine: a ledger, a settlement queue, a quarantine list and a fixed set of
  approvers. Six events: submit, cancel, settle, quarantine, release, tick. Every guarantee
  below is proved to hold after EVERY possible sequence of events, not just for single calls.

  Zeptoverse is deliberately light: each event is a few list lookups and at most two balance
  updates, so it runs on any CPU. Heavy work (proof generation, bulk hashing, batch signature
  checks) lives outside Zeptoverse, on GPUs, and can only feed it signed events.
-/
import Lean

set_option warningAsError true

namespace Zeptoverse

/-! ## Signatures (idealized) -/

/-- Zeptoverse only ever asks one question of the signature scheme: does this signature verify
for this key and this exact message? What that guarantees (unforgeability: only the key's owner
can make one) is the scheme's job — Ed25519 / ML-DSA in deployment — and is stated in the README
as the one cryptographic assumption. -/
structure AuthScheme (Sig : Type) where
  verify : Nat → List Nat → Sig → Bool              -- public key → message → signature

/-! ## Velocity holds -/

def holdTiers : List Nat := (List.range 17).map fun k => 1000000 * 2 ^ k

def holdFor (w : Nat) : Nat := 6 * (holdTiers.filter (· ≤ w)).length

theorem filter_le_length_mono (l : List Nat) {a b : Nat} (h : a ≤ b) :
    (l.filter (· ≤ a)).length ≤ (l.filter (· ≤ b)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases ha : x ≤ a
    · have hb : x ≤ b := Nat.le_trans ha h
      simp [ha, hb]; omega
    · by_cases hb : x ≤ b
      · simp [ha, hb]; omega
      · simp [ha, hb]; omega

theorem heavier_waits_longer {w₁ w₂ : Nat} (h : w₁ ≤ w₂) : holdFor w₁ ≤ holdFor w₂ := by
  unfold holdFor
  exact Nat.mul_le_mul_left 6 (filter_le_length_mono _ h)

/-! ## State and events -/

/-- Fixed at genesis; no event can change it. -/
structure Config where
  gatewayId : Nat
  accounts : List Nat
  accounts_nodup : accounts.Nodup
  approvers : List Nat
  maxQueued : Nat                -- most transfers one payer may have waiting

/-- A signed transfer waiting in the settlement queue. -/
structure Entry (S : Type) where
  id : Nat
  payer : Nat
  payee : Nat
  amount : Nat
  nonce : Nat
  sig : S
  submittedAt : Nat
  hold : Nat

structure State (S : Type) where
  cfg : Config
  now : Nat
  bal : Nat → Nat
  supply : Nat
  nextId : Nat
  used : List (Nat × Nat)          -- (payer, nonce) already submitted
  queue : List (Entry S)
  settled : List (Entry S × Nat)   -- with the time it settled
  cancelled : List Nat
  quarantine : List Nat
  captures : Nat → Nat             -- how many times each key has been quarantined

inductive Event (S : Type)
  | submit (payer payee amount nonce : Nat) (sig : S)
  | cancel (id : Nat) (sig : S)
  | settle (id : Nat)
  | quarantine (key approver : Nat) (sig : S)
  | release (key : Nat) (approvals : List (Nat × S))
  | tick (dt : Nat)

/-! ## Signed messages: every one names the gateway -/

def payMsg (c : Config) (payer payee amount nonce : Nat) : List Nat := [1, c.gatewayId, payer, payee, amount, nonce]
def cancelMsg (c : Config) (id : Nat) : List Nat := [2, c.gatewayId, id]
def quarMsg (c : Config) (k n : Nat) : List Nat := [3, c.gatewayId, k, n]
def relMsg (c : Config) (k n : Nat) : List Nat := [4, c.gatewayId, k, n]

/-! ## Helpers -/

def upd (f : Nat → Nat) (a v : Nat) : Nat → Nat := fun x => if x = a then v else f x

def total (accts : List Nat) (f : Nat → Nat) : Nat := (accts.map f).sum

def queuedBy {S : Type} (s : State S) (p : Nat) : Nat := ((s.queue.filter (·.payer == p)).map (·.amount)).sum
def queuedAll {S : Type} (s : State S) : Nat := (s.queue.map (·.amount)).sum

/-- The hold, computed by Zeptoverse: the larger of the payer's own queued flow and the whole
queue's, including this transfer. The sender has no say in it. -/
def holdOf {S : Type} (s : State S) (p amt : Nat) : Nat :=
  max (holdFor (queuedBy s p + amt)) (holdFor (queuedAll s + amt))

def twoApprove (approvers approvals : List Nat) : Bool :=
  approvers.any fun a => approvers.any fun b => a != b && approvals.contains a && approvals.contains b

def verifiedBy {S : Type} (A : AuthScheme S) (msg : List Nat) (approvals : List (Nat × S)) : List Nat :=
  approvals.filterMap fun a => if A.verify a.1 msg a.2 then some a.1 else none

/-- Conditions for a submission to be accepted into the queue. -/
def submitOK {S : Type} (A : AuthScheme S) (s : State S) (payer payee amount nonce : Nat) (sig : S) : Bool :=
  A.verify payer (payMsg s.cfg payer payee amount nonce) sig && !s.used.contains (payer, nonce) &&
  payer != payee && s.cfg.accounts.contains payer && s.cfg.accounts.contains payee &&
  decide (0 < amount) && !s.quarantine.contains payer &&
  decide ((s.queue.filter (·.payer == payer)).length < s.cfg.maxQueued)

/-- Conditions for a queued transfer to settle. -/
def settleOK {S : Type} (s : State S) (e : Entry S) : Bool :=
  decide (e.submittedAt + e.hold ≤ s.now) && !s.quarantine.contains e.payer && decide (e.amount ≤ s.bal e.payer)

/-- The new queue entry: id, time and hold all chosen by Zeptoverse. -/
def newEntry {S : Type} (s : State S) (payer payee amount nonce : Nat) (sig : S) : Entry S :=
  ⟨s.nextId, payer, payee, amount, nonce, sig, s.now, holdOf s payer amount⟩

def afterSubmit {S : Type} (s : State S) (payer payee amount nonce : Nat) (sig : S) : State S :=
  { s with
    nextId := s.nextId + 1
    used := (payer, nonce) :: s.used
    queue := newEntry s payer payee amount nonce sig :: s.queue }

/-! ## The step function -/

def step {S : Type} (A : AuthScheme S) (s : State S) : Event S → State S
  | .submit payer payee amount nonce sig =>
    if submitOK A s payer payee amount nonce sig then afterSubmit s payer payee amount nonce sig else s
  | .cancel id sig =>
    match s.queue.find? (·.id == id) with
    | some e =>
      if A.verify e.payer (cancelMsg s.cfg id) sig then
        { s with queue := s.queue.filter (·.id != id), cancelled := id :: s.cancelled }
      else s
    | none => s
  | .settle id =>
    match s.queue.find? (·.id == id) with
    | some e =>
      if settleOK s e then
        { s with bal := upd (upd s.bal e.payer (s.bal e.payer - e.amount)) e.payee (s.bal e.payee + e.amount),
                 queue := s.queue.filter (·.id != id), settled := (e, s.now) :: s.settled }
      else s
    | none => s
  | .quarantine k a sig =>
    if s.cfg.approvers.contains a && A.verify a (quarMsg s.cfg k (s.captures k)) sig && s.cfg.accounts.contains k then
      { s with quarantine := k :: s.quarantine, captures := upd s.captures k (s.captures k + 1) }
    else s
  | .release k approvals =>
    if twoApprove s.cfg.approvers (verifiedBy A (relMsg s.cfg k (s.captures k)) approvals) then
      { s with quarantine := s.quarantine.filter (· != k) }
    else s
  | .tick dt => { s with now := s.now + dt }

def run {S : Type} (A : AuthScheme S) : State S → List (Event S) → State S
  | s, [] => s
  | s, e :: es => run A (step A s e) es

def genesis {S : Type} (cfg : Config) (bal : Nat → Nat) : State S :=
  ⟨cfg, 0, bal, total cfg.accounts bal, 0, [], [], [], [], [], fun _ => 0⟩

/-! ## Ledger arithmetic -/

theorem total_upd_notmem (l : List Nat) (f : Nat → Nat) (a v : Nat) (h : a ∉ l) :
    total l (upd f a v) = total l f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ a := fun e => h (e ▸ List.mem_cons_self ..)
    have hxs : a ∉ xs := fun m => h (List.mem_cons_of_mem _ m)
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih hxs]
    simp [upd, hx]

theorem total_upd (l : List Nat) (hn : l.Nodup) (f : Nat → Nat) (a v : Nat) (h : a ∈ l) :
    total l (upd f a v) + f a = total l f + v := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hx : x = a
    · subst hx
      have := total_upd_notmem xs f x v hn.1
      simp only [total] at this
      have hux : upd f x v x = v := by simp [upd]
      rw [hux, this]; omega
    · have ha : a ∈ xs := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hx
        · exact h
      have := ih hn.2 ha
      have hux : upd f a v x = f x := by simp [upd, hx]
      rw [hux]
      omega

/-- **Moving money between two different accounts conserves the total.** -/
theorem transfer_conserves (l : List Nat) (hn : l.Nodup) (f : Nat → Nat) (p q amt : Nat)
    (hp : p ∈ l) (hq : q ∈ l) (hpq : p ≠ q) (hamt : amt ≤ f p) :
    total l (upd (upd f p (f p - amt)) q (f q + amt)) = total l f := by
  have h1 := total_upd l hn f p (f p - amt) hp
  have h2 := total_upd l hn (upd f p (f p - amt)) q (f q + amt) hq
  have hq' : upd f p (f p - amt) q = f q := by simp [upd, Ne.symm hpq]
  rw [hq'] at h2
  omega

/-! ## The invariant -/

def entries {S : Type} (s : State S) : List (Entry S) := s.queue ++ s.settled.map Prod.fst

theorem mem_entries {S : Type} (s : State S) (x : Entry S) :
    x ∈ entries s ↔ x ∈ s.queue ∨ ∃ t, (x, t) ∈ s.settled := by
  simp only [entries, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨⟨a, t⟩, h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, h⟩
  · rintro (h | ⟨t, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(x, t), h, rfl⟩

/-- Everything that must be true in every reachable state. -/
structure Inv {S : Type} (A : AuthScheme S) (s : State S) : Prop where
  conserve : total s.cfg.accounts s.bal = s.supply
  qwf : ∀ e ∈ s.queue, e.payer ≠ e.payee ∧ e.payer ∈ s.cfg.accounts ∧ e.payee ∈ s.cfg.accounts
  qauth : ∀ e ∈ s.queue, A.verify e.payer (payMsg s.cfg e.payer e.payee e.amount e.nonce) e.sig = true
  qhold : ∀ e ∈ s.queue, holdFor e.amount ≤ e.hold
  qNotCancelled : ∀ e ∈ s.queue, e.id ∉ s.cancelled
  sauth : ∀ p ∈ s.settled, A.verify p.1.payer (payMsg s.cfg p.1.payer p.1.payee p.1.amount p.1.nonce) p.1.sig = true
  saged : ∀ p ∈ s.settled, p.1.submittedAt + p.1.hold ≤ p.2
  shold : ∀ p ∈ s.settled, holdFor p.1.amount ≤ p.1.hold
  sNotCancelled : ∀ p ∈ s.settled, p.1.id ∉ s.cancelled
  cancelledLt : ∀ c ∈ s.cancelled, c < s.nextId
  qsDisjoint : ∀ e ∈ s.queue, ∀ p ∈ s.settled, e.id ≠ p.1.id
  idLt : ∀ e ∈ entries s, e.id < s.nextId
  usedAll : ∀ e ∈ entries s, (e.payer, e.nonce) ∈ s.used
  noReplay : ∀ x ∈ entries s, ∀ y ∈ entries s, x.payer = y.payer → x.nonce = y.nonce → x.id = y.id
  idsUnique : ∀ x ∈ entries s, ∀ y ∈ entries s, x.id = y.id → x = y

theorem inv_genesis {S : Type} (A : AuthScheme S) (cfg : Config) (bal : Nat → Nat) :
    Inv A (genesis (S := S) cfg bal) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [genesis, entries]

theorem find_mem {S : Type} {q : List (Entry S)} {id : Nat} {e : Entry S}
    (h : q.find? (·.id == id) = some e) : e ∈ q ∧ e.id = id :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- No event changes the configuration (gateway, accounts, approvers, limits)… -/
theorem step_cfg {S : Type} (A : AuthScheme S) (s : State S) (e : Event S) : (step A s e).cfg = s.cfg := by
  cases e <;> simp only [step] <;> (repeat' split) <;> rfl

/-- …or the supply. -/
theorem step_supply {S : Type} (A : AuthScheme S) (s : State S) (e : Event S) :
    (step A s e).supply = s.supply := by
  cases e <;> simp only [step] <;> (repeat' split) <;> rfl

/-! ### Each event preserves the invariant -/

section Preserve
variable {S : Type} (A : AuthScheme S) (s : State S) (h : Inv A s)
include h

theorem inv_submit (payer payee amount nonce : Nat) (sig : S) :
    Inv A (step A s (.submit payer payee amount nonce sig)) := by
  simp only [step]
  split
  case isFalse => exact h
  case isTrue hok =>
    simp only [submitOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq,
      List.contains_iff_mem] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hv, hu⟩, hne⟩, hp⟩, hq⟩, _⟩, _⟩, _⟩ := hok
    have hu' : (payer, nonce) ∉ s.used := by simpa using hu
    have hent : ∀ x, x ∈ entries (afterSubmit s payer payee amount nonce sig) ↔
        x = newEntry s payer payee amount nonce sig ∨ x ∈ entries s := by
      intro x; simp [entries, afterSubmit]
    simp only [afterSubmit] at hent
    unfold afterSubmit
    refine ⟨h.conserve, ?_, ?_, ?_, ?_, h.sauth, h.saged, h.shold, h.sNotCancelled, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨by simpa [newEntry] using hne, by simpa [newEntry] using hp, by simpa [newEntry] using hq⟩
      · exact h.qwf e he
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hv
      · exact h.qauth e he
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact Nat.le_trans (heavier_waits_longer (Nat.le_add_left _ _)) (Nat.le_max_left _ _)
      · exact h.qhold e he
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · intro hc; exact absurd (h.cancelledLt _ hc) (Nat.lt_irrefl _)
      · exact h.qNotCancelled e he
    · intro c hc; exact Nat.lt_succ_of_lt (h.cancelledLt c hc)
    · intro e he p hp'
      rcases List.mem_cons.1 he with rfl | he
      · have := h.idLt p.1 ((mem_entries s p.1).2 (Or.inr ⟨p.2, hp'⟩)); simp only [newEntry]; omega
      · exact h.qsDisjoint e he p hp'
    · intro x hx
      rcases (hent x).1 hx with rfl | hx
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.idLt x hx)
    · intro x hx
      rcases (hent x).1 hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h.usedAll x hx)
    · intro x hx y hy hpay hnon
      rcases (hent x).1 hx with rfl | hx <;> rcases (hent y).1 hy with rfl | hy
      · rfl
      · exact absurd (by have := h.usedAll y hy; rw [← hpay, ← hnon] at this; exact this) hu'
      · exact absurd (by have := h.usedAll x hx; rw [hpay, hnon] at this; exact this) hu'
      · exact h.noReplay x hx y hy hpay hnon
    · intro x hx y hy hid
      rcases (hent x).1 hx with rfl | hx <;> rcases (hent y).1 hy with rfl | hy
      · rfl
      · exact absurd hid (Nat.ne_of_gt (h.idLt y hy))
      · exact absurd hid (Nat.ne_of_lt (h.idLt x hx))
      · exact h.idsUnique x hx y hy hid

end Preserve

/-- If a step only removes entries and keeps ids and nonces, the entry invariants carry over. -/
theorem entries_sub {S : Type} {A : AuthScheme S} {s s' : State S} (h : Inv A s)
    (hsub : ∀ x, x ∈ entries s' → x ∈ entries s) (hn : s'.nextId = s.nextId) (hu : s'.used = s.used) :
    (∀ e ∈ entries s', e.id < s'.nextId) ∧ (∀ e ∈ entries s', (e.payer, e.nonce) ∈ s'.used) ∧
    (∀ x ∈ entries s', ∀ y ∈ entries s', x.payer = y.payer → x.nonce = y.nonce → x.id = y.id) ∧
    (∀ x ∈ entries s', ∀ y ∈ entries s', x.id = y.id → x = y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he; rw [hn]; exact h.idLt e (hsub e he)
  · intro e he; rw [hu]; exact h.usedAll e (hsub e he)
  · intro x hx y hy; exact h.noReplay x (hsub x hx) y (hsub y hy)
  · intro x hx y hy; exact h.idsUnique x (hsub x hx) y (hsub y hy)

section Preserve2
variable {S : Type} (A : AuthScheme S) (s : State S) (h : Inv A s)
include h

theorem inv_cancel (id : Nat) (sig : S) : Inv A (step A s (.cancel id sig)) := by
  simp only [step]
  cases hf : s.queue.find? (·.id == id) with
  | none => simpa using h
  | some e =>
    obtain ⟨he, hid⟩ := find_mem hf
    by_cases hv : A.verify e.payer (cancelMsg s.cfg id) sig = true
    · simp only [hv, ↓reduceIte]
      have hsub : ∀ x, x ∈ entries { s with queue := s.queue.filter (·.id != id), cancelled := id :: s.cancelled } →
          x ∈ entries s := by
        intro x hx
        simp only [entries, List.mem_append, List.mem_filter] at hx ⊢
        rcases hx with ⟨hx, _⟩ | hx
        · exact Or.inl hx
        · exact Or.inr hx
      obtain ⟨i1, i2, i3, i4⟩ := entries_sub h hsub rfl rfl
      refine ⟨h.conserve, ?_, ?_, ?_, ?_, h.sauth, h.saged, h.shold, ?_, ?_, ?_, i1, i2, i3, i4⟩
      · intro x hx; exact h.qwf x (List.mem_filter.1 hx).1
      · intro x hx; exact h.qauth x (List.mem_filter.1 hx).1
      · intro x hx; exact h.qhold x (List.mem_filter.1 hx).1
      · intro x hx
        have ⟨hx, hne⟩ := List.mem_filter.1 hx
        simp only [bne_iff_ne, ne_eq] at hne
        intro hc
        rcases List.mem_cons.1 hc with hc | hc
        · exact hne hc
        · exact h.qNotCancelled x hx hc
      · intro p hp hc
        rcases List.mem_cons.1 hc with hc | hc
        · exact h.qsDisjoint e he p hp (by rw [hid, ← hc])
        · exact h.sNotCancelled p hp hc
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · rw [← hid]; exact h.idLt e ((mem_entries s e).2 (Or.inl he))
        · exact h.cancelledLt c hc
      · intro x hx p hp
        exact h.qsDisjoint x (List.mem_filter.1 hx).1 p hp
    · simp only [hv]; simpa using h

theorem inv_settle (id : Nat) : Inv A (step A s (.settle id)) := by
  simp only [step]
  cases hf : s.queue.find? (·.id == id) with
  | none => simpa using h
  | some e =>
    obtain ⟨he, hid⟩ := find_mem hf
    by_cases hok : settleOK s e = true
    · simp only [hok, ↓reduceIte]
      simp only [settleOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨haged, _⟩, hamt⟩ := hok
      obtain ⟨hne, hp, hq⟩ := h.qwf e he
      have hsub : ∀ x, x ∈ entries { s with
          bal := upd (upd s.bal e.payer (s.bal e.payer - e.amount)) e.payee (s.bal e.payee + e.amount),
          queue := s.queue.filter (·.id != id), settled := (e, s.now) :: s.settled } → x ∈ entries s := by
        intro x hx
        simp only [entries, List.mem_append, List.mem_filter, List.map_cons, List.mem_cons] at hx ⊢
        rcases hx with ⟨hx, _⟩ | rfl | hx
        · exact Or.inl hx
        · exact Or.inl he
        · exact Or.inr hx
      obtain ⟨i1, i2, i3, i4⟩ := entries_sub h hsub rfl rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.cancelledLt, ?_, i1, i2, i3, i4⟩
      · rw [← h.conserve]
        exact transfer_conserves _ s.cfg.accounts_nodup s.bal _ _ _ hp hq hne hamt
      · intro x hx; exact h.qwf x (List.mem_filter.1 hx).1
      · intro x hx; exact h.qauth x (List.mem_filter.1 hx).1
      · intro x hx; exact h.qhold x (List.mem_filter.1 hx).1
      · intro x hx; exact h.qNotCancelled x (List.mem_filter.1 hx).1
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact h.qauth e he
        · exact h.sauth p hp
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact haged
        · exact h.saged p hp
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact h.qhold e he
        · exact h.shold p hp
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact h.qNotCancelled e he
        · exact h.sNotCancelled p hp
      · intro x hx p hp
        have ⟨hx, hne'⟩ := List.mem_filter.1 hx
        simp only [bne_iff_ne, ne_eq] at hne'
        rcases List.mem_cons.1 hp with rfl | hp
        · simpa [hid] using hne'
        · exact h.qsDisjoint x hx p hp
    · simp only [hok]; simpa using h

theorem inv_quarantine (k a : Nat) (sig : S) : Inv A (step A s (.quarantine k a sig)) := by
  simp only [step]
  split
  · exact ⟨h.conserve, h.qwf, h.qauth, h.qhold, h.qNotCancelled, h.sauth, h.saged, h.shold,
      h.sNotCancelled, h.cancelledLt, h.qsDisjoint, h.idLt, h.usedAll, h.noReplay, h.idsUnique⟩
  · exact h

theorem inv_release (k : Nat) (approvals : List (Nat × S)) : Inv A (step A s (.release k approvals)) := by
  simp only [step]
  split
  · exact ⟨h.conserve, h.qwf, h.qauth, h.qhold, h.qNotCancelled, h.sauth, h.saged, h.shold,
      h.sNotCancelled, h.cancelledLt, h.qsDisjoint, h.idLt, h.usedAll, h.noReplay, h.idsUnique⟩
  · exact h

theorem inv_tick (dt : Nat) : Inv A (step A s (.tick dt)) :=
  ⟨h.conserve, h.qwf, h.qauth, h.qhold, h.qNotCancelled, h.sauth, h.saged, h.shold,
    h.sNotCancelled, h.cancelledLt, h.qsDisjoint, h.idLt, h.usedAll, h.noReplay, h.idsUnique⟩

/-- **Every event preserves the invariant.** -/
theorem inv_step (e : Event S) : Inv A (step A s e) := by
  cases e with
  | submit payer payee amount nonce sig => exact inv_submit A s h payer payee amount nonce sig
  | cancel id sig => exact inv_cancel A s h id sig
  | settle id => exact inv_settle A s h id
  | quarantine k a sig => exact inv_quarantine A s h k a sig
  | release k approvals => exact inv_release A s h k approvals
  | tick dt => exact inv_tick A s h dt

end Preserve2

/-- **…so it holds after every possible sequence of events.** -/
theorem inv_run {S : Type} (A : AuthScheme S) (s : State S) (h : Inv A s) (es : List (Event S)) :
    Inv A (run A s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (inv_step A s h e)

theorem run_cfg {S : Type} (A : AuthScheme S) (s : State S) (es : List (Event S)) : (run A s es).cfg = s.cfg := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp only [run]; rw [ih, step_cfg]

theorem run_supply {S : Type} (A : AuthScheme S) (s : State S) (es : List (Event S)) :
    (run A s es).supply = s.supply := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp only [run]; rw [ih, step_supply]

/-! ## The six guarantees

Each holds from genesis, after every possible sequence of events. Guarantees about a single
moment (1, 3, 6) follow from the invariant; guarantees about change (2, 4, 5) are proved for
every transition and then lifted to every transition of every sequence. -/

/-- Every (before, event, after) along a sequence of events. -/
def transitions {S : Type} (A : AuthScheme S) : State S → List (Event S) → List (State S × Event S × State S)
  | _, [] => []
  | s, e :: es => (s, e, step A s e) :: transitions A (step A s e) es

/-- A property of single transitions that holds whenever the invariant does, holds on every
transition of every sequence. -/
theorem every_transition {S : Type} (A : AuthScheme S) (P : State S → Event S → State S → Prop)
    (hP : ∀ s e, Inv A s → P s e (step A s e)) (s : State S) (h : Inv A s) (es : List (Event S)) :
    ∀ t ∈ transitions A s es, P t.1 t.2.1 t.2.2 := by
  induction es generalizing s with
  | nil => intro t ht; simp [transitions] at ht
  | cons e es ih =>
    intro t ht
    simp only [transitions, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hP s e h
    · exact ih _ (inv_step A s h e) t ht

section Guarantees
variable {S : Type} (A : AuthScheme S) (cfg : Config) (bal0 : Nat → Nat)

/-- **1. Money is conserved.** After any sequence of events, the accounts hold exactly what they
held at genesis: nothing is created, nothing is destroyed. -/
theorem money_conserved (es : List (Event S)) :
    total cfg.accounts (run A (genesis (S := S) cfg bal0) es).bal = total cfg.accounts bal0 := by
  have hc := (inv_run A _ (inv_genesis A cfg bal0) es).conserve
  rw [run_cfg, run_supply] at hc
  simpa [genesis] using hc

/-- **2. Money leaves an account only by its owner's transfer.** If any event lowers a balance,
it settled a queued transfer from that account: signed by the owner over this gateway's exact
message, aged past its hold, never cancelled, and covered by the balance — so no overdraft. -/
theorem debit_only_by_owner (s : State S) (h : Inv A s) (e : Event S) (k : Nat)
    (hd : (step A s e).bal k < s.bal k) :
    ∃ x ∈ s.queue, x.payer = k ∧ x.amount ≤ s.bal k ∧ (step A s e).bal k = s.bal k - x.amount ∧
      A.verify k (payMsg s.cfg k x.payee x.amount x.nonce) x.sig = true ∧
      x.submittedAt + x.hold ≤ s.now ∧ x.id ∉ s.cancelled ∧ s.quarantine.contains k = false := by
  cases e with
  | settle id =>
    simp only [step] at hd ⊢
    cases hf : s.queue.find? (·.id == id) with
    | none => simp [hf] at hd
    | some x =>
      obtain ⟨hx, _⟩ := find_mem hf
      simp only [hf] at hd ⊢
      by_cases hok : settleOK s x = true
      · simp only [hok, ↓reduceIte] at hd ⊢
        have hok' := hok
        simp only [settleOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok'
        obtain ⟨⟨haged, hnq⟩, hamt⟩ := hok'
        obtain ⟨hne, _, _⟩ := h.qwf x hx
        by_cases hkp : k = x.payer
        · subst hkp
          refine ⟨x, hx, rfl, hamt, ?_, h.qauth x hx, haged, h.qNotCancelled x hx, hnq⟩
          simp [upd, hne]
        · exfalso
          by_cases hkq : k = x.payee
          · subst hkq; simp [upd] at hd; omega
          · simp [upd, hkp, hkq] at hd
      · simp [hok] at hd
  | submit => simp only [step] at hd; split at hd <;> simp [afterSubmit] at hd
  | cancel id sig =>
    simp only [step] at hd
    split at hd
    · split at hd <;> simp at hd
    · simp at hd
  | quarantine => simp only [step] at hd; split at hd <;> simp at hd
  | release => simp only [step] at hd; split at hd <;> simp at hd
  | tick => simp [step] at hd

/-- Guarantee 2 on every transition of every sequence from genesis. -/
theorem debit_only_by_owner_always (es : List (Event S)) :
    ∀ t ∈ transitions A (genesis (S := S) cfg bal0) es, ∀ k, t.2.2.bal k < t.1.bal k →
      ∃ x ∈ t.1.queue, x.payer = k ∧ x.amount ≤ t.1.bal k ∧ t.2.2.bal k = t.1.bal k - x.amount ∧
        A.verify k (payMsg t.1.cfg k x.payee x.amount x.nonce) x.sig = true ∧
        x.submittedAt + x.hold ≤ t.1.now ∧ x.id ∉ t.1.cancelled ∧ t.1.quarantine.contains k = false :=
  every_transition A (fun a _ b => ∀ k, b.bal k < a.bal k → ∃ x ∈ a.queue, x.payer = k ∧ x.amount ≤ a.bal k ∧
      b.bal k = a.bal k - x.amount ∧ A.verify k (payMsg a.cfg k x.payee x.amount x.nonce) x.sig = true ∧
      x.submittedAt + x.hold ≤ a.now ∧ x.id ∉ a.cancelled ∧ a.quarantine.contains k = false)
    (fun s e h k hd => debit_only_by_owner A s h e k hd) _ (inv_genesis A cfg bal0) es

/-- **3. Every settled transfer was signed by its payer, waited out its hold, and was never
cancelled** — and its hold was at least what its own size requires. -/
theorem settled_were_authorized (es : List (Event S)) :
    ∀ p ∈ (run A (genesis (S := S) cfg bal0) es).settled,
      A.verify p.1.payer (payMsg cfg p.1.payer p.1.payee p.1.amount p.1.nonce) p.1.sig = true ∧
      p.1.submittedAt + p.1.hold ≤ p.2 ∧
      p.1.id ∉ (run A (genesis (S := S) cfg bal0) es).cancelled ∧
      holdFor p.1.amount ≤ p.1.hold := by
  intro p hp
  have hi := inv_run A _ (inv_genesis A cfg bal0) es
  have hcfg : (run A (genesis (S := S) cfg bal0) es).cfg = cfg := by rw [run_cfg]; rfl
  refine ⟨?_, hi.saged p hp, hi.sNotCancelled p hp, hi.shold p hp⟩
  have := hi.sauth p hp
  rw [hcfg] at this
  exact this

/-- **4. Quarantine freezes an account:** while a key is quarantined, no event lowers its balance. -/
theorem quarantine_freezes (s : State S) (h : Inv A s) (e : Event S) (k : Nat) (hk : k ∈ s.quarantine) :
    s.bal k ≤ (step A s e).bal k := by
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨_, _, _, _, _, _, _, _, hnq⟩ := debit_only_by_owner A s h e k hlt
  simp [hk] at hnq

theorem quarantine_freezes_always (es : List (Event S)) :
    ∀ t ∈ transitions A (genesis (S := S) cfg bal0) es, ∀ k ∈ t.1.quarantine, t.1.bal k ≤ t.2.2.bal k :=
  every_transition A (fun a _ b => ∀ k ∈ a.quarantine, a.bal k ≤ b.bal k)
    (fun s e h k hk => quarantine_freezes A s h e k hk) _ (inv_genesis A cfg bal0) es

/-- **5. Only two configured approvers can release a key.** If a quarantined key comes out,
the event was a release carrying valid signatures from two different approvers in the gateway's
fixed configuration, over this gateway, this key and this quarantine count. -/
theorem release_needs_two_approvers (s : State S) (e : Event S) (k : Nat) (hk : k ∈ s.quarantine)
    (hout : k ∉ (step A s e).quarantine) :
    ∃ approvals, e = .release k approvals ∧
      twoApprove s.cfg.approvers (verifiedBy A (relMsg s.cfg k (s.captures k)) approvals) = true := by
  cases e with
  | release k' approvals =>
    simp only [step] at hout
    split at hout
    · rename_i hok
      by_cases hkk : k' = k
      · subst hkk; exact ⟨approvals, rfl, hok⟩
      · exfalso; apply hout
        simp only [List.mem_filter, bne_iff_ne, ne_eq]
        exact ⟨hk, fun e => hkk e.symm⟩
    · exact absurd hk hout
  | submit => exfalso; apply hout; simp only [step]; split <;> simp [afterSubmit, hk]
  | cancel id sig =>
    exfalso; apply hout; simp only [step]
    split
    · split <;> simp [hk]
    · exact hk
  | settle id =>
    exfalso; apply hout; simp only [step]
    split
    · split <;> simp [hk]
    · exact hk
  | quarantine k' a sig =>
    exfalso; apply hout; simp only [step]
    split
    · exact List.mem_cons_of_mem _ hk
    · exact hk
  | tick => exact absurd hk (by simpa [step] using hout)

theorem release_needs_two_approvers_always (es : List (Event S)) :
    ∀ t ∈ transitions A (genesis (S := S) cfg bal0) es, ∀ k ∈ t.1.quarantine, k ∉ t.2.2.quarantine →
      ∃ approvals, t.2.1 = .release k approvals ∧
        twoApprove cfg.approvers (verifiedBy A (relMsg cfg k (t.1.captures k)) approvals) = true := by
  have hcfg : ∀ t ∈ transitions A (genesis (S := S) cfg bal0) es, t.1.cfg = cfg := by
    have := every_transition A (fun a _ _ => True) (fun _ _ _ => trivial) _ (inv_genesis A cfg bal0) es
    clear this
    -- every state along a sequence keeps the genesis configuration
    suffices ∀ (s : State S) (es : List (Event S)), ∀ t ∈ transitions A s es, t.1.cfg = s.cfg by
      intro t ht; rw [this _ _ t ht]; rfl
    intro s es
    induction es generalizing s with
    | nil => intro t ht; simp [transitions] at ht
    | cons e es ih =>
      intro t ht
      simp only [transitions, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · rw [ih _ t ht, step_cfg]
  have hstep : ∀ t ∈ transitions A (genesis (S := S) cfg bal0) es, t.2.2 = step A t.1 t.2.1 :=
    every_transition A (fun a e b => b = step A a e) (fun _ _ _ => rfl) _ (inv_genesis A cfg bal0) es
  intro t ht k hk hout
  rw [hstep t ht] at hout
  obtain ⟨approvals, he, hok⟩ := release_needs_two_approvers A t.1 t.2.1 k hk hout
  rw [hcfg t ht] at hok
  exact ⟨approvals, he, hok⟩

/-- One approval is never enough. -/
theorem one_approval_never_enough (approvers : List Nat) (x : Nat) : twoApprove approvers [x] = false := by
  cases h : twoApprove approvers [x] with
  | false => rfl
  | true =>
    simp only [twoApprove, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at h
    obtain ⟨a, _, b, _, ⟨hab, ha⟩, hb⟩ := h
    exact absurd (ha.trans hb.symm) hab

/-- **6. Nothing replays.** No two transfers — queued or settled, after any sequence — share a
payer and nonce: one signed message produces at most one transfer. -/
theorem nothing_replays (es : List (Event S)) :
    ∀ x ∈ entries (run A (genesis (S := S) cfg bal0) es), ∀ y ∈ entries (run A (genesis (S := S) cfg bal0) es),
      x.payer = y.payer → x.nonce = y.nonce → x = y := by
  have hi := inv_run A _ (inv_genesis A cfg bal0) es
  intro x hx y hy hp hn
  exact hi.idsUnique x hx y hy (hi.noReplay x hx y hy hp hn)

/-- Re-submitting a used (payer, nonce) changes nothing. -/
theorem replay_ignored (s : State S) (payer payee amount nonce : Nat) (sig : S)
    (hu : (payer, nonce) ∈ s.used) : step A s (.submit payer payee amount nonce sig) = s := by
  have : submitOK A s payer payee amount nonce sig = false := by
    simp [submitOK, hu]
  simp [step, this]

end Guarantees

/-! ## Edge validators

Two checks that sit in front of Zeptoverse, at the web edge. They don't touch money, so they
aren't part of Zeptoverse's guarantees, but they close two attacks from round 3. -/

/-- A write path is safe only if it is absolute, has no `.` or `..` segments, no empty segments
(`//`), no backslashes and no percent-encoding to smuggle any of those past this check. -/
def safePath (p : String) : Bool :=
  let segs := p.splitOn "/"
  p.startsWith "/" && !segs.contains ".." && !segs.contains "." && (segs.drop 1).all (· != "") &&
  !p.contains '\\' && !p.contains '%'

/-- **A safe path never climbs out of its directory.** -/
theorem safe_path_no_dotdot (p : String) (h : safePath p = true) : ".." ∉ p.splitOn "/" := by
  simp only [safePath, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hm
  have := h.1.1.1.1.2
  simp [hm] at this

/-- A proof pack is at most 3 MB and every entry is one byte. -/
def proofBytesOK (proof : List Nat) : Bool := decide (proof.length ≤ 3 * 1024 * 1024) && proof.all (· < 256)

theorem proof_entries_are_bytes (proof : List Nat) (h : proofBytesOK proof = true) : ∀ b ∈ proof, b < 256 := by
  simp only [proofBytesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2

/-! ## Demo world -/

abbrev Sig := Nat × List Nat

/-- Demo scheme: a signature is (signer, message). Secret = public, so anyone can sign as anyone
here; in deployment this is Ed25519 / ML-DSA. -/
def demoAuth : AuthScheme Sig := ⟨fun pk m s => decide (s = (pk, m))⟩

def alice : Nat := 111
def bob : Nat := 222
def mallory : Nat := 666
def carol : Nat := 777

def demoCfg : Config := ⟨1, [alice, bob, mallory, carol], by decide, [1, 2, 3], 3⟩

def bal0 : Nat → Nat := fun k => if k = alice ∨ k = mallory then 1000000000 else 0

def g0 : State Sig := genesis demoCfg bal0

def sign (pk : Nat) (m : List Nat) : Sig := (pk, m)

/-- A transfer the payer really signed. -/
def pay (payer payee amount nonce : Nat) : Event Sig :=
  .submit payer payee amount nonce (sign payer (payMsg demoCfg payer payee amount nonce))

def cancelBy (signer id : Nat) : Event Sig := .cancel id (sign signer (cancelMsg demoCfg id))

def quarantineBy (approver k n : Nat) : Event Sig := .quarantine k approver (sign approver (quarMsg demoCfg k n))

def approvalsFor (signers : List Nat) (k n : Nat) : List (Nat × Sig) :=
  signers.map fun a => (a, sign a (relMsg demoCfg k n))

def go (es : List (Event Sig)) : State Sig := run demoAuth g0 es

def wait : Event Sig := .tick 200       -- longer than any hold (max 102)

/-! ## The attacks, rerun against Zeptoverse

All 25 from three red-team rounds. Each is a real sequence of events; each test passes only if
the attack fails. Attacks on parts that no longer exist are rerun against Zeptoverse's version
of the same weakness. -/

def attackTests : List (String × Bool) :=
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

def attackTestsOK : Bool := attackTests.all (·.2)

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let failing := attackTests.filter (!·.2)
  if failing.isEmpty then
    logInfo m!"✅ ATTACK TESTS: all {attackTests.length} tests pass — every attack from three red-team rounds fails against Zeptoverse."
  else
    throwError m!"🚨 ATTACK TESTS FAILED — everything fails:\n{failing.map (·.1)}"

end Zeptoverse

/-! ## Master gate

Every declaration in this file: no unfinished proofs, no extra axioms, no declared axioms, no
swapped runtime code. And every attack test passes. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut problems : Array String := #[]
  for (n, ci) in env.constants.map₂.toList do
    if let .axiomInfo _ := ci then problems := problems.push s!"axiom declared: {n}"
    let autoCtorIdx := match n with
      | .str p "ctorIdx" => (env.find? p).any (fun c => c matches .inductInfo _)
      | _ => false
    if let some impl := Lean.Compiler.getImplementedBy? env n then
      unless autoCtorIdx && impl == n ++ `_impl do problems := problems.push s!"runtime swap: {n} ↦ {impl}"
    if Lean.isExtern env n then problems := problems.push s!"extern: {n}"
    if ci matches .thmInfo _ || ci matches .defnInfo _ then
      checked := checked + 1
      let axs ← liftCoreM (collectAxioms n)
      let bad := axs.filter (fun a => !allowed.contains a)
      unless bad.isEmpty do problems := problems.push s!"{n} uses {bad}"
  unless Zeptoverse.attackTestsOK do problems := problems.push "attack tests failed"
  if problems.isEmpty then
    logInfo m!"✅ ZEPTOVERSE MASTER GATE: all {checked} declarations verified — standard axioms only, no swapped code, all attack tests pass."
  else
    throwError m!"⛔ ZEPTOVERSE MASTER GATE BLOCKED:\n{problems.toList}"

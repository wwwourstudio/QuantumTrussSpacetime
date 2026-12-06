# Zeptoverse

Zeptoverse is one small, formally verified state machine that holds money and decides who may
move it. Six guarantees, each proved in Lean 4 to hold after **every possible sequence of
events**, not just for individual calls. Plain Lean, no Mathlib, builds in about 2 seconds.

## The machine

**State:** a ledger (balance per account), a settlement queue, the settled history, cancelled
ids, used (payer, nonce) pairs, a quarantine list, and a configuration fixed at genesis:
gateway id, accounts, approvers, per-payer queue limit.

**Events:**

| Event | What it does |
|---|---|
| `submit` | Queues a transfer the payer signed over (gateway, payer, payee, amount, nonce). Zeptoverse picks the id, the submission time and the hold. |
| `cancel` | The payer, with a signature, removes their queued transfer. |
| `settle` | Moves the money, if the hold has passed, the payer isn't quarantined, and the balance covers it. |
| `quarantine` | A configured approver, with a signature, freezes a key. |
| `release` | Two different configured approvers, with signatures over this gateway, this key and this quarantine count, unfreeze it. |
| `tick` | Time passes. |

The hold is computed by Zeptoverse: the larger of the payer's own queued flow and the whole
queue's, so splitting a transfer into pieces or across keys doesn't shorten it. The sender has
no input into it.

## The six guarantees

Every guarantee is proved from genesis for every sequence of events.

| # | Guarantee | Theorem |
|---|---|---|
| 1 | **Money is conserved.** Nothing is created or destroyed. | `money_conserved` |
| 2 | **Money leaves an account only by its owner's transfer:** signed over this gateway's exact message, aged past its hold, never cancelled, covered by the balance (no overdraft), from an account that isn't quarantined. | `debit_only_by_owner_always` |
| 3 | **Every settled transfer was signed by its payer, waited out its hold, and was never cancelled.** | `settled_were_authorized` |
| 4 | **Quarantine freezes an account:** while quarantined, no event lowers its balance. | `quarantine_freezes_always` |
| 5 | **Only two configured approvers can release a key,** with current signatures; one approval is never enough, and the approver set can't change. | `release_needs_two_approvers_always`, `one_approval_never_enough` |
| 6 | **Nothing replays.** One signed (payer, nonce) produces at most one transfer, ever. | `nothing_replays`, `replay_ignored` |

All six rest on one invariant (`Inv`, 15 facts about a state), proved to hold at genesis and to
survive every event (`inv_step`), and so every sequence (`inv_run`).

## Attack tests

All 25 attacks from three red-team rounds are rerun as event sequences against Zeptoverse, plus
two extra checks: only the payer can cancel, and quarantine freezes outgoing money. All 27 pass
on every build, and `ZeptoverseAudit.lean` re-runs them with its own copy.

Removing any of the settle checks (balance, hold, quarantine) or the nonce check doesn't just
fail a test: the proofs no longer compile.

Two attacks from round 3 targeted the web edge rather than money: path traversal and oversized
proof entries. They're closed by two small proved validators, `safePath` and `proofBytesOK`,
which sit outside Zeptoverse.

## What is assumed

One cryptographic assumption: the signature scheme is unforgeable, so a signature that verifies
for key `k` was made by `k`'s owner. Zeptoverse asks the scheme exactly one question (`verify`)
and every guarantee is stated in terms of its answer. In deployment: Ed25519 or ML-DSA, with keys
in passkeys or HSMs. The demo scheme in the tests is deliberately insecure (secret = public).

## Where it runs

Zeptoverse is CPU-light by design: each event is a few list lookups and at most two balance
updates. Heavy work — proof generation, bulk hashing, batch signature checks — runs outside
Zeptoverse, on GPUs, and reaches it only as signed events. Nothing outside Zeptoverse can move money
or break the six guarantees.

## Build

```bash
lake build                     # Zeptoverse + audit
lean Zeptoverse.lean           # Zeptoverse alone (also works in the Lean web editor)
```

A clean build prints:

```
✅ ATTACK TESTS: all 27 tests pass — every attack from three red-team rounds fails against Zeptoverse.
✅ ZEPTOVERSE MASTER GATE: all … declarations verified — standard axioms only, no swapped code, all attack tests pass.
✅ ZEPTOVERSE AUDIT (external): … declarations verified; six guarantees pinned; 27 attack tests re-run.
```

After editing Zeptoverse: `sha256sum Zeptoverse.lean > Zeptoverse.sha256`.

## What's next

The policy engine (payments rules, sanctions, web rules), compute proofs and the custody chain
from the earlier Zeptoverse gateway sit *outside* Zeptoverse and feed it signed events: they can
refuse or quarantine, but they can't move money. Rebuilding them on top of Zeptoverse is the
next step.

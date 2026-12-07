# Quantum Truss Spacetime (QTS)

A single-file Lean 4 and Mathlib formalization in the `QTS` namespace connecting discrete Regge-style truss geometry, axiomatic quantum programs with Hoare logic, Aczel's Anti-Foundation Axiom (AFA) hypersets, Zeno timing bounds, an ER=EPR recipe-transfer protocol, and off-chain statechain ownership transfers.

Modeling assumptions are expressed as fields on explicit structures (`LatticeParams`, `Strut`, `Plaquette`, `Backend`, `Bridge`, `SigScheme`) rather than smuggled into theorem hypotheses, and every theorem is proved with no `sorry` and no custom `axiom` declarations.

---

## Sections & Key Definitions

### 1. Lattice (`LatticeParams`, `Strut`, `Plaquette`)

Models a finite truss of `Strut V` edges (`regular` or `wormhole`) and `Plaquette V` cells over `ℝ`, with positive stiffness `κ` (`kappa`), positive entanglement-entropy cost `γ` (`gamma`), and non-negative tension weight `w`.

* **Discrete Regge Ricci scalar:** `ricci p = 2 * p.deficitAngle / p.area`
* **Plaquette & total action:** `plaquetteAction` and `action` sum curvature (`κ · A_p · R_p`), strut entropy (`γ · ∑ S(e)`), and filtered edge tension (`w · ∑ T(e)`).
* **Key theorems:**
* `curvature_term` — plaquette area cancels in the curvature term (`2 * κ * δ_p`).
* `action_append` — actions add across concatenated plaquette lists.
* `action_nonneg` — total action is non-negative when `0 ≤ w`.
* `curvature_total` — total curvature contribution equals `2 * κ * lsum Plaquette.deficitAngle ps`.



### 2. Quantum Backend & Hoare Logic (`Backend`, `QProg`, `Hoare`)

Defines an abstract quantum backend (`State`, `Unitary`, `Assertion`, `apply`, `measure`, `expect`) paired with a small imperative quantum program language (`skip`, `unitary`, `seq`, `ifEq`, `measure`) over a classical state `ℕ → ℕ`.

* **Expectation-ordered Hoare triple:** `Hoare P c Q` states that `B.expect P ψ ≤ B.expect Q (run c (ψ, σ)).1` for all `ψ` and `σ`.
* **Key theorems:** `hoare_skip`, `hoare_consequence`, `hoare_seq`, `hoare_if`, `hoare_unitary`, `loop`, and `hoare_loop`.

### 3. Hypersets (`MemGraph`, `IsBisim`, `SameSet`, `omegaGraph`)

Models non-well-founded sets via directed membership graphs (`children : N → List N`) and bisimulation (`IsBisim`), capturing Aczel's Anti-Foundation Axiom up to bisimilarity.

* **Key theorems:**
* `sameSet_refl` and `sameSet_symm` — reflexivity and symmetry of `SameSet`.
* `omega_unique` — any two nodes `x`, `y` with self-singleton child lists `[x]` and `[y]` satisfy `SameSet G H x y`.
* `omega_self_member` — witnesses a self-containing node in `omegaGraph`.



### 4. Zeno Timing & Hypercomputation Limit (`zenoStep`, `zenoTime`, `oracle`)

Models geometric step durations `zenoStep t₀ k = t₀ / 2 ^ k` and cumulative elapsed time `zenoTime t₀ m`.

* **Key theorems:**
* `zenoTime_closed` — closed form `zenoTime t₀ m = 2 * t₀ - 2 * zenoStep t₀ m`.
* `zeno_bounded` — for `0 < t₀`, any finite `m` satisfies `zenoTime t₀ m < 2 * t₀`.
* `oracle` and `oracle_spec` — defines a classical decision function marked `noncomputable` in Lean so it can be reasoned about logically without being executable.



### 5. Wormhole Recipe Protocol (`BlackHole`, `Bridge`, `cook`, `tasteSchedule`)

Models sending a recipe `r : ℕ` across a classical channel one-time-padded with a shared `Bridge` key (`^^^`), cooking a `Soup := ℕ → ℕ` via `cook r i = mix r i`, and checking 64 sampled positions (`tasteSchedule seed n`).

* **Key theorems:**
* `decrypt_encrypt` and `wormhole_delivers` — recovery of `r` across an entangled `Bridge`.
* `channel_reveals_nothing` — for any `r` and `c`, some key produces `c` from `r`.
* `honest_soup_passes` and `bad_taste_rejects` — completeness and soundness of `confirm`.
* `sixty_four_tastes` — if `2 * (n - b) ≤ n`, then `2 ^ 64 * (n - b) ^ 64 ≤ n ^ 64`.
* `wormhole_recipe_confirmed` — end-to-end delivery and confirmation on an honest soup.



### 6. Statechain Ownership (`SigScheme`, `Coin`, `transfer`)

Models off-chain ownership handoffs of a `Coin` (`owner`, `nonce`) using an abstract `SigScheme` whose `sign` function is injective in the signing key for any fixed message (`sign_key_inj`).

* **Key theorems:**
* `transfer_requires_owner` — a successful `transfer` requires a signature matching `c.owner` on `transferMsg c newOwner`.
* `old_owner_cannot_respend` — once ownership moves from `c.owner` to `b ≠ c.owner`, a signature from `c.owner` is rejected (`none`) on the updated coin.



---

## Verification & Axioms

Section 7 ends with `build_verified`, `#check` commands on core theorems, and `#print axioms` checks. Because the file uses classical decidability (`Classical.propDecidable`) for `oracle` and standard Lean/Mathlib primitives, expect standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorryAx`.

```bash
# Type-check the standalone file (requires a configured Lean 4 + Mathlib environment)
lean QuantumTrussSpacetime.lean

```

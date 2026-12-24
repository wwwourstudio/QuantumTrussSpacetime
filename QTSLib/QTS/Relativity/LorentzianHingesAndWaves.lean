/-
  QTS · LorentzianHingesAndWaves
  Boost holonomy; wave energy conserved; positive under spectral CFL away from uniform drift.
  Sections §36 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Matter.CurvatureAndHiggs

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §36 Lorentzian hinges and truss gravity waves

Around a spacelike hinge the tetrahedra are related by boosts, not rotations. Boosts compose
by adding rapidities, so the holonomy around the hinge is boost(Σ η); the hinge is flat iff
Σ η = 0. Waves on a time-stepped truss (leapfrog with any symmetric coupling q) conserve a
discrete energy. That energy bounds the waves only when it is positive definite, which is the
CFL condition. A free truss has a zero mode (uniform drift), so there positivity holds only for
zero-mean displacements; see below. -/

noncomputable def boostM (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh η, -Real.sinh η; -Real.sinh η, Real.cosh η]

theorem boostM_add (a b : ℝ) : boostM a * boostM b = boostM (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boostM, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;> ring

theorem boostM_zero : boostM 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boostM]

/-- Lorentzian holonomy around a hinge is the boost by the total rapidity. -/
theorem lorentz_hinge (l : List ℝ) : (l.map boostM).prod = boostM l.sum := by
  induction l with
  | nil => simp [boostM_zero]
  | cons a t ih => simp [List.prod_cons, ih, boostM_add]

/-- A Lorentzian hinge is flat iff its rapidities sum to zero. -/
theorem lorentz_flat_iff (η : ℝ) : boostM η = 1 ↔ η = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 1
    simpa [boostM] using this
  · rintro rfl; exact boostM_zero

open Matrix in
/-- Discrete energy of the truss wave state (x_n, x_{n−1}) for coupling q = 2 − h²L. -/
def waveQ {n : Type*} [Fintype n] (q : Matrix n n ℝ) (a b : n → ℝ) : ℝ :=
  a ⬝ᵥ a + b ⬝ᵥ b - a ⬝ᵥ (q *ᵥ b)

open Matrix in
/-- Truss gravity waves conserve energy: one leapfrog step x_{n+1} = q x_n − x_{n−1} leaves
    waveQ unchanged whenever the strut coupling is symmetric. -/
theorem wave_energy_conserved {n : Type*} [Fintype n] (q : Matrix n n ℝ) (hq : qᵀ = q)
    (a b : n → ℝ) : waveQ q (q *ᵥ a - b) a = waveQ q a b := by
  have hs : a ⬝ᵥ (q *ᵥ b) = (q *ᵥ a) ⬝ᵥ b := by
    rw [Matrix.dotProduct_mulVec]; congr 1; rw [← Matrix.vecMul_transpose, hq]
  unfold waveQ
  simp only [dotProduct_sub, sub_dotProduct]
  have hc : b ⬝ᵥ (q *ᵥ a) = (q *ᵥ a) ⬝ᵥ b := dotProduct_comm _ _
  linarith [hs, hc]

/-! ### Positivity of the wave energy

A free truss can drift as a whole. The uniform displacement 1 is then a zero mode (q·1 = 2·1),
its wave energy is 0 (`waveQ_uniform`), and no bound s < 2 holds on all displacements
(`free_truss_no_strict_bound`). So the CFL bound is stated on a subspace W:
* W = ⊤ for a truss with a pinned node (`waveQ_lower`, `waveQ_pos`);
* W = `meanZero` for a free truss, which the evolution never leaves (`meanZero_invariant`). -/

section WavePositivity
open Matrix
variable {n : Type*} [Fintype n]

/-- Spectral CFL on a subspace: if q's coupling on W is bounded by s, the discrete wave energy
    of displacements in W is at least (1 − s/2)(|a|² + |b|²). -/
theorem waveQ_lower_on (W : Submodule ℝ (n → ℝ)) (q : Matrix n n ℝ) (s : ℝ) (hs0 : 0 ≤ s)
    (hbound : ∀ a ∈ W, ∀ b ∈ W, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) (ha : a ∈ W) (hb : b ∈ W) :
    (1 - s / 2) * (a ⬝ᵥ a + b ⬝ᵥ b) ≤ waveQ q a b := by
  unfold waveQ
  have hA : 0 ≤ a ⬝ᵥ a := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))
  have hB : 0 ≤ b ⬝ᵥ b := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (b i))
  have hx := hbound a ha b hb
  set x := a ⬝ᵥ (q *ᵥ b); set A := a ⬝ᵥ a; set B := b ⬝ᵥ b
  have hc : 0 ≤ s * (A + B) / 2 := by positivity
  have hAB : s ^ 2 * A * B ≤ (s * (A + B) / 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (A - B))]
  have : x ≤ s * (A + B) / 2 := abs_le_of_sq_le_sq' (hx.trans hAB) hc |>.2
  linarith

/-- With s < 2 the wave energy is positive on every nonzero state in W. -/
theorem waveQ_pos_on (W : Submodule ℝ (n → ℝ)) (q : Matrix n n ℝ) (s : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s < 2)
    (hbound : ∀ a ∈ W, ∀ b ∈ W, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) (ha : a ∈ W) (hb : b ∈ W) (hab : a ⬝ᵥ a + b ⬝ᵥ b ≠ 0) : 0 < waveQ q a b := by
  have hA : 0 ≤ a ⬝ᵥ a := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))
  have hB : 0 ≤ b ⬝ᵥ b := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (b i))
  have hpos : 0 < a ⬝ᵥ a + b ⬝ᵥ b := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  have := waveQ_lower_on W q s hs0 hbound a b ha hb
  have : 0 < (1 - s / 2) * (a ⬝ᵥ a + b ⬝ᵥ b) := mul_pos (by linarith) hpos
  linarith

/-- Spectral CFL on all displacements. The bound with s < 2 can only hold for a truss with no
    zero mode, i.e. with a pinned node; for a free truss use `waveQ_lower_on` with `meanZero`. -/
theorem waveQ_lower (q : Matrix n n ℝ) (s : ℝ) (hs0 : 0 ≤ s)
    (hbound : ∀ a b : n → ℝ, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) : (1 - s / 2) * (a ⬝ᵥ a + b ⬝ᵥ b) ≤ waveQ q a b :=
  waveQ_lower_on ⊤ q s hs0 (fun a _ b _ => hbound a b) a b trivial trivial

/-- Positivity on all displacements, for a truss with a pinned node (see `waveQ_lower`). -/
theorem waveQ_pos (q : Matrix n n ℝ) (s : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (hbound : ∀ a b : n → ℝ, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) (hab : a ⬝ᵥ a + b ⬝ᵥ b ≠ 0) : 0 < waveQ q a b :=
  waveQ_pos_on ⊤ q s hs0 hs2 (fun a _ b _ => hbound a b) a b trivial trivial hab

/-- A free truss: a uniform displacement stretches no strut, so q·1 = 2·1. -/
def FreeTruss (q : Matrix n n ℝ) : Prop := q *ᵥ (1 : n → ℝ) = (2 : ℝ) • (1 : n → ℝ)

/-- The uniform displacement of a free truss carries no wave energy. -/
theorem waveQ_uniform (q : Matrix n n ℝ) (hq : FreeTruss q) : waveQ q 1 1 = 0 := by
  unfold waveQ; rw [hq, dotProduct_smul, smul_eq_mul]; ring

/-- On a free truss the all-displacements bound forces s ≥ 2, so `waveQ_pos` never applies. -/
theorem free_truss_no_strict_bound [Nonempty n] (q : Matrix n n ℝ) (hq : FreeTruss q) (s : ℝ)
    (hs0 : 0 ≤ s)
    (hbound : ∀ a b : n → ℝ, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b)) : 2 ≤ s := by
  by_contra hs
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have := waveQ_pos q s hs0 (not_le.mp hs) hbound 1 1 (by simp)
  rw [waveQ_uniform q hq] at this
  exact lt_irrefl _ this

/-- Displacements with zero mean: the truss vibrates but does not drift. -/
def meanZero (n : Type*) [Fintype n] : Submodule ℝ (n → ℝ) where
  carrier := {a | (1 : n → ℝ) ⬝ᵥ a = 0}
  add_mem' ha hb := by
    change (1 : n → ℝ) ⬝ᵥ _ = 0 at ha hb ⊢; rw [dotProduct_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c a ha := by
    change (1 : n → ℝ) ⬝ᵥ _ = 0 at ha ⊢; rw [dotProduct_smul, ha, smul_zero]

/-- The leapfrog step of a free symmetric truss maps zero-mean states to zero-mean states. -/
theorem meanZero_invariant (q : Matrix n n ℝ) (hsym : qᵀ = q) (hq : FreeTruss q)
    (a b : n → ℝ) (ha : a ∈ meanZero n) (hb : b ∈ meanZero n) : q *ᵥ a - b ∈ meanZero n := by
  change (1 : n → ℝ) ⬝ᵥ a = 0 at ha
  change (1 : n → ℝ) ⬝ᵥ b = 0 at hb
  change (1 : n → ℝ) ⬝ᵥ (q *ᵥ a - b) = 0
  have h1 : (1 : n → ℝ) ᵥ* q = (2 : ℝ) • (1 : n → ℝ) := by
    rw [← hq, ← Matrix.vecMul_transpose, hsym]
  rw [dotProduct_sub, Matrix.dotProduct_mulVec, h1, smul_dotProduct, ha, hb]; simp

/-- The leapfrog evolution; the state is (x_n, x_{n−1}). -/
def leapfrog (q : Matrix n n ℝ) (a b : n → ℝ) : ℕ → (n → ℝ) × (n → ℝ)
  | 0 => (a, b)
  | k + 1 => (q *ᵥ (leapfrog q a b k).1 - (leapfrog q a b k).2, (leapfrog q a b k).1)

/-- Stability of a free truss: a zero-mean wave stays bounded by its initial energy forever. -/
theorem free_truss_stable (q : Matrix n n ℝ) (hsym : qᵀ = q) (hq : FreeTruss q) (s : ℝ)
    (hs0 : 0 ≤ s)
    (hbound : ∀ a ∈ meanZero n, ∀ b ∈ meanZero n,
      (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) (ha : a ∈ meanZero n) (hb : b ∈ meanZero n) (k : ℕ) :
    (1 - s / 2) * ((leapfrog q a b k).1 ⬝ᵥ (leapfrog q a b k).1 +
      (leapfrog q a b k).2 ⬝ᵥ (leapfrog q a b k).2) ≤ waveQ q a b := by
  have key : (leapfrog q a b k).1 ∈ meanZero n ∧ (leapfrog q a b k).2 ∈ meanZero n ∧
      waveQ q (leapfrog q a b k).1 (leapfrog q a b k).2 = waveQ q a b := by
    induction k with
    | zero => exact ⟨ha, hb, rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      exact ⟨meanZero_invariant q hsym hq _ _ h1 h2, h1,
        (wave_energy_conserved q hsym _ _).trans h3⟩
  rw [← key.2.2]
  exact waveQ_lower_on _ q s hs0 hbound _ _ key.1 key.2.1

end WavePositivity

/-- Two joints, one strut, h²w = 1/2: q = 2 − h²L. -/
noncomputable def twoJointQ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 2, 1 / 2; 1 / 2, 3 / 2]

open Matrix in
/-- The free-truss hypotheses can be met: `twoJointQ` is symmetric and free, and satisfies the
    zero-mean bound with s = 1 < 2. -/
theorem twoJointQ_model : twoJointQᵀ = twoJointQ ∧ FreeTruss twoJointQ ∧
    ∀ a ∈ meanZero (Fin 2), ∀ b ∈ meanZero (Fin 2),
      (a ⬝ᵥ (twoJointQ *ᵥ b)) ^ 2 ≤ 1 ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [twoJointQ]
  · unfold FreeTruss
    ext i; fin_cases i <;> simp [twoJointQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  · intro a ha b hb
    change (1 : Fin 2 → ℝ) ⬝ᵥ a = 0 at ha
    change (1 : Fin 2 → ℝ) ⬝ᵥ b = 0 at hb
    simp only [dotProduct, Fin.sum_univ_two, Pi.one_apply, one_mul] at ha hb
    have ha' : a 1 = -a 0 := by linarith
    have hb' : b 1 = -b 0 := by linarith
    simp only [twoJointQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ha', hb']
    apply le_of_eq; ring

end QTS

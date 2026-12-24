/-
  QTS · LorentzianHingesAndWaves
  Boost holonomy; wave energy conserved and positive under spectral CFL.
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
CFL condition; positivity is proved in 1D (§4) but not here for general q. -/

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

open Matrix in
/-- Spectral CFL: if q's coupling is bounded by s < 2 (|a·qb|² ≤ s² |a|²|b|²), the discrete wave
    energy is at least (1 − s/2)(|a|² + |b|²), hence positive definite. -/
theorem waveQ_lower {n : Type*} [Fintype n] (q : Matrix n n ℝ) (s : ℝ) (hs0 : 0 ≤ s)
    (hbound : ∀ a b : n → ℝ, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) : (1 - s / 2) * (a ⬝ᵥ a + b ⬝ᵥ b) ≤ waveQ q a b := by
  unfold waveQ
  have hA : 0 ≤ a ⬝ᵥ a := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))
  have hB : 0 ≤ b ⬝ᵥ b := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (b i))
  set x := a ⬝ᵥ (q *ᵥ b); set A := a ⬝ᵥ a; set B := b ⬝ᵥ b
  have hx := hbound a b
  have hc : 0 ≤ s * (A + B) / 2 := by positivity
  have hAB : s ^ 2 * A * B ≤ (s * (A + B) / 2) ^ 2 := by nlinarith [sq_nonneg (A - B), sq_nonneg s]
  have : x ≤ s * (A + B) / 2 := by nlinarith
  nlinarith

open Matrix in
theorem waveQ_pos {n : Type*} [Fintype n] (q : Matrix n n ℝ) (s : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (hbound : ∀ a b : n → ℝ, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) (hab : a ⬝ᵥ a + b ⬝ᵥ b ≠ 0) : 0 < waveQ q a b := by
  have hA : 0 ≤ a ⬝ᵥ a := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))
  have hB : 0 ≤ b ⬝ᵥ b := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (b i))
  have hpos : 0 < a ⬝ᵥ a + b ⬝ᵥ b := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  have := waveQ_lower q s hs0 hbound a b
  have : 0 < (1 - s / 2) * (a ⬝ᵥ a + b ⬝ᵥ b) := mul_pos (by linarith) hpos
  linarith

end QTS

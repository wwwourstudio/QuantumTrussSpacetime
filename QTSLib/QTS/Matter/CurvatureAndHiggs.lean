/-
  QTS · CurvatureAndHiggs
  Holonomy around hinges, spinor sign, Higgs mass.
  Sections §35 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Quantum.DynamicalGeometry

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §35 Matter feels curvature; the Higgs mechanism

Transporting a vector around a hinge composes the tetrahedra's rotations into rot(2π − δ) =
rot(−δ): it returns rotated by the deficit angle, and only a flat hinge returns it unchanged.
Spinors are transported at half-angle; a full turn gives −1. The Higgs potential
λ(φ² − v²)² has its minimum at φ = v with curvature V″(v) = 8λv², the Higgs mass². -/

noncomputable def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem rot_add (a b : ℝ) : rot a * rot b = rot (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem hinge_holonomy (δ : ℝ) : rot (2 * π - δ) = rot (-δ) := by
  have : 2 * π - δ = -δ + 2 * π := by ring
  rw [this]; simp [rot, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Matter feels curvature: for |δ| < 2π, parallel transport around a hinge is trivial iff the
    hinge is flat. -/
theorem matter_feels_curvature (δ : ℝ) (h1 : -(2 * π) < δ) (h2 : δ < 2 * π) :
    rot (-δ) = 1 ↔ δ = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [rot] at this
    exact (Real.cos_eq_one_iff_of_lt_of_lt h1 h2).mp this
  · rintro rfl; ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

/-- Spinors: a full 2π turn at half-angle gives −1. -/
theorem spinor_sign : rot (2 * π / 2) = -1 := by
  have : 2 * π / 2 = π := by ring
  rw [this]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

noncomputable def higgsV (lam v φ : ℝ) : ℝ := lam * (φ ^ 2 - v ^ 2) ^ 2

theorem higgs_minimum (lam v φ : ℝ) (hl : 0 ≤ lam) : higgsV lam v v ≤ higgsV lam v φ := by
  unfold higgsV; simp; positivity

theorem higgs_force (lam v φ : ℝ) :
    HasDerivAt (higgsV lam v) (4 * lam * φ * (φ ^ 2 - v ^ 2)) φ := by
  have := (((hasDerivAt_pow 2 φ).sub_const (v ^ 2)).pow 2).const_mul lam
  unfold higgsV; convert this using 1; push_cast; ring

/-- Higgs mass²: the curvature of the potential at its minimum is 8λv². -/
theorem higgs_mass (lam v : ℝ) :
    HasDerivAt (fun φ => 4 * lam * φ * (φ ^ 2 - v ^ 2)) (8 * lam * v ^ 2) v := by
  have := ((hasDerivAt_id' v).mul ((hasDerivAt_pow 2 v).sub_const (v ^ 2))).const_mul (4 * lam)
  convert this using 1
  · ext x; simp only [Pi.mul_apply]; ring
  · push_cast; ring

end QTS

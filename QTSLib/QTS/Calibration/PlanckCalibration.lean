/-
  QTS · PlanckCalibration
  CODATA Planck area; stiffness and κ calibration.
  Sections §32 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Matter.Dirac4DAndSUN

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §32 Calibration: the truss fixed by measured constants

With CODATA values of c, G and ħ, the Planck area is pinned numerically. Requiring the truss
signal speed a√s to equal c with spacing a = ℓ_p fixes the stiffness uniquely, and the Regge
prefactor fixes κ from G. The node mass is not fixed by these. -/

theorem SI_planck_area : 2.61e-70 < lp2 SI ∧ lp2 SI < 2.62e-70 := by
  simp only [lp2, SI]; norm_num

/-- Lattice stiffness is fixed by c and the spacing: a√s = c ⇔ s = c²/a² (for s ≥ 0). -/
theorem stiffness_calibrated (a c s : ℝ) (ha : 0 < a) (hc : 0 < c) (hs : 0 ≤ s) :
    a * Real.sqrt s = c ↔ s = c ^ 2 / a ^ 2 := by
  constructor
  · intro h
    have hsq : Real.sqrt s = c / a := by field_simp; linarith
    have := Real.sq_sqrt hs
    rw [hsq] at this; rw [← this]; field_simp
  · intro h
    have e : c ^ 2 / a ^ 2 = (c / a) ^ 2 := by ring
    rw [h, e, Real.sqrt_sq (by positivity)]; field_simp

/-- Truss stiffness κ ↔ Newton's constant: κ = c⁴/(8πG) ⇔ G = c⁴/(8πκ). -/
theorem kappa_calibrated (κ G c : ℝ) (hκ : 0 < κ) (hG : 0 < G) (hc : 0 < c) :
    κ = c ^ 4 / (8 * π * G) ↔ G = c ^ 4 / (8 * π * κ) := by
  have := Real.pi_pos
  constructor <;> intro h <;> rw [h] <;> field_simp

end QTS

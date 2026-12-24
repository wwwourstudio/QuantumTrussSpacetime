/-
  QTS · RadiationAndLensing
  Einstein ring, black-hole evaporation, gravitational-wave inspiral.
  Sections §51 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.LatticeLimits

open Real Filter Topology

namespace QTS

/-! ## §51 Lensing, evaporation, inspiral

Standard results whose input laws are taken from GR and Hawking (1974), not from the truss. -/

/-- Einstein ring: deflection 4GM/(c²b) with impact parameter b = θ·D_L, on a source straight
    behind the lens, gives θ² = 4GM·D_LS/(c²·D_L·D_S). -/
theorem einstein_ring (G M c θ DL DS DLS : ℝ) (hc : c ≠ 0) (hθ : θ ≠ 0) (hL : DL ≠ 0)
    (hS : DS ≠ 0) (lens : θ = 4 * G * M / (c ^ 2 * (θ * DL)) * DLS / DS) :
    θ ^ 2 = 4 * G * M * DLS / (c ^ 2 * DL * DS) := by
  have h : θ * θ = θ * (4 * G * M / (c ^ 2 * (θ * DL)) * DLS / DS) := by rw [← lens]
  rw [sq, h]; field_simp

/-- Hawking evaporation Ṁ = −k/M² burns M³ at the constant rate 3k, so lifetime ∝ M³. -/
theorem evaporation_rate (M : ℝ → ℝ) (k t : ℝ) (hM : M t ≠ 0)
    (law : HasDerivAt M (-k / M t ^ 2) t) : HasDerivAt (fun s => M s ^ 3) (-3 * k) t := by
  refine (law.fun_pow 3).congr_deriv ?_
  push_cast; field_simp

/-- Gravitational-wave inspiral ṙ = −β/r³ (Peters 1964) shrinks r⁴ at the constant rate 4β, so
    the time to merge is r⁴/(4β). -/
theorem inspiral_rate (r : ℝ → ℝ) (β t : ℝ) (hr : r t ≠ 0)
    (law : HasDerivAt r (-β / r t ^ 3) t) : HasDerivAt (fun s => r s ^ 4) (-4 * β) t := by
  refine (law.fun_pow 4).congr_deriv ?_
  push_cast; field_simp

end QTS

/-
  QTS · CollapseAndVacuum
  Saturating collapse caps density; Poisson counting.
  Sections §42 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Relativity.LightAsLink

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §42 Collapse, vacuum counting

Collapse (Oppenheimer–Snyder interior with an effective density). If the expansion rate obeys
H² = κ·ρ_eff with ρ_eff = ρ(1 − α x), x ≥ 0 the density in units of the member scale, then:
a saturating law (α > 0) can stop collapse, because H² ≥ 0 forces α·x ≤ 1; a non-saturating law
(α ≤ 0) never lets H² reach zero, so there is no turning point and the collapse runs on.
The member law is a hypothesis; QTS has not derived it.

Vacuum counting (Sorkin): Poisson fluctuation √N in N elements gives δN/N = 1/√N; for the past
4-volume of the observable universe, N ≈ 10²⁴⁴, this is 10⁻¹²². That the fluctuation sets Λ is
an assumption (unimodular conjugacy), not proved here. -/

/-- A saturating member law caps density: H² = κρ(1 − αx) ≥ 0 with κ, ρ > 0 forces αx ≤ 1. -/
theorem saturating_caps_density (κ ρ α x : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hH : 0 ≤ κ * (ρ * (1 - α * x))) : α * x ≤ 1 := by
  have h1 : 0 ≤ ρ * (1 - α * x) := by
    by_contra h; push Not at h; nlinarith
  by_contra h; push Not at h; nlinarith

/-- Without saturation there is no bounce: for α ≤ 0, x ≥ 0, ρ > 0 the effective density stays
    at least ρ > 0, so H² = κρ_eff never reaches zero. -/
theorem no_saturation_no_bounce (κ ρ α x : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hα : α ≤ 0)
    (hx : 0 ≤ x) : 0 < κ * (ρ * (1 - α * x)) := by
  have : 0 ≤ -α * x := mul_nonneg (by linarith) hx
  have : 0 < ρ * (1 - α * x) := by nlinarith
  positivity

/-- Poisson counting: √N / N = 1/√N. -/
theorem poisson_relative_fluctuation (N : ℝ) (hN : 0 < N) :
    Real.sqrt N / N = 1 / Real.sqrt N := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  rw [div_eq_div_iff hN.ne' hs.ne', one_mul, Real.mul_self_sqrt hN.le]

/-- At N = 10²⁴⁴ elements the relative fluctuation is 10⁻¹²². -/
theorem sorkin_number : 1 / Real.sqrt ((10 : ℝ) ^ 244) = 1 / (10 : ℝ) ^ 122 := by
  have : (10 : ℝ) ^ 244 = ((10 : ℝ) ^ 122) ^ 2 := by rw [← pow_mul]
  rw [this, Real.sqrt_sq (by positivity)]

end QTS

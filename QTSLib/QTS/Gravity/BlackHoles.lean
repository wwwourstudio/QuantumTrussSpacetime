/-
  QTS · BlackHoles
  Horizon radius, area-law entropy, Hawking temperature.
  Sections §12 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Relativity.SpecialRelativity

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §12 Black holes on the truss

A black hole is a joint so compacted that escape speed reaches c. Its horizon struts carry the
Bekenstein–Hawking entropy, and differentiating that entropy gives the Hawking temperature. -/

/-- Horizon radius: escape speed √(2GM/r) equals c exactly at r = 2GM/c². This is the
    Newtonian (Michell–Laplace) argument; that it matches the GR Schwarzschild radius
    exactly is a known coincidence, not a derivation of GR. -/
theorem horizon_radius (G M c r : ℝ) (hr : 0 < r) (hc : 0 < c) :
    2 * G * M / r = c ^ 2 ↔ r = 2 * G * M / c ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hr.ne', eq_div_iff hc2]
  constructor <;> intro h <;> linear_combination -h

/-- Horizon entropy S/k_B = A/(4ℓ_p²) with A = 4π r_s². For a mass M this is 4πGM²/(ħc). -/
noncomputable def bhEntropy (M : ℝ) : ℝ := 4 * π * K.G * M ^ 2 / (K.ħ * K.c)

theorem bhEntropy_area_law (M : ℝ) :
    bhEntropy K M = 4 * π * (2 * K.G * M / K.c ^ 2) ^ 2 / (4 * lp2 K) := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos
  unfold bhEntropy lp2; field_simp; ring

/-- Area law from struts: if every horizon strut carries entropy s and occupies area a_cell,
    the entropy is A·s/a_cell. Bekenstein–Hawking is the calibration s/a_cell = 1/(4ℓ_p²). -/
theorem strut_area_law (A s acell : ℝ) (_hcell : 0 < acell) (calib : s / acell = 1 / (4 * lp2 K)) :
    (A / acell) * s = A / (4 * lp2 K) := by
  have := lp2_pos K
  rw [div_mul_eq_mul_div, mul_div_assoc, calib]; ring

/-- Hawking temperature from the first law dE = T dS, with E = Mc²:
    dS/dM = 8πGM/(ħc), so k_B T = c²/(dS/dM) = ħc³/(8πGM). -/
theorem bhEntropy_deriv (M : ℝ) :
    HasDerivAt (bhEntropy K) (8 * π * K.G * M / (K.ħ * K.c)) M := by
  have := ((hasDerivAt_pow 2 M).const_mul (4 * π * K.G)).div_const (K.ħ * K.c)
  unfold bhEntropy
  convert this using 1; ring

theorem hawking_temperature (M : ℝ) (hM : 0 < M) :
    K.c ^ 2 / (8 * π * K.G * M / (K.ħ * K.c)) = K.ħ * K.c ^ 3 / (8 * π * K.G * M) := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos; have := Real.pi_pos
  field_simp

/-- Heavier black holes are colder. -/
theorem hawking_colder_when_heavier (M₁ M₂ : ℝ) (h₁ : 0 < M₁) (h : M₁ < M₂) :
    K.ħ * K.c ^ 3 / (8 * π * K.G * M₂) < K.ħ * K.c ^ 3 / (8 * π * K.G * M₁) := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos; have := Real.pi_pos
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  exact mul_lt_mul_of_pos_left h (by positivity)

end QTS

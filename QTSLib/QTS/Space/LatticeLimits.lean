/-
  QTS · LatticeLimits
  Jeans collapse on a truss, a density no mode survives, and light timing.
  Sections §50 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.GalaxyTest

open Real Filter Topology

namespace QTS

/-! ## §50 Limits set by the spacing

**Jeans collapse on a truss.** Pressure resists collapse with ω² = 4s sin²(ka/2) (§3), gravity
drives it with −4πGρ. In the continuum short waves always win. On a truss the pressure term is at
most 4s, so above ρ = s/(πG) every wavelength collapses (`all_modes_collapse_iff`). With c = a√s
and a = ℓ_p that density is c⁵/(πħG²), the Planck density over π (`critical_density_planck`).
This uses the usual Jeans assumption of a uniform background and linear, Newtonian gravity, which
cannot be trusted at that density; it says where the model's own pressure support ends.

**Light timing.** Truss light has group speed c·cos(ka/2), so high-energy light lags by a
fraction at most (ka)²/8. Quadratic-dispersion limits quote v = c(1 − (3/2)(E/E₂)²), which makes
the truss value E₂ = √12·ħc/a. LHAASO's GRB 221009A limit, E₂ > 6 × 10⁻⁸ E_P, then requires
a < 6 × 10⁷ ℓ_p along a truss axis (`spacing_bound`). A Planck-scale truss passes easily. -/

/-- Squared frequency of a density wave on a self-gravitating truss. -/
noncomputable def jeansSq (s a G ρ k : ℝ) : ℝ :=
  4 * s * Real.sin (k * a / 2) ^ 2 - 4 * π * G * ρ

/-- Every wavelength collapses iff the density exceeds s/(πG). -/
theorem all_modes_collapse_iff (s a G ρ : ℝ) (hs : 0 ≤ s) (ha : a ≠ 0) :
    (∀ k, jeansSq s a G ρ k < 0) ↔ s < π * G * ρ := by
  unfold jeansSq
  constructor
  · intro h
    have h1 := h (π / a)
    have e : π / a * a / 2 = π / 2 := by field_simp
    rw [e, Real.sin_pi_div_two] at h1
    linarith
  · intro h k
    have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one (k * a / 2)) hs
    linarith

/-- With truss signal speed c = a√s and a = ℓ_p, the critical density s/(πG) is c⁵/(πħG²). -/
theorem critical_density_planck (K : Consts) (s : ℝ) (hs : s = K.c ^ 2 / lp K ^ 2) :
    s / (π * K.G) = K.c ^ 5 / (K.ħ * K.G ^ 2) / π := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos; have := Real.pi_pos
  rw [hs, lp_sq]; unfold lp2; field_simp

/-- Group speed of truss light: dω/dk = c·cos(ka/2) for ω = (2c/a) sin(ka/2). -/
theorem truss_group_speed (c a k : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun k => 2 * c / a * Real.sin (k * a / 2)) (c * Real.cos (k * a / 2)) k := by
  have h := ((((hasDerivAt_id' k).mul_const a).div_const 2).sin).const_mul (2 * c / a)
  refine h.congr_deriv ?_
  field_simp

/-- The fractional lag 1 − v/c of truss light lies between 0 and (ka)²/8. -/
theorem truss_light_lag (a k : ℝ) :
    0 ≤ 1 - Real.cos (k * a / 2) ∧ 1 - Real.cos (k * a / 2) ≤ (k * a) ^ 2 / 8 := by
  refine ⟨by linarith [Real.cos_le_one (k * a / 2)], ?_⟩
  have := Real.one_sub_sq_div_two_le_cos (x := k * a / 2)
  nlinarith

/-- Matching (E·a/ħc)²/8 to (3/2)(E/E₂)² gives E₂² = 12(ħc/a)²; a limit E₂ > 6 × 10⁻⁸ ħc/ℓ_p
    then gives a < 6 × 10⁷ ℓ_p. -/
theorem spacing_bound (hc a l E₂ : ℝ) (h0 : 0 < hc) (ha : 0 < a) (hl : 0 < l)
    (hmatch : E₂ ^ 2 = 12 * (hc / a) ^ 2) (hlim : 6e-8 * (hc / l) < E₂) : a < 6e7 * l := by
  have h1 : (6e-8 * (hc / l)) ^ 2 < 12 * (hc / a) ^ 2 := by
    rw [← hmatch]; exact pow_lt_pow_left₀ hlim (by positivity) two_ne_zero
  have h2 : (6e-8 * (hc / l)) ^ 2 = hc ^ 2 * (36e-16 / l ^ 2) := by ring
  have h3 : 12 * (hc / a) ^ 2 = hc ^ 2 * (12 / a ^ 2) := by ring
  rw [h2, h3] at h1
  have h4 := lt_of_mul_lt_mul_left h1 (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h4
  by_contra hn
  push Not at hn
  have h5 : (6e7 * l) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
  have : 0 < l ^ 2 := by positivity
  norm_num at h4 h5
  nlinarith

end QTS

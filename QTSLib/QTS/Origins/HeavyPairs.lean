/-
  QTS · Light, air and cosmic rays
  Lagging light finds it harder to turn into matter.
  Section §103 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.Histories

open Real

namespace QTS

/-! ## §103 Light, air and cosmic rays

Very energetic light hitting the air turns into pairs of matter. On a truss light lags, so that gets harder: `pair_cost`.
With Planck-length struts it starts near 2 × 10¹⁷ eV: `pair_energy`. Big showers from cosmic rays pass that, so they can test
it; `docs/cosmic-ray-test.md` does.

What is not proved. `fastEnergy` keeps only the leading part of the lag and assumes that all matter lags like light. How much
rarer pairs become, and what a telescope then sees, comes from published work, not from here. -/

/-- On a compact set, a continuous function that is always positive stays above some fixed positive number. -/
theorem stays_above {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsCompact s) {f : α → ℝ}
    (hf : ContinuousOn f s) (pos : ∀ x ∈ s, 0 < f x) : ∃ c > 0, ∀ x ∈ s, c ≤ f x := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1, one_pos, fun x h => absurd h (Set.notMem_empty x)⟩
  · obtain ⟨m, hm, least⟩ := hs.exists_isMinOn ne hf
    exact ⟨f m, pos m hm, fun x hx => least hx⟩

namespace HeavyPairs

/-- Energy of a fast particle of mass m and momentum q on a truss, to leading order: the truss takes away χq³/(24E_P²),
    for matter and light alike (§66, §68). -/
noncomputable def fastEnergy (m EP χ q : ℝ) : ℝ := q + m ^ 2 / (2 * q) - χ * q ^ 3 / (24 * EP ^ 2)

/-- **Light finds it harder to make matter.** When light of momentum k makes a pair that shares it as z and 1 − z, the
    energy missing is that of ordinary physics with m² replaced by m² + χk⁴z²(1−z)²/(4E_P²). The air has to supply it. -/
theorem pair_cost (m EP χ k z : ℝ) (hk : 0 < k) (hP : 0 < EP) (h0 : 0 < z) (h1 : z < 1) :
    fastEnergy m EP χ (z * k) + fastEnergy m EP χ ((1 - z) * k) - fastEnergy 0 EP χ k
      = (m ^ 2 + χ * k ^ 4 * (z * (1 - z)) ^ 2 / (4 * EP ^ 2)) / (2 * k * (z * (1 - z))) := by
  have : 1 - z ≠ 0 := by linarith
  unfold fastEnergy
  field_simp
  ring

/-- Here matter lags as well as light, and that hides part of the cost: at most ¾ of light's own lag is left. So a limit
    found by letting light lag alone has to be weakened before it is used on a truss. -/
theorem matter_lag_helps (χ k z : ℝ) (hχ : 0 ≤ χ) (hk : 0 < k) :
    χ * k ^ 3 * (1 - z ^ 3 - (1 - z) ^ 3) / 24 ≤ 3 / 4 * (χ * k ^ 3 / 24) := by
  have : 1 - z ^ 3 - (1 - z) ^ 3 ≤ 3 / 4 := by nlinarith [sq_nonneg (2 * z - 1)]
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ χ * k ^ 3 by positivity)
  linarith

/-- The cost of an evenly shared pair doubles where χk⁴ = 64m²E_P². -/
theorem pair_cost_doubles (m EP χ k : ℝ) (hP : 0 < EP) :
    m ^ 2 + χ * k ^ 4 * (1 / 2 * (1 - 1 / 2)) ^ 2 / (4 * EP ^ 2) = 2 * m ^ 2 ↔ χ * k ^ 4 = 64 * m ^ 2 * EP ^ 2 := by
  constructor <;> intro h
  · field_simp at h; linarith
  · rw [h]; field_simp; ring

/-- **Where to look.** With struts a Planck length long and χ = 1, that happens for light of 2.2 × 10¹⁷ eV: less than a
    tenth of the energy at which pions change (§66). -/
theorem pair_energy (k : ℝ) (hk : 0 < k) (h : k ^ 4 = 64 * (5.10999e5) ^ 2 * (1.22089e28) ^ 2) :
    2.2e17 < k ∧ k < 2.3e17 := by
  constructor
  · refine lt_of_pow_lt_pow_left₀ 4 hk.le ?_
    rw [h]; norm_num
  · refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [h]; norm_num

/-- **What a limit says about strut length.** Write light's lag as E² = k² − k⁴/M². For struts of s Planck lengths,
    M² = 12E_P²/(χs²). If M is at least M₀, struts are no longer than √12·E_P/(M₀√χ) Planck lengths. -/
theorem limit_bounds_struts (EP χ s M M₀ : ℝ) (hP : 0 < EP) (hχ : 0 < χ) (hs : 0 < s) (h0 : 0 < M₀)
    (hM : M ^ 2 = 12 * EP ^ 2 / (χ * s ^ 2)) (limit : M₀ ≤ M) : s ≤ √12 * EP / (M₀ * √χ) := by
  have a : M₀ ^ 2 ≤ 12 * EP ^ 2 / (χ * s ^ 2) := hM ▸ pow_le_pow_left₀ h0.le limit 2
  rw [le_div_iff₀ (by positivity)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [le_div_iff₀ (by positivity)] at a
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hχ.le, Real.sq_sqrt (by norm_num)]
  linarith
end HeavyPairs

end QTS

/-
  QTS · SizeOfUniverse
  What a very large universe, and a crystal, settle about speeds.
  Section §81 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.OneGeometry
import QTS.Targets.LagOfLight

open Real Filter Topology

namespace QTS

/-! ## §81 Does the size of the universe settle the one-speed question?

Even the part we can see is vastly larger than a strut, and the whole may be far larger, or without
end. No result here uses its size. Being large settles two things, but not a third.

* **Long waves forget the struts.** With κ the phase per strut, the squared speed is λ to within
  λκ²/8, in every direction (`long_wave_speed`). So the leading behaviour used in §69 and §80 is all
  that matters for waves much longer than a strut.
* **Distance measures speeds.** Two signals that leave together and arrive within a time T after a
  distance D have speeds that differ by at most c₁c₂T/D (`speed_from_arrival`). The larger D, the
  sharper the test. For GW170817, D is about 130 million light years and T about 2 seconds.
* **Size does not make two speeds equal.** If they differ, the gap in arrival grows in proportion to
  the distance and passes any bound (`size_shows_difference`).

So the size of the universe turns the last number of §80 into a measurement. It does not replace
it.

**The truss is like a crystal.** In an ordinary crystal size does not even out directions either. A
cubic crystal has three stiffnesses, and its compression waves run equally fast in every direction
only if C₁₁ = C₁₂ + 2C₄₄ (`crystal_even_iff`), whatever its size. Copper fails this. Gravity on a cubic
truss escapes, because it ignores relabelling and springs do not (`cube_geometry`, §80). -/

section SizeOfUniverse

theorem long_wave_speed (lam κ : ℝ) (n : Fin 3 → ℝ) (hl : 0 ≤ lam) (stable : lam ≤ 1 / 3)
    (hn : ∑ i, n i ^ 2 = 1) (h0 : κ ≠ 0) (h1 : |κ| ≤ 1) :
    |tickPhase lam 0 (fun i => κ * n i) ^ 2 / κ ^ 2 - lam| ≤ lam * κ ^ 2 / 8 := by
  have h := cubic_lag lam κ n hl stable hn
  have χ0 : 0 ≤ lagFactor lam n := lagFactor_nonneg lam (by simp; linarith) n hn
  have χ1 : lagFactor lam n ≤ 1 := by
    have n1 : ∀ i, n i ^ 2 ≤ 1 := fun i => by
      rw [← hn]; exact Finset.single_le_sum (f := fun i => n i ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have q1 : ∑ i, n i ^ 4 ≤ 1 := by
      rw [← hn]; exact Finset.sum_le_sum fun i _ => by nlinarith [n1 i, sq_nonneg (n i)]
    unfold lagFactor; linarith
  have k0 : 0 < κ ^ 2 := by positivity
  have k1 : κ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg κ) h1
  have b0 : 0 ≤ lam * κ ^ 4 := by positivity
  have b1 : lam * κ ^ 4 * lagFactor lam n ≤ lam * κ ^ 4 := mul_le_of_le_one_right b0 χ1
  have b2 : 0 ≤ lam * κ ^ 4 * lagFactor lam n := mul_nonneg b0 χ0
  have b3 : lam * κ ^ 6 ≤ lam * κ ^ 4 := by
    have : lam * κ ^ 6 = lam * κ ^ 4 * κ ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_right b0 k1
  have e : tickPhase lam 0 (fun i => κ * n i) ^ 2 / κ ^ 2 - lam
      = (tickPhase lam 0 (fun i => κ * n i) ^ 2 - lam * κ ^ 2) / κ ^ 2 := by field_simp
  have t : lam * κ ^ 2 * (1 - lagFactor lam n * κ ^ 2 / 12)
      = lam * κ ^ 2 - lam * κ ^ 4 * lagFactor lam n / 12 := by ring
  rw [t, abs_le] at h
  rw [e, abs_div, abs_of_pos k0, div_le_iff₀ k0, abs_le]
  have g : lam * κ ^ 2 / 8 * κ ^ 2 = lam * κ ^ 4 / 8 := by ring
  rw [g]
  constructor <;> linarith [h.1, h.2]

/-- Gap between the arrivals of two signals that set out together. -/
theorem arrival_gap (D c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hD : 0 ≤ D) :
    |D / c₁ - D / c₂| = D * |c₁ - c₂| / (c₁ * c₂) := by
  have : D / c₁ - D / c₂ = -(D * (c₁ - c₂)) / (c₁ * c₂) := by field_simp; ring
  rw [this, abs_div, abs_neg, abs_mul, abs_of_nonneg hD, abs_of_pos (mul_pos h₁ h₂)]

/-- Arrival within T after a distance D bounds the difference of the speeds. -/
theorem speed_from_arrival (D T c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hD : 0 < D)
    (together : |D / c₁ - D / c₂| ≤ T) : |c₁ - c₂| ≤ c₁ * c₂ * T / D := by
  rw [arrival_gap D c₁ c₂ h₁ h₂ hD.le, div_le_iff₀ (mul_pos h₁ h₂)] at together
  rw [le_div_iff₀ hD]; linarith

/-- Different speeds are not hidden by size: the gap passes any bound T once the universe is large
    enough. -/
theorem size_shows_difference (c₁ c₂ T : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (ne : c₁ ≠ c₂) :
    ∃ D₀, ∀ D, D₀ < D → 0 ≤ D → T < |D / c₁ - D / c₂| := by
  have d : 0 < |c₁ - c₂| := abs_pos.mpr (sub_ne_zero.mpr ne)
  refine ⟨T * (c₁ * c₂) / |c₁ - c₂|, fun D hD h0 => ?_⟩
  rw [arrival_gap D c₁ c₂ h₁ h₂ h0, lt_div_iff₀ (mul_pos h₁ h₂)]
  exact (div_lt_iff₀ d).mp hD

/-- Density times squared speed of a compression wave along n in a cubic crystal with stiffnesses
    C₁₁, C₁₂ and C₄₄, projected on the direction of travel (the Christoffel form). -/
def crystalWave (C11 C12 C44 : ℝ) (n : Fin 3 → ℝ) : ℝ :=
  C11 * ∑ i, n i ^ 4 + (C12 + 2 * C44) * ∑ i, ∑ j, if i = j then 0 else n i ^ 2 * n j ^ 2

/-- An ordinary cubic crystal is the same in every direction only for one special stiffness. -/
theorem crystal_even_iff (C11 C12 C44 : ℝ) :
    (∀ n m : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 → ∑ i, m i ^ 2 = 1 →
      crystalWave C11 C12 C44 n = crystalWave C11 C12 C44 m) ↔ C11 = C12 + 2 * C44 := by
  constructor
  · intro h
    have := h ![1, 0, 0] ![3 / 5, 4 / 5, 0] (by simp [Fin.sum_univ_three])
      (by simp [Fin.sum_univ_three]; norm_num)
    simp [crystalWave, Fin.sum_univ_three] at this
    linarith
  · intro h
    have e : ∀ n : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 → crystalWave C11 C12 C44 n = C11 := fun n hn => by
      rw [Fin.sum_univ_three] at hn
      simp only [crystalWave, ← h, Fin.sum_univ_three]
      simp
      linear_combination C11 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + 1) * hn
    intro n m hn hm
    rw [e n hn, e m hm]

end SizeOfUniverse

end QTS

/-
  QTS · Testability
  What observation can and cannot settle about the truss.
  Sections §71 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Targets.LagOfLight

open Real Filter Topology

namespace QTS

/-! ## §71 Can observation show that space is a truss?

**It can refute any given strut length.** Light on a truss of spacing a runs measurably slow in every
direction with χ > 0 (`lag_is_visible`). A measurement that finds light on time to within δ therefore
bounds the spacing (`lag_bounds_spacing`).

**It cannot refute every strut length.** For any finite range of energies and any precision there
are struts short enough to pass (`short_struts_pass`).

**Nor can finding no lag confirm the truss**, since smooth space predicts the same. What would count as
evidence is a lag with the pattern χ = Σ nᵢ⁴ − λ over the sky. So QTS becomes testable only once it
commits to a strut length; the Planck length is that commitment. -/

section Testability

theorem lag_is_visible (lam a k : ℝ) (n : Fin 3 → ℝ) (hl : 0 < lam) (stable : lam ≤ 1 / 3)
    (ha : 0 < a) (hn : ∑ i, n i ^ 2 = 1) (long : (k * a) ^ 2 ≤ 5 / 4 * lagFactor lam n) :
    k ^ 2 * (lagFactor lam n * (k * a) ^ 2 / 24) ≤ k ^ 2 - lightEnergy lam a k n ^ 2 := by
  have h := (abs_le.mp (energy_lag lam a k n hl stable ha hn)).2
  have x0 := sq_nonneg (k * a)
  have : k ^ 2 * (k * a) ^ 4 / 30 ≤ k ^ 2 * (lagFactor lam n * (k * a) ^ 2 / 24) := by
    have : (k * a) ^ 2 * (k * a) ^ 2 ≤ 5 / 4 * lagFactor lam n * (k * a) ^ 2 :=
      mul_le_mul_of_nonneg_right long x0
    have := mul_le_mul_of_nonneg_left this (sq_nonneg k)
    nlinarith
  linarith

/-- Light found on time to within δ bounds the strut length. -/
theorem lag_bounds_spacing (lam a k δ : ℝ) (n : Fin 3 → ℝ) (hl : 0 < lam) (stable : lam ≤ 1 / 3)
    (ha : 0 < a) (hk : 0 < k) (hn : ∑ i, n i ^ 2 = 1)
    (long : (k * a) ^ 2 ≤ 5 / 4 * lagFactor lam n)
    (onTime : k ^ 2 - lightEnergy lam a k n ^ 2 ≤ δ * k ^ 2) :
    lagFactor lam n * (k * a) ^ 2 ≤ 24 * δ := by
  have h := (lag_is_visible lam a k n hl stable ha hn long).trans onTime
  have k2 : 0 < k ^ 2 := by positivity
  have : lagFactor lam n * (k * a) ^ 2 / 24 ≤ δ :=
    le_of_mul_le_mul_left (by linarith) k2
  linarith

/-- However far and however finely light is measured, short enough struts pass. -/
theorem short_struts_pass (lam K ε : ℝ) (hl : 0 < lam) (stable : lam ≤ 1 / 3) (hε : 0 < ε) :
    ∃ a₀ > 0, ∀ a, 0 < a → a ≤ a₀ → ∀ k, |k| ≤ K → ∀ n : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 →
      |lightEnergy lam a k n ^ 2 - k ^ 2| ≤ ε := by
  set M := 1 + K ^ 2 with hM
  have M1 : 1 ≤ M := by nlinarith [sq_nonneg K]
  refine ⟨min 1 ε / M, by positivity, fun a ha ha0 k hk n hn => ?_⟩
  have kM : k ^ 2 ≤ M := by nlinarith [sq_abs k, abs_nonneg k]
  have aM : a * M ≤ min 1 ε := by rwa [le_div_iff₀ (by positivity)] at ha0
  have a1 : a * M ≤ 1 := aM.trans (min_le_left _ _)
  have a2 : a * M ≤ ε := aM.trans (min_le_right _ _)
  have h := energy_lag lam a k n hl stable ha hn
  have χ0 : 0 ≤ lagFactor lam n := lagFactor_nonneg lam (by simp; linarith) n hn
  have χ1 : lagFactor lam n ≤ 1 := by
    have n1 : ∀ i, n i ^ 2 ≤ 1 := fun i => by
      rw [← hn]; exact Finset.single_le_sum (f := fun i => n i ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have q1 : ∑ i, n i ^ 4 ≤ 1 := by
      rw [← hn]; exact Finset.sum_le_sum fun i _ => by nlinarith [n1 i, sq_nonneg (n i)]
    unfold lagFactor; linarith
  set x := k ^ 2 * (k * a) ^ 2 with hx
  have x0 : 0 ≤ x := by positivity
  have xb : x ≤ (a * M) ^ 2 := by
    have : x = a ^ 2 * (k ^ 2 * k ^ 2) := by rw [hx]; ring
    rw [this, mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg k]) (sq_nonneg a)
  have xε : x ≤ ε := by nlinarith [mul_pos ha (by linarith : 0 < M)]
  have y1 : (k * a) ^ 2 ≤ 1 := by
    have : (k * a) ^ 2 ≤ (a * M) ^ 2 := by
      rw [mul_pow, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg a)
    nlinarith [mul_pos ha (by linarith : 0 < M)]
  have e4 : k ^ 2 * (k * a) ^ 4 = x * (k * a) ^ 2 := by rw [hx]; ring
  have z1 : x * (k * a) ^ 2 ≤ x := by nlinarith
  have z2 : lagFactor lam n * x ≤ x := by nlinarith
  have z3 : 0 ≤ lagFactor lam n * x := by positivity
  rw [e4] at h
  rw [abs_le] at h ⊢
  have t : k ^ 2 * (1 - lagFactor lam n * (k * a) ^ 2 / 12) = k ^ 2 - lagFactor lam n * x / 12 := by
    rw [hx]; ring
  rw [t] at h
  constructor <;> linarith [h.1, h.2]

end Testability

end QTS

/-
  QTS · StrutPatterns
  Which strut patterns slow light equally in every direction.
  Sections §73 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Targets.LagOfLight

open Real Filter Topology

namespace QTS

/-! ## §73 Does every truss slow light unevenly?

No. The direction dependence belongs to the cubic pattern, not to trusses in general. Add struts
along the face diagonals of each cube. The lag is then the same in every direction exactly when each
axis strut has twice the weight of each diagonal one (`even_lag_iff`); the cubic truss alone never
achieves it (`cubic_uneven`). With that pattern χ = 1 − λ everywhere (`even_lag`).

The lag itself stays. Stability requires λ ≤ 3/4 for this pattern, so χ ≥ 1/4 (`even_still_lags`).

So the eight spots on the sky (§66) test the cubic pattern, while the lag tests the truss idea more
widely. In the even pattern no direction escapes, so by the leading-order formula the loss of pion
production in §66 would hold over the whole sky. -/

section StrutPatterns

/-- Lag coefficient Σ w p⁴ for axis struts of weight u and face-diagonal struts of weight v. -/
def quartic (u v : ℝ) (n : Fin 3 → ℝ) : ℝ :=
  u * (n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) + v * ((n 0 + n 1) ^ 4 + (n 0 - n 1) ^ 4 + (n 0 + n 2) ^ 4
    + (n 0 - n 2) ^ 4 + (n 1 + n 2) ^ 4 + (n 1 - n 2) ^ 4)

theorem quartic_eq (u v : ℝ) (n : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1) :
    quartic u v n = 6 * v + (u - 2 * v) * (n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) := by
  rw [Fin.sum_univ_three] at hn
  have : n 2 ^ 2 = 1 - n 0 ^ 2 - n 1 ^ 2 := by linarith
  have h4 : n 2 ^ 4 = (1 - n 0 ^ 2 - n 1 ^ 2) ^ 2 := by rw [← this]; ring
  unfold quartic
  linear_combination (12 * v * (n 0 ^ 2 + n 1 ^ 2)) * this + 6 * v * h4

/-- The lag is the same in every direction iff axis struts weigh twice as much as diagonals. -/
theorem even_lag_iff (u v : ℝ) :
    (∀ n m : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 → ∑ i, m i ^ 2 = 1 → quartic u v n = quartic u v m) ↔
      u = 2 * v := by
  constructor
  · intro h
    have := h ![1, 0, 0] ![3 / 5, 4 / 5, 0] (by simp [Fin.sum_univ_three])
      (by simp [Fin.sum_univ_three]; norm_num)
    rw [quartic_eq _ _ _ (by simp [Fin.sum_univ_three]),
      quartic_eq _ _ _ (by simp [Fin.sum_univ_three]; norm_num)] at this
    norm_num at this
    linarith
  · intro h n m hn hm
    rw [quartic_eq u v n hn, quartic_eq u v m hm, h]; ring

/-- Axis struts alone never slow light evenly. -/
theorem cubic_uneven (u : ℝ) (hu : u ≠ 0) :
    ¬ ∀ n m : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 → ∑ i, m i ^ 2 = 1 → quartic u 0 n = quartic u 0 m := by
  rw [even_lag_iff]; simpa using hu

/-- The even pattern: three axis struts of weight 1/3 and six face diagonals of weight 1/6. -/
noncomputable def evenWeight : Fin 9 → ℝ := ![1/3, 1/3, 1/3, 1/6, 1/6, 1/6, 1/6, 1/6, 1/6]

def evenStruts (n : Fin 3 → ℝ) : Fin 9 → ℝ :=
  ![n 0, n 1, n 2, n 0 + n 1, n 0 - n 1, n 0 + n 2, n 0 - n 2, n 1 + n 2, n 1 - n 2]

/-- Light on the even pattern has lag factor 1 − λ in every direction. -/
theorem even_lag (lam κ : ℝ) (n : Fin 3 → ℝ) (hl : 0 ≤ lam) (stable : lam ≤ 1 / 2)
    (hn : ∑ i, n i ^ 2 = 1) :
    |strutPhase lam evenWeight (fun j => κ * evenStruts n j) ^ 2
        - lam * κ ^ 2 * (1 - (1 - lam) * κ ^ 2 / 12)| ≤ lam * κ ^ 6 / 16 := by
  have hn' := hn
  rw [Fin.sum_univ_three] at hn'
  have w0 : ∀ j, 0 ≤ evenWeight j := by
    intro j; fin_cases j <;> simp [evenWeight]
  have sw : ∑ j, evenWeight j = 2 := by simp [evenWeight, Fin.sum_univ_succ]; norm_num
  have s2 : ∑ j, evenWeight j * evenStruts n j ^ 2 = 1 := by
    simp [evenWeight, evenStruts, Fin.sum_univ_succ]; linear_combination hn'
  have s4 : ∑ j, evenWeight j * evenStruts n j ^ 4 = 1 := by
    have : ∑ j, evenWeight j * evenStruts n j ^ 4 = quartic (1 / 3) (1 / 6) n := by
      simp [evenWeight, evenStruts, quartic, Fin.sum_univ_succ]; ring
    rw [this, quartic_eq _ _ n hn]; ring
  have p2 : ∀ j, evenStruts n j ^ 2 ≤ 2 := by
    have a0 := sq_nonneg (n 0); have a1 := sq_nonneg (n 1); have a2 := sq_nonneg (n 2)
    intro j; fin_cases j <;> simp [evenStruts] <;>
      nlinarith [sq_nonneg (n 0 + n 1), sq_nonneg (n 0 - n 1), sq_nonneg (n 0 + n 2),
        sq_nonneg (n 0 - n 2), sq_nonneg (n 1 + n 2), sq_nonneg (n 1 - n 2)]
  have s6 : ∑ j, evenWeight j * evenStruts n j ^ 6 ≤ 2 := by
    calc _ ≤ ∑ j, 2 * (evenWeight j * evenStruts n j ^ 4) := Finset.sum_le_sum fun j _ => by
          have : 0 ≤ evenWeight j * evenStruts n j ^ 4 := mul_nonneg (w0 j) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left (p2 j) this]
      _ = 2 := by rw [← Finset.mul_sum, s4, mul_one]
  have h := strut_lag lam κ evenWeight (evenStruts n) hl w0 (by rw [sw]; linarith) s2
  rw [s4] at h
  refine h.trans ?_
  have : (∑ j, evenWeight j * evenStruts n j ^ 6) / 360 + lam * 1 / 72 + lam ^ 2 / 6 ≤ 1 / 16 := by
    nlinarith
  calc _ ≤ lam * κ ^ 6 * (1 / 16) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- Waves on the even pattern are all stable only if λ ≤ 3/4, so the lag factor 1 − λ is at least
    1/4 and light lags in every direction. -/
theorem even_still_lags (lam : ℝ)
    (stable : ∀ θ : Fin 3 → ℝ, -1 ≤ 1 - lam * ∑ j, evenWeight j * (1 - Real.cos (evenStruts θ j))) :
    1 / 4 ≤ 1 - lam := by
  have h := stable ![π, π, 0]
  have e : Real.cos (π + π) = 1 := by rw [← two_mul, Real.cos_two_pi]
  simp [evenWeight, evenStruts, Fin.sum_univ_succ, e] at h
  norm_num at h
  linarith

end StrutPatterns

end QTS

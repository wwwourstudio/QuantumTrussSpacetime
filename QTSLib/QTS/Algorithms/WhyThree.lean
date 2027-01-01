/-
  QTS · WhyThree
  Worlds you can both orbit and leave exist only in three dimensions.
  Sections §65 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.CausalityChecker

open Real Filter Topology

namespace QTS

/-! ## §65 Why three dimensions?

Let space have d dimensions, and let a mass's pull spread evenly over the surface around it, as in
§9b. That surface grows as r^(d−1), so the pull falls as 1/r^(d−1).

* **Orbits.** A circular orbit survives a small push iff d < 4 (`orbit_stable_iff`). In four
  dimensions or more, a planet nudged inward falls in and one nudged outward is lost.
* **Escape.** A mass can be escaped iff d ≥ 3 (`escape_iff_dimension`). In one or two dimensions the
  climb costs unlimited energy.
* **Both** hold iff d = 3 (`only_three`).

The orbit half is Ehrenfest's argument of 1917; the escape half is the criterion of §48. Gravity is
Newtonian and orbits are slow. This says what three dimensions make possible. It does not say why
the truss should have three, which QTS takes as given. -/

section Dimension

/-- Radial acceleration at distance r of a body with angular momentum L (per unit mass), pulled
    with strength k/r^(d−1). -/
noncomputable def radialAccel (L k : ℝ) (d : ℕ) (r : ℝ) : ℝ := L ^ 2 / r ^ 3 - k / r ^ (d - 1)

/-- At a circular orbit the acceleration changes with r at the rate (d − 4)L²/r⁴. -/
theorem radialAccel_deriv (L k : ℝ) (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r)
    (circular : radialAccel L k d r = 0) :
    HasDerivAt (radialAccel L k d) (((d : ℝ) - 4) * L ^ 2 / r ^ 4) r := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h1 : HasDerivAt (fun r : ℝ => L ^ 2 / r ^ 3) (-(L ^ 2 * (3 * r ^ 2)) / (r ^ 3) ^ 2) r := by
    refine ((hasDerivAt_const r (L ^ 2)).div (hasDerivAt_pow 3 r) (by positivity)).congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun r : ℝ => k / r ^ n) (-(k * (n * r ^ (n - 1))) / (r ^ n) ^ 2) r := by
    refine ((hasDerivAt_const r k).div (hasDerivAt_pow n r) (by positivity)).congr_deriv ?_
    ring
  have h := h1.sub h2
  have hk : k = L ^ 2 * r ^ n / r ^ 3 := by
    simp only [radialAccel, Nat.add_sub_cancel] at circular
    have hn : r ^ n ≠ 0 := by positivity
    field_simp at circular ⊢
    linarith
  have hpow : (n : ℝ) * r ^ (n - 1) * r = n * r ^ n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring
  have e : ((n + 1 : ℕ) - 4 : ℝ) * L ^ 2 / r ^ 4 =
      -(L ^ 2 * (3 * r ^ 2)) / (r ^ 3) ^ 2 - -(k * (n * r ^ (n - 1))) / (r ^ n) ^ 2 := by
    have hn : r ^ n ≠ 0 := by positivity
    have h3 : (n : ℝ) * r ^ (n - 1) = n * r ^ n / r := by rw [eq_div_iff hr.ne']; exact hpow
    rw [h3, hk]; push_cast
    field_simp
    ring
  rw [e]
  exact h

/-- A circular orbit is stable (a push outward pulls it back in) iff space has fewer than four
    dimensions. -/
theorem orbit_stable_iff (L k : ℝ) (hL : L ≠ 0) (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r)
    (circular : radialAccel L k d r = 0) : deriv (radialAccel L k d) r < 0 ↔ d < 4 := by
  rw [(radialAccel_deriv L k d hd r hr circular).deriv, mul_div_assoc]
  have hp : 0 < L ^ 2 / r ^ 4 := by positivity
  have h : ((d : ℝ) - 4) * (L ^ 2 / r ^ 4) < 0 ↔ (d : ℝ) < 4 :=
    ⟨fun h => by by_contra hn; push Not at hn; nlinarith, fun h => by nlinarith⟩
  rw [h]; exact_mod_cast Iff.rfl

/-- With struts per shell growing as r^(d−1), an isolated mass can be escaped iff d ≥ 3. -/
theorem escape_iff_dimension (T : ShellTruss) (N : ℕ) (hM : 0 < T.enclosed N)
    (hvac : ∀ i, N < i → T.m i = 0) (κ : ℝ) (hκ : 0 < κ) (d : ℕ) (hd : 1 ≤ d)
    (hw : ∀ n, T.w n = κ * (n + 1) ^ (d - 1)) : T.Escapable N ↔ 3 ≤ d := by
  rw [T.escape_iff N hM hvac]
  have e : (fun n => 1 / T.w n) =
      fun n : ℕ => κ⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ (d - 1)) := by
    funext n; rw [hw n]; push_cast; rw [one_div, one_div, mul_inv]
  rw [e, summable_mul_left_iff (inv_ne_zero hκ.ne'),
    summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (d - 1)) 1,
    Real.summable_one_div_nat_pow]
  omega

/-- Stable orbits and escape together single out three dimensions. -/
theorem only_three (T : ShellTruss) (N : ℕ) (hM : 0 < T.enclosed N)
    (hvac : ∀ i, N < i → T.m i = 0) (κ : ℝ) (hκ : 0 < κ) (d : ℕ) (hd : 1 ≤ d)
    (hw : ∀ n, T.w n = κ * (n + 1) ^ (d - 1)) (L k : ℝ) (hL : L ≠ 0) (r : ℝ) (hr : 0 < r)
    (circular : radialAccel L k d r = 0) :
    (deriv (radialAccel L k d) r < 0 ∧ T.Escapable N) ↔ d = 3 := by
  rw [orbit_stable_iff L k hL d hd r hr circular,
    escape_iff_dimension T N hM hvac κ hκ d hd hw]
  omega

end Dimension

end QTS

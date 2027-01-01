/-
  QTS · LagOfLight
  The lag of light, proved with an error bound, on any pattern of struts.
  Sections §68 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.OnePrinciple

open Real Filter Topology

namespace QTS

/-! ## §68 The lag of light, proved

§66 used the expansion E² ≈ k²(1 − χ(ka)²/12) without proving it. Here it is proved with an error
bound, for any pattern of struts. Strut j has weight w j and the wave advances by phase κ·p j along
it. The weights are scaled so that Σ w p² = 1, which makes c the speed of long waves. With
Q = Σ w p⁴, the lag factor is χ = Q − λ (`strut_lag`). On the cubic truss Q = Σ nᵢ⁴, the formula of
the paper (`cubic_lag`, `energy_lag`). -/

section Lag

theorem nonneg_of_slope (f f' : ℝ → ℝ) (h : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hp : ∀ x, 0 ≤ x → 0 ≤ f' x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have m : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (h y).continuousAt.continuousWithinAt)
    (fun y _ => (h y).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [(h y).deriv]
      rw [interior_Ici] at hy
      exact hp y (le_of_lt hy))
  have := m (Set.self_mem_Ici) hx hx
  rwa [h0] at this

/-- Cosine lies between two Taylor sums. -/
theorem cos_between (x : ℝ) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have pw : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun y : ℝ => y ^ n) (n * x ^ (n - 1)) x :=
    fun n x => hasDerivAt_pow n x
  have s1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - x + x ^ 3 / 6 :=
    nonneg_of_slope _ (fun x => Real.cos x - 1 + x ^ 2 / 2)
      (fun x => (((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add
        ((pw 3 x).div_const 6)).congr_deriv (by norm_num; ring)) (by simp)
      fun x _ => by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have c1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 4 / 24 - x ^ 2 / 2 - Real.cos x + 1 :=
    nonneg_of_slope _ (fun x => Real.sin x - x + x ^ 3 / 6)
      (fun x => ((((pw 4 x).div_const 24).sub ((pw 2 x).div_const 2)).sub
        (Real.hasDerivAt_cos x)).add_const 1 |>.congr_deriv (by norm_num; ring)) (by simp) s1
  have s2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 5 / 120 - x ^ 3 / 6 + x - Real.sin x :=
    nonneg_of_slope _ (fun x => x ^ 4 / 24 - x ^ 2 / 2 - Real.cos x + 1)
      (fun x => ((((pw 5 x).div_const 120).sub ((pw 3 x).div_const 6)).add (hasDerivAt_id x)).sub
        (Real.hasDerivAt_sin x) |>.congr_deriv (by norm_num; ring)) (by simp) c1
  have c2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - 1 + x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 :=
    nonneg_of_slope _ (fun x => x ^ 5 / 120 - x ^ 3 / 6 + x - Real.sin x)
      (fun x => ((((Real.hasDerivAt_cos x).sub_const 1).add ((pw 2 x).div_const 2)).sub
        ((pw 4 x).div_const 24)).add ((pw 6 x).div_const 720) |>.congr_deriv
          (by norm_num; ring)) (by simp) s2
  have a := c1 |x| (abs_nonneg x)
  have b := c2 |x| (abs_nonneg x)
  rw [Real.cos_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs] at a
  rw [Real.cos_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring,
    show |x| ^ 6 = (|x| ^ 2) ^ 3 by ring, sq_abs] at b
  constructor <;> nlinarith

/-- The arithmetic behind `strut_lag`: cos Ω = 1 − u and W = Ω² pin W down to third order. -/
theorem lag_arith (u W L X Y : ℝ) (W0 : 0 ≤ W) (L0 : 0 ≤ L) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (rough : W ≤ 5 / 2 * L) (uL : u ≤ L / 2) (ulo : L / 2 - X / 2 ≤ u)
    (uhi : u ≤ L / 2 - X / 2 + Y / 2) (c0 : u ≤ W / 2) (c1 : W / 2 - W ^ 2 / 24 ≤ u)
    (c2 : u ≤ W / 2 - W ^ 2 / 24 + W ^ 3 / 720) :
    |W - (L - X + L ^ 2 / 12)| ≤ Y + L * X / 6 + L ^ 3 / 6 := by
  have L3 : 0 ≤ L ^ 3 := by positivity
  have LX : 0 ≤ L * X := mul_nonneg L0 X0
  have W2 : W ^ 2 ≤ 25 / 4 * L ^ 2 := by
    calc W ^ 2 ≤ (5 / 2 * L) ^ 2 := pow_le_pow_left₀ W0 rough 2
      _ = _ := by ring
  have W3 : W ^ 3 ≤ 125 / 8 * L ^ 3 := by
    calc W ^ 3 ≤ (5 / 2 * L) ^ 3 := pow_le_pow_left₀ W0 rough 3
      _ = _ := by ring
  have WL : W ≤ L + 25 / 48 * L ^ 2 := by linarith
  have up : W ^ 2 ≤ L ^ 2 + 2 * L ^ 3 := by
    rcases le_total W L with h | h
    · linarith [pow_le_pow_left₀ W0 h 2]
    · have q := mul_le_mul (show W - L ≤ 25 / 48 * L ^ 2 by linarith)
        (show W + L ≤ 7 / 2 * L by linarith) (by linarith) (by positivity)
      have e1 : (W - L) * (W + L) = W ^ 2 - L ^ 2 := by ring
      have e2 : 25 / 48 * L ^ 2 * (7 / 2 * L) = 175 / 96 * L ^ 3 := by ring
      rw [e1, e2] at q
      linarith
  have lo : L ^ 2 - 2 * (L * X) ≤ W ^ 2 := by
    have h1 : L * (L - X) ≤ L * W := mul_le_mul_of_nonneg_left (by linarith) L0
    have h2 := sq_nonneg (W - L)
    have e1 : (W - L) ^ 2 = W ^ 2 - 2 * (L * W) + L ^ 2 := by ring
    have e2 : L * (L - X) = L ^ 2 - L * X := by ring
    linarith
  rw [abs_le]
  constructor <;> linarith

variable {ι : Type*} [Fintype ι]

/-- Phase per tick of light when strut j, of weight w j, sees phase θ j. -/
noncomputable def strutPhase (lam : ℝ) (w θ : ι → ℝ) : ℝ :=
  Real.arccos (1 - lam * ∑ j, w j * (1 - Real.cos (θ j)))

theorem strutPhase_cubic (lam : ℝ) (θ : ι → ℝ) :
    strutPhase lam (fun _ => 1) θ = tickPhase lam 0 θ := by
  simp [strutPhase, tickPhase]

/-- The lag of light on any pattern of struts, with its error. -/
theorem strut_lag (lam κ : ℝ) (w p : ι → ℝ) (hl : 0 ≤ lam) (hw : ∀ j, 0 ≤ w j)
    (stable : lam * ∑ j, w j ≤ 1) (unit : ∑ j, w j * p j ^ 2 = 1) :
    |strutPhase lam w (fun j => κ * p j) ^ 2
        - lam * κ ^ 2 * (1 - (∑ j, w j * p j ^ 4 - lam) * κ ^ 2 / 12)|
      ≤ lam * κ ^ 6 * ((∑ j, w j * p j ^ 6) / 360 + lam * (∑ j, w j * p j ^ 4) / 72
          + lam ^ 2 / 6) := by
  set Q := ∑ j, w j * p j ^ 4 with hQ
  set R := ∑ j, w j * p j ^ 6 with hR
  set T := ∑ j, w j * (1 - Real.cos (κ * p j)) with hT
  set Ω := strutPhase lam w (fun j => κ * p j) with hΩ
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  have R0 : 0 ≤ R := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  have T0 : 0 ≤ T := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j) (by linarith [Real.cos_le_one (κ * p j)])
  have T2 : T ≤ 2 * ∑ j, w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [Real.neg_one_le_cos (κ * p j), hw j]
  have eT : ∑ j, w j * ((κ * p j) ^ 2 / 2 - (κ * p j) ^ 4 / 24) = κ ^ 2 / 2 - κ ^ 4 * Q / 24 := by
    have : ∀ j, w j * ((κ * p j) ^ 2 / 2 - (κ * p j) ^ 4 / 24)
        = κ ^ 2 / 2 * (w j * p j ^ 2) - κ ^ 4 / 24 * (w j * p j ^ 4) := fun j => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, unit, ← hQ]; ring
  have eR : ∑ j, w j * ((κ * p j) ^ 6 / 720) = κ ^ 6 * R / 720 := by
    have : ∀ j, w j * ((κ * p j) ^ 6 / 720) = κ ^ 6 / 720 * (w j * p j ^ 6) := fun j => by ring
    simp only [this, ← Finset.mul_sum, ← hR]; ring
  have Tlo : κ ^ 2 / 2 - κ ^ 4 * Q / 24 ≤ T := by
    rw [← eT]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by linarith [(cos_between (κ * p j)).2]) (hw j)
  have Thi : T ≤ κ ^ 2 / 2 - κ ^ 4 * Q / 24 + κ ^ 6 * R / 720 := by
    rw [← eT, ← eR, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [(cos_between (κ * p j)).1]) (hw j)
  have Thalf : T ≤ κ ^ 2 / 2 := by
    have : ∑ j, w j * ((κ * p j) ^ 2 / 2) = κ ^ 2 / 2 := by
      have : ∀ j, w j * ((κ * p j) ^ 2 / 2) = κ ^ 2 / 2 * (w j * p j ^ 2) := fun j => by ring
      simp only [this, ← Finset.mul_sum, unit, mul_one]
    rw [← this]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by linarith [Real.one_sub_sq_div_two_le_cos (x := κ * p j)]) (hw j)
  have cΩ : Real.cos Ω = 1 - lam * T :=
    Real.cos_arccos (by nlinarith) (by nlinarith [mul_nonneg hl T0])
  have Ω0 : 0 ≤ Ω := Real.arccos_nonneg _
  have Ωπ : Ω ≤ π := Real.arccos_le_pi _
  -- a first, rough bound on Ω²
  set W := Ω ^ 2 with hW
  have W0 : 0 ≤ W := sq_nonneg _
  set L := lam * κ ^ 2 with hL
  have L0 : 0 ≤ L := mul_nonneg hl (sq_nonneg _)
  have TL : lam * T ≤ L / 2 := by rw [hL]; nlinarith
  have rough : W ≤ 5 / 2 * L := by
    have h := Real.cos_le_one_sub_mul_cos_sq (x := Ω) (by rw [abs_of_nonneg Ω0]; exact Ωπ)
    rw [cΩ] at h
    have pi2 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have : 2 / π ^ 2 * W ≤ L / 2 := by linarith
    have e : W = π ^ 2 / 2 * (2 / π ^ 2 * W) := by field_simp
    have : W ≤ π ^ 2 / 2 * (L / 2) := by
      rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have hi := (cos_between Ω).1
  have lo := (cos_between Ω).2
  rw [cΩ, show Ω ^ 4 = W ^ 2 by rw [hW]; ring] at lo
  rw [cΩ, show Ω ^ 4 = W ^ 2 by rw [hW]; ring, show Ω ^ 6 = W ^ 3 by rw [hW]; ring] at hi
  have lT1 := mul_le_mul_of_nonneg_left Tlo hl
  have lT2 := mul_le_mul_of_nonneg_left Thi hl
  have t : lam * κ ^ 2 * (1 - (Q - lam) * κ ^ 2 / 12)
      = L - lam * (κ ^ 4 * Q / 12) + L ^ 2 / 12 := by rw [hL]; ring
  have g : lam * κ ^ 6 * (R / 360 + lam * Q / 72 + lam ^ 2 / 6)
      = lam * (κ ^ 6 * R) / 360 + L * (lam * (κ ^ 4 * Q / 12)) / 6 + L ^ 3 / 6 := by
    rw [hL]; ring
  have low := Real.one_sub_sq_div_two_le_cos (x := Ω)
  rw [cΩ] at low
  rw [t, g]
  exact lag_arith (lam * T) W L _ _ W0 L0 (by positivity) (by positivity) rough TL
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The cubic truss in three dimensions: χ = Σ nᵢ⁴ − λ, with error at most λκ⁶/30. -/
theorem cubic_lag (lam κ : ℝ) (n : Fin 3 → ℝ) (hl : 0 ≤ lam) (stable : lam ≤ 1 / 3)
    (hn : ∑ i, n i ^ 2 = 1) :
    |tickPhase lam 0 (fun i => κ * n i) ^ 2
        - lam * κ ^ 2 * (1 - lagFactor lam n * κ ^ 2 / 12)| ≤ lam * κ ^ 6 / 30 := by
  have h := strut_lag lam κ (fun _ => 1) n hl (fun _ => zero_le_one)
    (by simp; linarith) (by simpa using hn)
  rw [strutPhase_cubic] at h
  simp only [one_mul] at h
  have n1 : ∀ i, n i ^ 2 ≤ 1 := fun i => by
    rw [← hn]; exact Finset.single_le_sum (f := fun i => n i ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have q1 : ∑ i, n i ^ 4 ≤ 1 := by
    rw [← hn]; exact Finset.sum_le_sum fun i _ => by nlinarith [n1 i, sq_nonneg (n i)]
  have r1 : ∑ i, n i ^ 6 ≤ 1 := by
    rw [← hn]; exact Finset.sum_le_sum fun i _ => by
      nlinarith [n1 i, sq_nonneg (n i), pow_le_one₀ (sq_nonneg (n i)) (n1 i) (n := 2),
        mul_le_mul_of_nonneg_left (pow_le_one₀ (sq_nonneg (n i)) (n1 i) (n := 2)) (sq_nonneg (n i))]
  have q0 : 0 ≤ ∑ i, n i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  refine h.trans ?_
  have k0 : 0 ≤ lam * κ ^ 6 := by positivity
  have : (∑ i, n i ^ 6) / 360 + lam * (∑ i, n i ^ 4) / 72 + lam ^ 2 / 6 ≤ 1 / 30 := by nlinarith
  calc _ ≤ lam * κ ^ 6 * (1 / 30) := mul_le_mul_of_nonneg_left this k0
    _ = _ := by ring

/-- Energy of light with wave number k along n: strut length a, tick √λ·a, units ħ = c = 1. -/
noncomputable def lightEnergy (lam a k : ℝ) (n : Fin 3 → ℝ) : ℝ :=
  tickPhase lam 0 (fun i => k * a * n i) / (Real.sqrt lam * a)

/-- The formula used in §59–§66 and the paper: E² = k²(1 − χ(ka)²/12), to within k²(ka)⁴/30. -/
theorem energy_lag (lam a k : ℝ) (n : Fin 3 → ℝ) (hl : 0 < lam) (stable : lam ≤ 1 / 3)
    (ha : 0 < a) (hn : ∑ i, n i ^ 2 = 1) :
    |lightEnergy lam a k n ^ 2 - k ^ 2 * (1 - lagFactor lam n * (k * a) ^ 2 / 12)|
      ≤ k ^ 2 * (k * a) ^ 4 / 30 := by
  have h := cubic_lag lam (k * a) n hl.le stable hn
  have d : 0 < lam * a ^ 2 := by positivity
  have e : lightEnergy lam a k n ^ 2 - k ^ 2 * (1 - lagFactor lam n * (k * a) ^ 2 / 12)
      = (tickPhase lam 0 (fun i => k * a * n i) ^ 2
        - lam * (k * a) ^ 2 * (1 - lagFactor lam n * (k * a) ^ 2 / 12)) / (lam * a ^ 2) := by
    unfold lightEnergy
    rw [div_pow, mul_pow, Real.sq_sqrt hl.le]; field_simp
  rw [e, abs_div, abs_of_pos d, div_le_iff₀ d]
  refine h.trans (le_of_eq ?_); ring

end Lag

end QTS

/-
  QTS · StrutResponse
  How struts respond to weak gravity: what the rules force, a candidate extension, and its tests.
  Sections §56 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.AreWeAlone

open Real Filter Topology

namespace QTS

/-! ## §56 How struts respond to weak gravity

§49 left one question open: does QTS force struts to answer weak gravity with flux ∝ g², as galaxies
without unseen mass require?

**The rules as they stand say no.** A strut storing energy ½wg² pulls with wg
(`strut_pull_linear`), and any continuous response that obeys superposition is proportional to g
(`superposition_linear`). With area-law cuts such curves are not flat
(`superposed_curves_not_flat`).

**A candidate extra rule.** Suppose a strut pulls through its thermal vibrations, at the temperature
kT = ħg/(2πc) that goes with acceleration g (Unruh; equipartition as in Verlinde 2010). When g is
small, vibrations freeze. A body with D-dimensional vibrations keeps the fraction (g/a_D)^D, so the
flux goes as g^(D+1), and with area-law cuts rotation curves are flat iff D = 1
(`flat_iff_one_dimensional`). Struts *are* one-dimensional. The full Debye formula confirms it: the
weak-field response is exactly quadratic in the limit (`debye_weak_field`). That one-dimensional
Debye vibrations give MOND was found by Li and Chang (2010, arXiv:1005.1169); the truss adds a
reason for the one dimension, and a strut length to test it with.

**It fails two tests.**
* *Scale.* Strut length L sets a_D = 4πc²/L. Fitting galaxies needs struts longer than
  4.4 × 10²⁷ m, ten times the radius of the observable universe (`galaxy_strut_length`). Planck-length
  struts give a_D > 10⁵² m/s², so ordinary gravity would be frozen too (`planck_struts_frozen`).
* *Solar system.* At strong field the Debye response leaves an extra pull of at least a_D/6
  (`debye_solar_excess`). Planet tracking allows only about 10⁻⁴ a₀. The "simple" MOND law of §49
  leaves at least a₀/2 and fails in the same way (`soft_solar_excess`).

Vibrations of the whole truss avoid the scale problem but are three-dimensional, D = 3, and then
curves are not flat. So neither the present rules nor this extension replaces unseen mass. -/

section ExistingRules

/-- Existing rule: a strut storing energy ½wg² pulls with wg. -/
theorem strut_pull_linear (w g : ℝ) : HasDerivAt (fun x => w * x ^ 2 / 2) (w * g) g := by
  refine (((hasDerivAt_pow 2 g).const_mul w).div_const 2).congr_deriv ?_
  push_cast; ring

/-- Superposition forces the ordinary response: if fields add and the response is continuous, it is
    proportional to g. -/
theorem superposition_linear (f : ℝ → ℝ) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hc : Continuous f) (g : ℝ) : f g = f 1 * g := by
  have h := ((AddMonoidHom.mk' f hadd).toRealLinearMap hc).map_smul g 1
  simp only [smul_eq_mul, mul_one] at h
  have h' : f g = g * f 1 := h
  rw [h']; ring

/-- Under the area law that response (p = 1) does not give flat rotation curves. -/
theorem superposed_curves_not_flat (C M : ℝ) (hC : 0 < C) (hM : 0 < M) :
    ¬ ∀ r > 0, r * powerField C 2 1 M r = 1 * powerField C 2 1 M 1 := by
  rw [flat_iff_response_eq_dimension C 2 1 M hC hM one_ne_zero]; norm_num

end ExistingRules

section FreezeOut

/-- A strut of evenly spaced vibration frequencies δ, 2δ, …, Nδ has min(N, ⌊ω/δ⌋) of them at or
    below ω: in one dimension the number of active modes grows in proportion to ω. -/
theorem strut_mode_count (N : ℕ) (δ ω : ℝ) (hδ : 0 < δ) (hω : 0 ≤ ω) :
    ((Finset.Icc 1 N).filter fun j : ℕ => (j : ℝ) * δ ≤ ω).card = min N ⌊ω / δ⌋₊ := by
  have h : ((Finset.Icc 1 N).filter fun j : ℕ => (j : ℝ) * δ ≤ ω)
      = Finset.Icc 1 (min N ⌊ω / δ⌋₊) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hδ, and_assoc]
  rw [h, Nat.card_Icc, Nat.add_sub_cancel]

/-- Fraction of D-dimensional vibrations still active at field g, with freezing field a. -/
noncomputable def activeFraction (D : ℕ) (a g : ℝ) : ℝ := min 1 ((g / a) ^ D)

/-- Above the freezing field the response is the ordinary one. -/
theorem strong_response (D : ℕ) (S a g : ℝ) (ha : 0 < a) (hg : a ≤ g) :
    S * g * activeFraction D a g = S * g := by
  have h : 1 ≤ (g / a) ^ D := one_le_pow₀ ((one_le_div₀ ha).mpr hg)
  unfold activeFraction; rw [min_eq_left h, mul_one]

/-- Below it the flux is S·g^(D+1)/a^D. -/
theorem weak_response (D : ℕ) (S a g : ℝ) (ha : 0 < a) (hg0 : 0 ≤ g) (hg : g ≤ a) :
    S * g * activeFraction D a g = S / a ^ D * g ^ (D + 1) := by
  have h : (g / a) ^ D ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one₀ ha).mpr hg)
  unfold activeFraction; rw [min_eq_right h, div_pow, pow_succ]; field_simp

/-- With area-law cuts, frozen-out response gives flat rotation curves iff the vibrations are
    one-dimensional. -/
theorem flat_iff_one_dimensional (D : ℕ) (C M : ℝ) (hC : 0 < C) (hM : 0 < M) :
    (∀ r > 0, r * powerField C 2 ((D : ℝ) + 1) M r = 1 * powerField C 2 ((D : ℝ) + 1) M 1) ↔
      D = 1 := by
  rw [flat_iff_response_eq_dimension C 2 _ M hC hM (by positivity)]
  constructor
  · intro h
    have : (D : ℝ) = 1 := by linarith
    exact_mod_cast this
  · rintro rfl; norm_num

end FreezeOut

section Debye
open MeasureTheory

/-- Planck's share of energy in a vibration with ħω = t·kT, relative to equipartition. -/
noncomputable def planckShare (t : ℝ) : ℝ := t / (Real.exp t - 1)

/-- One-dimensional Debye fraction at x = a_D/g. -/
noncomputable def debyeOne (x : ℝ) : ℝ := (∫ t in (0 : ℝ)..x, planckShare t) / x

/-- The limiting constant ∫₀^∞ t/(eᵗ − 1) dt. (Its value is π²/6; only 0 < · ≤ 2 is used.) -/
noncomputable def debyeConst : ℝ := ∫ t in Set.Ioi (0 : ℝ), planckShare t

theorem planckShare_pos (t : ℝ) (ht : 0 < t) : 0 < planckShare t :=
  div_pos ht (by linarith [Real.add_one_lt_exp ht.ne'])

theorem planckShare_le_exp (t : ℝ) (ht : 0 < t) : planckShare t ≤ Real.exp (-(1 / 2) * t) := by
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ t / 2 by positivity)
  rw [Real.sinh_eq] at h
  have h1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht.ne']
  unfold planckShare
  rw [div_le_iff₀ h1, mul_sub, mul_one, ← Real.exp_add]
  have e1 : -(1 / 2) * t + t = t / 2 := by ring
  have e2 : -(1 / 2) * t = -(t / 2) := by ring
  rw [e1, e2]; linarith

theorem planckShare_le_quad (t : ℝ) (ht : 0 < t) : planckShare t ≤ 1 - t / 2 + t ^ 2 / 4 := by
  have h := Real.quadratic_le_exp_of_nonneg ht.le
  have h1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht.ne']
  have h2 : 0 ≤ 1 - t / 2 + t ^ 2 / 4 := by nlinarith [sq_nonneg (t - 1)]
  unfold planckShare
  rw [div_le_iff₀ h1]
  have h3 := mul_le_mul_of_nonneg_left (show t + t ^ 2 / 2 ≤ Real.exp t - 1 by linarith) h2
  have h4 : 0 < t ^ 4 := by positivity
  nlinarith

theorem planckShare_integrable : IntegrableOn planckShare (Set.Ioi 0) := by
  have hg := exp_neg_integrableOn_Ioi 0 (show (0 : ℝ) < 1 / 2 by norm_num)
  refine Integrable.mono' hg ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_id.div (Real.continuous_exp.continuousOn.sub continuousOn_const) ?_
    intro t ht
    have ht0 : 0 < t := ht
    have h1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht0.ne']
    exact h1.ne'
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    rw [Real.norm_of_nonneg (planckShare_pos t ht).le]
    exact planckShare_le_exp t ht

theorem debyeConst_bounds : 0 < debyeConst ∧ debyeConst ≤ 2 := by
  constructor
  · unfold debyeConst
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ planckShare_integrable]
    · have : Set.Ioi (0 : ℝ) ⊆ Function.support planckShare ∩ Set.Ioi 0 :=
        fun t ht => ⟨(planckShare_pos t ht).ne', ht⟩
      exact lt_of_lt_of_le (by simp) (measure_mono this)
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun t ht => (planckShare_pos t ht).le)
  · have h := setIntegral_mono_on planckShare_integrable
      (exp_neg_integrableOn_Ioi 0 (show (0 : ℝ) < 1 / 2 by norm_num)) measurableSet_Ioi
      fun t ht => planckShare_le_exp t ht
    rw [integral_exp_mul_Ioi (by norm_num)] at h
    refine h.trans (le_of_eq ?_)
    norm_num

/-- Weak field, exactly: flux per unit strut capacity, g·D₁(a/g), divided by g² tends to
    debyeConst/a as g → 0. One-dimensional struts answer weak gravity quadratically. -/
theorem debye_weak_field (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => g * debyeOne (a / g) / g ^ 2) (𝓝[>] 0) (𝓝 (debyeConst / a)) := by
  have hx : Tendsto (fun g : ℝ => a / g) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ha
  have h := (intervalIntegral_tendsto_integral_Ioi 0 planckShare_integrable hx).div_const a
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : 0 < g := hg
  unfold debyeOne; field_simp

theorem debyeOne_le (x : ℝ) (hx : 0 < x) : debyeOne x ≤ 1 - x / 4 + x ^ 2 / 12 := by
  have hi : IntervalIntegrable planckShare volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    exact planckShare_integrable.mono_set Set.Ioc_subset_Ioi_self
  have hq : IntervalIntegrable (fun t : ℝ => 1 - t / 2 + t ^ 2 / 4) volume 0 x :=
    (by fun_prop : Continuous fun t : ℝ => 1 - t / 2 + t ^ 2 / 4).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hx.le hi hq
    fun t ht => planckShare_le_quad t ht.1
  have e : ∫ t in (0 : ℝ)..x, (1 - t / 2 + t ^ 2 / 4) = x - x ^ 2 / 4 + x ^ 3 / 12 := by
    have hd : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun s : ℝ => s - s ^ 2 / 4 + s ^ 3 / 12)
        (1 - t / 2 + t ^ 2 / 4) t := by
      intro t _
      refine (((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 4)).add
        ((hasDerivAt_pow 3 t).div_const 12)).congr_deriv ?_
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hq]; ring
  unfold debyeOne
  rw [div_le_iff₀ hx]
  rw [e] at h
  refine h.trans (le_of_eq ?_); ring

/-- Solar-system test: at any field g ≥ a the Debye response leaves an extra pull, beyond Newton's
    gN = g·D₁(a/g), of at least a/6. -/
theorem debye_solar_excess (a g : ℝ) (ha : 0 < a) (hg : a ≤ g) :
    a / 6 ≤ g - g * debyeOne (a / g) := by
  have hg0 : 0 < g := ha.trans_le hg
  have hx : 0 < a / g := by positivity
  have hx1 : a / g ≤ 1 := (div_le_one₀ hg0).mpr hg
  have h := debyeOne_le (a / g) hx
  have h1 : a / g / 6 ≤ 1 - debyeOne (a / g) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hg0.le
  have e : g * (a / g / 6) = a / 6 := by field_simp
  rw [e] at h2; linarith

end Debye

/-- The "simple" law of §49 leaves an extra pull of at least a₀/2 at any field g ≥ a₀. -/
theorem soft_solar_excess (gN a₀ g : ℝ) (ha : 0 < a₀) (hg : a₀ ≤ g)
    (law : g ^ 2 / (g + a₀) = gN) : a₀ / 2 ≤ g - gN := by
  have hg0 : 0 < g := ha.trans_le hg
  have e : g - gN = g * a₀ / (g + a₀) := by rw [← law]; field_simp; ring
  rw [e, div_le_div_iff₀ two_pos (by positivity)]; nlinarith

/-- A strut of length L has top frequency 2c/L (§3); the field whose Unruh temperature matches it,
    2πcω, is 4πc²/L. -/
theorem freezing_field (c L : ℝ) : 2 * π * c * (2 * c / L) = 4 * π * c ^ 2 / L := by ring

/-- Matching the galaxy scale a₀ = 1.2 × 10⁻¹⁰ m/s² requires a_D = debyeConst·a₀, hence struts over
    4.4 × 10²⁷ m long: ten times the radius of the observable universe. -/
theorem galaxy_strut_length (L : ℝ) (hL : 0 < L)
    (hfit : 4 * π * SI.c ^ 2 / L = debyeConst * 1.2e-10) : 4.4e27 < L := by
  have hC := debyeConst_bounds.2
  have hπ := Real.pi_gt_d2
  rw [div_eq_iff hL.ne'] at hfit
  have hc : (8.98e16 : ℝ) < SI.c ^ 2 := by norm_num [SI]
  have h1 : 4 * 3.14 * 8.98e16 < 4 * π * SI.c ^ 2 := by nlinarith
  have h2 : debyeConst * 1.2e-10 * L ≤ 2 * 1.2e-10 * L := by
    refine mul_le_mul_of_nonneg_right ?_ hL.le
    linarith
  have h3 : 4 * 3.14 * 8.98e16 < 2 * 1.2e-10 * L := by linarith
  norm_num at h3 ⊢
  linarith

/-- Planck-length struts freeze below 10⁵² m/s², so every field in ordinary astronomy would count
    as weak and Newton's law would fail on Earth. -/
theorem planck_struts_frozen : 1e52 < 4 * π * SI.c ^ 2 / lp SI := by
  have hl : 0 < lp SI := Real.sqrt_pos.mpr (lp2_pos SI)
  have hu : lp SI < 1e-34 := by
    unfold lp
    rw [Real.sqrt_lt' (by norm_num)]
    unfold lp2; norm_num [SI]
  have hπ := Real.pi_gt_three
  have hc : (8.98e16 : ℝ) < SI.c ^ 2 := by norm_num [SI]
  rw [lt_div_iff₀ hl]
  have h1 : 1e52 * lp SI < 1e52 * 1e-34 := by linarith
  have h2 : 4 * 3 * 8.98e16 < 4 * π * SI.c ^ 2 := by nlinarith
  norm_num at h1 h2 ⊢
  linarith

end QTS

/-
  QTS · Stationary histories win
  Averages over histories settle on the one whose action is stationary.
  Section §108 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.HeavyPairs

open Real

namespace QTS

/-! ## §108 Stationary histories win

`others_cancel` (§102) says: with no stationary action, the sum over histories is at most of order ħ. Here is the other half:
a stationary history makes the sum of order √ħ for each direction. So for small ħ it wins, and averages settle on it.

* One strut: `stationary_counts`, `average_settles`, `stationary_phase`, `general_average_law`, `others_fade`.
* Many struts, any smooth action: `many_phase`, `many_size`, `many_average_settles`, `many_average_law`, `many_others_fade`.

What is assumed. Nature adds up histories. There is one stationary history where the weight is not zero, and no direction is
flat there. That leaves out moving nodes of a flat truss (§106), which cost nothing. So this is not yet applied to Regge's action. -/

namespace Histories.StationaryCounts
open Filter Topology MeasureTheory

/-! New from here on. -/

theorem arrow_add (ħ a b : ℝ) : arrow ħ (a + b) = arrow ħ a * arrow ħ b := by
  unfold arrow; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem arrow_ne (ħ s : ℝ) : arrow ħ s ≠ 0 := Complex.exp_ne_zero _

theorem arrow_cont (ħ : ℝ) : Continuous (arrow ħ) := by unfold arrow; fun_prop

/-- What the weight φ becomes after one integration by parts: small where the slope L is large. -/
noncomputable def tamed (ħ p p' l k : ℝ) : ℂ :=
  ((ħ * p / (ħ + l ^ 2) : ℝ) : ℂ)
    + Complex.I * ((ħ * (p' * l / (ħ + l ^ 2) + p * k * (ħ - l ^ 2) / (ħ + l ^ 2) ^ 2) : ℝ) : ℂ)

theorem tamed_le {ħ p p' l k C : ℝ} (hħ : 0 < ħ) (b1 : |p| ≤ C) (b2 : |p' * l| ≤ C) (b3 : |p * k| ≤ C) :
    ‖tamed ħ p p' l k‖ ≤ 3 * C * (ħ / (ħ + l ^ 2)) := by
  have hp : 0 < ħ + l ^ 2 := by positivity
  have hq : 0 ≤ ħ / (ħ + l ^ 2) := by positivity
  have e1 : ħ * p / (ħ + l ^ 2) = p * (ħ / (ħ + l ^ 2)) := by ring
  have e2 : ħ * (p' * l / (ħ + l ^ 2) + p * k * (ħ - l ^ 2) / (ħ + l ^ 2) ^ 2)
      = (p' * l) * (ħ / (ħ + l ^ 2)) + (p * k) * ((ħ - l ^ 2) / (ħ + l ^ 2)) * (ħ / (ħ + l ^ 2)) := by
    field_simp
  have r : |(ħ - l ^ 2) / (ħ + l ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp, abs_le]; constructor <;> nlinarith [sq_nonneg l]
  unfold tamed
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    e1, e2]
  refine (add_le_add le_rfl (abs_add_le _ _)).trans ?_
  rw [abs_mul, abs_mul (p' * l), abs_mul (p * k * _), abs_mul (p * k), abs_of_nonneg hq]
  have h3 : |p * k| * |(ħ - l ^ 2) / (ħ + l ^ 2)| ≤ C := by
    calc _ ≤ |p * k| * 1 := by gcongr
      _ ≤ C := by linarith
  nlinarith [mul_le_mul_of_nonneg_right b1 hq, mul_le_mul_of_nonneg_right b2 hq, mul_le_mul_of_nonneg_right h3 hq]

/-- A product with φ is continuous as soon as the other factor is, where φ lives. -/
theorem cont_of {E : Type*} [TopologicalSpace E] [Zero E] {φ : ℝ → ℝ} {F : ℝ → E} (h1 : ∀ t ∈ tsupport φ, ContinuousAt F t)
    (h2 : ∀ t ∉ tsupport φ, F =ᶠ[𝓝 t] 0) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases s : t ∈ tsupport φ
  · exact h1 t s
  · exact (continuousAt_const (y := (0 : E))).congr (h2 t s).symm

section core
variable {A L K φ φ' : ℝ → ℝ} {U : Set ℝ} {t₀ c C : ℝ}

theorem weight_off (hφ : ∀ t, HasDerivAt φ (φ' t) t) (t : ℝ) (s : t ∉ tsupport φ) :
    ∀ᶠ r in 𝓝 t, φ r = 0 ∧ φ' r = 0 := by
  have z : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp s
  filter_upwards [z.eventually_nhds] with r hr
  exact ⟨hr.self_of_nhds, (hφ r).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hr)⟩

theorem tamed_cont (ħ : ℝ) (hħ : 0 < ħ) (hU : IsOpen U) (hs : tsupport φ ⊆ U) (hA : ∀ t ∈ U, HasDerivAt A (L t) t)
    (hL : ∀ t ∈ U, HasDerivAt L (K t) t) (hK : ContinuousOn K U) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : Continuous φ') :
    Continuous fun t => tamed ħ (φ t) (φ' t) (L t) (K t) * arrow ħ (A t) := by
  refine cont_of (φ := φ) (fun t s => ?_) fun t s => ?_
  · have c1 := (hA t (hs s)).continuousAt
    have c2 := (hL t (hs s)).continuousAt
    have c3 := hK.continuousAt (hU.mem_nhds (hs s))
    have c4 := (hφ t).continuousAt
    have c5 := hφ'.continuousAt (x := t)
    have n1 : ħ + L t ^ 2 ≠ 0 := by positivity
    have n2 : (ħ + L t ^ 2) ^ 2 ≠ 0 := by positivity
    have c6 : ContinuousAt (fun t => arrow ħ (A t)) t := (arrow_cont ħ).continuousAt.comp c1
    unfold tamed
    fun_prop (disch := assumption)
  · filter_upwards [weight_off hφ t s] with r hr
    simp [tamed, hr.1, hr.2]

/-- **One integration by parts, kept exact.** Nothing is lost: the sum with weight φ equals the sum with the
    tamed weight. -/
theorem sum_tamed (ħ : ℝ) (hħ : 0 < ħ) (hs : tsupport φ ⊆ U) (hA : ∀ t ∈ U, HasDerivAt A (L t) t)
    (hL : ∀ t ∈ U, HasDerivAt L (K t) t) (hφ : ∀ t, HasDerivAt φ (φ' t) t) (i0 : Integrable φ) (i1 : Integrable fun t => tamed ħ (φ t) (φ' t) (L t) (K t) * arrow ħ (A t)) :
    Integrable (fun t => (φ t : ℂ) * arrow ħ (A t)) ∧
    ∫ t, (φ t : ℂ) * arrow ħ (A t) = ∫ t, tamed ħ (φ t) (φ' t) (L t) (K t) * arrow ħ (A t) := by
  have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have q : Continuous fun t => (φ t : ℂ) * arrow ħ (A t) := by
    refine cont_of (φ := φ) (fun t s => ?_) fun t s => ?_
    · have c6 : ContinuousAt (fun t => arrow ħ (A t)) t := (arrow_cont ħ).continuousAt.comp (hA t (hs s)).continuousAt
      have c4 := (hφ t).continuousAt
      fun_prop
    · filter_upwards [weight_off hφ t s] with r hr
      simp [hr.1]
  have j0 : Integrable fun t => (φ t : ℂ) * arrow ħ (A t) :=
    i0.norm.mono' q.aestronglyMeasurable (.of_forall fun t => by rw [norm_mul, arrow_norm, mul_one, Complex.norm_real])
  refine ⟨j0, ?_⟩
  have d : ∀ t, HasDerivAt (fun t => ((φ t * L t / (ħ + L t ^ 2) : ℝ) : ℂ) * arrow ħ (A t))
      ((Complex.I / ħ) * ((φ t : ℂ) * arrow ħ (A t) - tamed ħ (φ t) (φ' t) (L t) (K t) * arrow ħ (A t))) t := by
    intro t
    by_cases s : t ∈ tsupport φ
    · have n1 : ħ + L t ^ 2 ≠ 0 := by positivity
      have n1' : (ħ : ℂ) + (L t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast n1
      have h1 := (((hφ t).mul (hL t (hs s))).div (((hL t (hs s)).pow 2).const_add ħ) n1).ofReal_comp.mul
        (arrow_moves ħ A _ t (hA t (hs s)))
      refine h1.congr_deriv ?_
      unfold tamed
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply]
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    · have w := weight_off hφ t s
      have f0 : (fun t => ((φ t * L t / (ħ + L t ^ 2) : ℝ) : ℂ) * arrow ħ (A t)) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [w] with r hr
        simp [hr.1]
      have w0 := w.self_of_nhds
      simpa [tamed, w0.1, w0.2] using (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq f0
  have jb : Integrable fun t => ((φ t * L t / (ħ + L t ^ 2) : ℝ) : ℂ) * arrow ħ (A t) := by
    refine (i0.norm.mul_const ((1 + ħ) / ħ)).mono'
      (continuous_iff_continuousAt.mpr fun t => (d t).continuousAt).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [norm_mul, arrow_norm, mul_one, Complex.norm_real, mul_div_assoc, norm_mul]
    gcongr
    have hp : 0 < ħ + L t ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_div_iff₀ hp hħ]
    nlinarith [abs_nonneg (L t), sq_abs (L t), sq_nonneg (|L t| - 1), mul_nonneg hħ.le (sq_nonneg (|L t| - 1)),
      mul_nonneg hħ.le (sq_nonneg (L t)), sq_nonneg (L t), mul_pos hħ hħ]
  have k := integral_eq_zero_of_hasDerivAt_of_integrable d ((j0.sub i1).const_mul _) jb
  rw [integral_const_mul, integral_sub j0 i1] at k
  exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (div_ne_zero Complex.I_ne_zero hc))

/-- The sum left over when ħ → 0: the same for every action with second slope k. -/
noncomputable def model (k : ℝ) : ℂ :=
  ∫ u : ℝ, tamed 1 1 0 (k * u) k * arrow 1 (k * u ^ 2 / 2)

/-- Near a stationary point an action looks like a parabola. -/
theorem parabola (hU : IsOpen U) (h0 : t₀ ∈ U) (hA : ∀ t ∈ U, HasDerivAt A (L t) t) {k : ℝ}
    (hL : HasDerivAt L k t₀) (z : L t₀ = 0) (u : ℝ) :
    Tendsto (fun ε : ℝ => (A (t₀ + ε * u) - A t₀) / ε ^ 2) (𝓝[>] 0) (𝓝 (k * u ^ 2 / 2)) := by
  have hU' : U ∈ 𝓝 t₀ := hU.mem_nhds h0
  rw [Metric.tendsto_nhds]
  intro e he
  have o := (hasDerivAt_iff_isLittleO.mp hL).def (show (0 : ℝ) < e / (2 * (u ^ 2 + 1)) by positivity)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp (o.and hU')
  have sm : Tendsto (fun ε : ℝ => |ε * u|) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => |ε * u|) (𝓝 0) (𝓝 |0 * u|) :=
      (by fun_prop : Continuous fun ε : ℝ => |ε * u|).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  filter_upwards [sm.eventually_lt_const r0, self_mem_nhdsWithin] with ε h1 h2
  have h2 : 0 < ε := h2
  have sub : Metric.closedBall t₀ |ε * u| ⊆ Metric.ball t₀ r := Metric.closedBall_subset_ball h1
  have mv := (convex_closedBall t₀ |ε * u|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => A t - k * (t - t₀) ^ 2 / 2) (f' := fun t => L t - k * (t - t₀))
    (C := e / (2 * (u ^ 2 + 1)) * |ε * u|) (fun t ht => by
      have := ((hA t (hr t (sub ht)).2).sub
        (((((hasDerivAt_id t).sub_const t₀).pow 2).const_mul k).div_const 2)).hasDerivWithinAt
        (s := Metric.closedBall t₀ |ε * u|)
      refine this.congr_deriv ?_
      simp; ring) (fun t ht => by
      have h3 := (hr t (sub ht)).1
      rw [z] at h3
      have h4 : ‖t - t₀‖ ≤ |ε * u| := by simpa [dist_eq_norm] using ht
      have h5 : L t - k * (t - t₀) = L t - 0 - (t - t₀) • k := by simp; ring
      rw [h5]; exact h3.trans (by gcongr))
    (Metric.mem_closedBall_self (abs_nonneg _)) (y := t₀ + ε * u) (by simp [dist_eq_norm])
  rw [dist_eq_norm]
  have e1 : (A (t₀ + ε * u) - A t₀) / ε ^ 2 - k * u ^ 2 / 2
      = (A (t₀ + ε * u) - k * (t₀ + ε * u - t₀) ^ 2 / 2 - (A t₀ - k * (t₀ - t₀) ^ 2 / 2)) / ε ^ 2 := by
    field_simp; ring
  rw [e1, norm_div, norm_pow, Real.norm_of_nonneg h2.le, div_lt_iff₀ (by positivity)]
  refine mv.trans_lt ?_
  rw [add_sub_cancel_left, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  have : 0 < e * ε ^ 2 := by positivity
  nlinarith [sq_nonneg u, mul_nonneg this.le (sq_nonneg u)]

/-- **Stationary phase, the working form.** -/
theorem phase_core (hU : IsOpen U) (h0 : t₀ ∈ U) (hs : tsupport φ ⊆ U) (hA : ∀ t ∈ U, HasDerivAt A (L t) t)
    (hL : ∀ t ∈ U, HasDerivAt L (K t) t) (hK : ContinuousOn K U) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : Continuous φ') (z : L t₀ = 0) (hc : 0 < c)
    (far : ∀ t ∈ tsupport φ, c * |t - t₀| ≤ |L t|) (b1 : ∀ t, |φ t| ≤ C) (b2 : ∀ t, |φ' t * L t| ≤ C)
    (b3 : ∀ t, |φ t * K t| ≤ C) (i0 : Integrable φ) :
    Tendsto (fun ħ => (∫ t, (φ t : ℂ) * arrow ħ (A t)) / (√ħ * arrow ħ (A t₀))) (𝓝[>] 0)
      (𝓝 (φ t₀ * model (K t₀))) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (b1 t₀)
  have shape : ∀ ħ > 0, ∀ t, ‖tamed ħ (φ t) (φ' t) (L t) (K t)‖ ≤ 3 * C * (ħ / (ħ + (c * (t - t₀)) ^ 2)) := by
    intro ħ hħ t
    by_cases s : t ∈ tsupport φ
    · refine (tamed_le hħ (b1 t) (b2 t) (b3 t)).trans ?_
      have : (c * (t - t₀)) ^ 2 ≤ L t ^ 2 := by
        rw [sq_le_sq, abs_mul, abs_of_pos hc]; exact far t s
      gcongr
    · have w := (weight_off hφ t s).self_of_nhds
      simp only [tamed, w.1, w.2]
      simp
      positivity
  have bell : Integrable fun u : ℝ => 3 * C * (1 + (c * u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' hc.ne').const_mul _
  have i1 : ∀ ħ > 0, Integrable fun t => tamed ħ (φ t) (φ' t) (L t) (K t) * arrow ħ (A t) := by
    intro ħ hħ
    have e := ((integrable_inv_one_add_sq.comp_mul_left' (div_pos hc (sqrt_pos.mpr hħ)).ne').comp_sub_right
      t₀).const_mul (3 * C)
    refine e.mono' (tamed_cont ħ hħ hU hs hA hL hK hφ hφ').aestronglyMeasurable (.of_forall fun t => ?_)
    rw [norm_mul, arrow_norm, mul_one]
    refine (shape ħ hħ t).trans_eq ?_
    have := (sqrt_pos.mpr hħ).ne'
    have h2 : √ħ ^ 2 = ħ := sq_sqrt hħ.le
    have h3 : (c / √ħ * (t - t₀)) ^ 2 = (c * (t - t₀)) ^ 2 / ħ := by
      rw [mul_pow, div_pow, h2, mul_pow]; ring
    rw [h3]; congr 1; field_simp
  -- zoom in by √ħ
  have zoom : ∀ ħ > 0, (∫ t, (φ t : ℂ) * arrow ħ (A t)) / (√ħ * arrow ħ (A t₀))
      = ∫ u : ℝ, tamed ħ (φ (t₀ + √ħ * u)) (φ' (t₀ + √ħ * u)) (L (t₀ + √ħ * u)) (K (t₀ + √ħ * u))
          * arrow ħ (A (t₀ + √ħ * u) - A t₀) := by
    intro ħ hħ
    have hr := sqrt_pos.mpr hħ
    have hrc : ((√ħ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [(sum_tamed ħ hħ hs hA hL hφ i0 (i1 ħ hħ)).2]
    have sh := (integral_add_left_eq_self (μ := volume)
      (fun t => tamed ħ (φ t) (φ' t) (L t) (K t) * arrow ħ (A t - A t₀)) t₀)
    have sc := Measure.integral_comp_mul_left
      (fun t => tamed ħ (φ (t₀ + t)) (φ' (t₀ + t)) (L (t₀ + t)) (K (t₀ + t)) * arrow ħ (A (t₀ + t) - A t₀)) √ħ
    rw [sc, sh]
    have sp : ∀ t, tamed ħ (φ t) (φ' t) (L t) (K t) * arrow ħ (A t)
        = (tamed ħ (φ t) (φ' t) (L t) (K t) * arrow ħ (A t - A t₀)) * arrow ħ (A t₀) := by
      intro t; rw [mul_assoc, ← arrow_add, sub_add_cancel]
    simp_rw [sp]
    rw [integral_mul_const, mul_div_mul_right _ _ (arrow_ne _ _), abs_of_pos (inv_pos.mpr hr), Complex.real_smul]
    push_cast; field_simp
  refine Tendsto.congr' (f₁ := fun ħ => ∫ u : ℝ, tamed ħ (φ (t₀ + √ħ * u)) (φ' (t₀ + √ħ * u)) (L (t₀ + √ħ * u))
    (K (t₀ + √ħ * u)) * arrow ħ (A (t₀ + √ħ * u) - A t₀)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ħ hħ using (zoom ħ hħ).symm
  have root : Tendsto (fun ħ : ℝ => √ħ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ħ hħ using sqrt_pos.mpr hħ
  rw [model, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => 3 * C * (1 + (c * u) ^ 2)⁻¹) ?_ ?_ bell ?_
  · filter_upwards [self_mem_nhdsWithin] with ħ hħ
    have h := (tamed_cont (A := fun t => A t - A t₀) ħ hħ hU hs (fun t ht => (hA t ht).sub_const _) hL hK hφ hφ')
    exact (h.comp (by fun_prop : Continuous fun u : ℝ => t₀ + √ħ * u)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ħ hħ
    have hħ : 0 < ħ := hħ
    refine .of_forall fun u => ?_
    rw [norm_mul, arrow_norm, mul_one]
    refine (shape ħ hħ _).trans_eq ?_
    have h2 : √ħ ^ 2 = ħ := sq_sqrt hħ.le
    have h3 : (c * (t₀ + √ħ * u - t₀)) ^ 2 = ħ * (c * u) ^ 2 := by
      rw [add_sub_cancel_left, mul_pow, mul_pow, h2]; ring
    rw [h3]; congr 1; field_simp
  · refine .of_forall fun u => ?_
    have key : Tendsto (fun ε : ℝ => tamed (ε ^ 2) (φ (t₀ + ε * u)) (φ' (t₀ + ε * u)) (L (t₀ + ε * u)) (K (t₀ + ε * u))
        * arrow (ε ^ 2) (A (t₀ + ε * u) - A t₀)) (𝓝[>] 0)
        (𝓝 (φ t₀ * (tamed 1 1 0 (K t₀ * u) (K t₀) * arrow 1 (K t₀ * u ^ 2 / 2)))) := by
      have line : Tendsto (fun ε : ℝ => t₀ + ε * u) (𝓝[>] 0) (𝓝 t₀) := by
        have : Tendsto (fun ε : ℝ => t₀ + ε * u) (𝓝 0) (𝓝 (t₀ + 0 * u)) :=
          (by fun_prop : Continuous fun ε : ℝ => t₀ + ε * u).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      have p1 := ((hφ t₀).continuousAt.tendsto).comp line
      have p2 := ((hφ'.continuousAt (x := t₀)).tendsto).comp line
      have p3 := ((hL t₀ h0).continuousAt.tendsto).comp line
      have p4 := ((hK.continuousAt (hU.mem_nhds h0)).tendsto).comp line
      have p5 : Tendsto (fun ε : ℝ => L (t₀ + ε * u) / ε) (𝓝[>] 0) (𝓝 (K t₀ * u)) := by
        have h : HasDerivAt (fun ε : ℝ => L (t₀ + ε * u)) (K t₀ * u) 0 := by
          have a : HasDerivAt (fun ε : ℝ => t₀ + ε * u) u 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add t₀
          exact HasDerivAt.comp (h₂ := L) 0 (by simpa using hL t₀ h0) a
        have := h.tendsto_slope_zero_right
        simp only [zero_add, zero_mul, add_zero, z, sub_zero, smul_eq_mul] at this
        exact this.congr fun ε => by ring
      have p6 := parabola hU h0 hA (hL t₀ h0) z u
      have p7 := ((arrow_cont 1).tendsto _).comp p6
      simp only [Function.comp_def] at p1 p2 p3 p4 p7
      rw [z] at p3
      have n1 : (1 + (K t₀ * u) ^ 2) ≠ 0 := by positivity
      have n2 : (1 + (K t₀ * u) ^ 2) ^ 2 ≠ 0 := by positivity
      have d1 := (p5.pow 2).const_add 1
      have t1 := (p1.div d1 n1).ofReal
      have t2 := (((p2.mul p3).div d1 n1).add
        (((p1.mul p4).mul ((p5.pow 2).const_sub 1)).div (d1.pow 2) n2)).ofReal
      have t3 := (t1.add (t2.const_mul Complex.I)).mul p7
      refine (t3.congr' ?_).trans_eq ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε : 0 < ε := hε
        have n3 : ε ^ 2 + L (t₀ + ε * u) ^ 2 ≠ 0 := by positivity
        have a1 : arrow 1 ((A (t₀ + ε * u) - A t₀) / ε ^ 2) = arrow (ε ^ 2) (A (t₀ + ε * u) - A t₀) := by
          unfold arrow; simp
        rw [a1]; unfold tamed
        congr 1; congr 1
        · congr 1; simp only [Pi.div_apply]; field_simp
        · congr 2; simp only [Pi.div_apply]; field_simp
      · congr 1
        unfold tamed; push_cast; ring
    refine (key.comp root).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    simp only [Function.comp, sq_sqrt (show (0 : ℝ) ≤ ħ from le_of_lt hħ)]
end core

/-! ### The Gaussian weight, summed exactly -/

/-- A bell curve of width σ around t₁. -/
noncomputable def bell (σ t₁ t : ℝ) : ℝ := rexp (-(t - t₁) ^ 2 / (2 * σ ^ 2))

theorem bell_pos (σ t₁ t : ℝ) : 0 < bell σ t₁ t := Real.exp_pos _

theorem square_done (a m x y : ℂ) (n : a - m ≠ 0) :
    m * x ^ 2 - a * y ^ 2 - (2 * (a * y - m * x)) ^ 2 / (4 * (m - a)) = a * m / (a - m) * (x - y) ^ 2 := by
  rw [show m - a = -(a - m) by ring]
  field_simp
  ring

/-- **The sum, exactly.** A parabola of an action, weighted by a bell curve: the whole sum in closed form. -/
theorem bell_sum_exact (ħ σ k A₀ t₀ t₁ : ℝ) (hσ : σ ≠ 0) :
    ∫ t : ℝ, (bell σ t₁ t : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2)
      = arrow ħ A₀ * (π / (1 / (2 * σ ^ 2) - k / (2 * ħ) * Complex.I)) ^ (1 / 2 : ℂ)
        * Complex.exp ((1 / (2 * σ ^ 2)) * (k / (2 * ħ) * Complex.I) / (1 / (2 * σ ^ 2) - k / (2 * ħ) * Complex.I)
          * (t₀ - t₁) ^ 2) := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = 1 / (2 * σ ^ 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℂ, m = k / (2 * ħ) * Complex.I := ⟨_, rfl⟩
  have ar : a = ((1 / (2 * σ ^ 2) : ℝ) : ℂ) := by rw [ha]; push_cast; ring
  have mr : m = ((k / (2 * ħ) : ℝ) : ℂ) * Complex.I := by rw [hm]; push_cast; ring
  have re : (m - a).re < 0 := by
    have : 0 < 1 / (2 * σ ^ 2) := by positivity
    rw [ar, mr, Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re]; linarith
  have n : m - a ≠ 0 := by contrapose! re; rw [re]; simp
  have n' : a - m ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr n
  have e : ∀ t : ℝ, (bell σ t₁ t : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2)
      = arrow ħ A₀ * Complex.exp ((m - a) * t ^ 2 + (2 * (a * t₁ - m * t₀)) * t + (m * t₀ ^ 2 - a * t₁ ^ 2)) := by
    intro t
    rw [arrow_add, mul_left_comm]
    congr 1
    rw [arrow, bell, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; rw [ha, hm]; push_cast; ring
  simp_rw [e]
  rw [← ha, ← hm, integral_const_mul, integral_cexp_quadratic re, neg_sub, ← mul_assoc]
  have q : m * t₀ ^ 2 - a * t₁ ^ 2 - (2 * (a * t₁ - m * t₀)) ^ 2 / (4 * (m - a)) = a * m / (a - m) * (t₀ - t₁) ^ 2 :=
    square_done a m t₀ t₁ n'
  rw [q]

/-- A bell curve beats every power. -/
theorem bell_beats (n : ℕ) (σ t₁ : ℝ) (hσ : σ ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, (1 + |t|) ^ n * bell σ t₁ t ≤ C := by
  refine ⟨n.factorial * rexp (1 + |t₁| + σ ^ 2 / 2), by positivity, fun t => ?_⟩
  have p := pow_div_factorial_le_exp (1 + |t|) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at p
  unfold bell
  calc _ ≤ (rexp (1 + |t|) * n.factorial) * rexp (-(t - t₁) ^ 2 / (2 * σ ^ 2)) := by gcongr
    _ = n.factorial * rexp (1 + |t| + -(t - t₁) ^ 2 / (2 * σ ^ 2)) := by rw [Real.exp_add (1 + |t|)]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h1 : |t| ≤ |t - t₁| + |t₁| := by simpa using abs_add_le (t - t₁) t₁
      have h2 : |t - t₁| ≤ (t - t₁) ^ 2 / (2 * σ ^ 2) + σ ^ 2 / 2 := by
        have h4 : 0 < σ ^ 2 := by positivity
        rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|t - t₁| - σ ^ 2), sq_abs (t - t₁)]
      have h3 : -(t - t₁) ^ 2 / (2 * σ ^ 2) = -((t - t₁) ^ 2 / (2 * σ ^ 2)) := neg_div _ _
      rw [h3]; linarith

theorem bell_slope (σ t₁ t : ℝ) : HasDerivAt (bell σ t₁) (-((t - t₁) / σ ^ 2) * bell σ t₁ t) t := by
  have h := ((((hasDerivAt_id t).sub_const t₁).pow 2).neg.div_const (2 * σ ^ 2)).exp
  refine h.congr_deriv ?_
  rw [bell]
  simp only [id, Pi.pow_apply, Pi.neg_apply]
  rw [mul_comm]; congr 1
  by_cases hσ : σ = 0
  · simp [hσ]
  · field_simp; norm_num; ring

/-- A bell-curve sum with an extra factor g, for small ħ. g may grow like any power. -/
theorem bell_phase (σ k A₀ t₀ t₁ : ℝ) (hσ : σ ≠ 0) (hk : k ≠ 0) (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (n : ℕ) (B : ℝ) (b0 : ∀ t, |g t| ≤ B * (1 + |t|) ^ n) (b1 : ∀ t, |g' t| ≤ B * (1 + |t|) ^ n) :
    Tendsto (fun ħ => (∫ t, ((g t * bell σ t₁ t : ℝ) : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2))
      / (√ħ * arrow ħ A₀)) (𝓝[>] 0) (𝓝 ((g t₀ * bell σ t₁ t₀ : ℝ) * model k)) := by
  obtain ⟨C, C0, hC⟩ := bell_beats (n + 2) σ t₁ hσ
  obtain ⟨G, hG⟩ : ∃ G, G = bell σ t₁ := ⟨_, rfl⟩
  have Gs : ∀ t, HasDerivAt G (-((t - t₁) / σ ^ 2) * G t) t := by rw [hG]; exact bell_slope σ t₁
  have Gp : ∀ t, 0 < G t := by rw [hG]; exact bell_pos σ t₁
  rw [← hG] at hC ⊢
  clear hG
  have B0 : 0 ≤ B := by
    have := (abs_nonneg _).trans (b0 0); simpa using this
  have one : ∀ t : ℝ, (1 : ℝ) ≤ 1 + |t| := fun t => by linarith [abs_nonneg t]
  have gr : ∀ s t : ℝ, |t - s| ≤ (1 + |s|) * (1 + |t|) := fun s t => by
    nlinarith [abs_sub t s, abs_nonneg s, abs_nonneg t, mul_nonneg (abs_nonneg s) (abs_nonneg t)]
  have up : ∀ t, (1 + |t|) ^ n * G t ≤ C := fun t =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one t) (by lia)) (Gp t).le).trans (hC t)
  have up1 : ∀ t, (1 + |t|) ^ n * (1 + |t|) * G t ≤ C := fun t => by
    rw [← pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one t) (by lia)) (Gp t).le).trans (hC t)
  have up2 : ∀ t, (1 + |t|) ^ n * (1 + |t|) ^ 2 * G t ≤ C := fun t => by rw [← pow_add]; exact hC t
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun t => (Gs t).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have i0 : Integrable fun t => g t * G t := by
    refine (integrable_inv_one_add_sq.const_mul (B * C)).mono' (by fun_prop) (.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Gp t), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have q : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    calc |g t| * G t * (1 + t ^ 2) ≤ (B * (1 + |t|) ^ n) * G t * (1 + |t|) ^ 2 := by
          have := b0 t; have := (Gp t).le; gcongr
      _ = B * ((1 + |t|) ^ n * (1 + |t|) ^ 2 * G t) := by ring
      _ ≤ B * C := by gcongr; exact up2 t
  have m1 : ∀ t, |g t * G t| ≤ B * C := fun t => by
    rw [abs_mul, abs_of_pos (Gp t)]
    calc _ ≤ (B * (1 + |t|) ^ n) * G t := mul_le_mul_of_nonneg_right (b0 t) (Gp t).le
      _ = B * ((1 + |t|) ^ n * G t) := by ring
      _ ≤ _ := by gcongr; exact up t
  have m2 : ∀ t, |(g' t * G t + g t * (-((t - t₁) / σ ^ 2) * G t)) * (k * (t - t₀))|
      ≤ (B * C + B * C * (1 + |t₁|) / σ ^ 2) * (|k| * (1 + |t₀|)) := fun t => by
    have s0 : 0 < σ ^ 2 := by positivity
    have e : (g' t * G t + g t * (-((t - t₁) / σ ^ 2) * G t)) * (k * (t - t₀))
        = (g' t - g t * (t - t₁) / σ ^ 2) * G t * (k * (t - t₀)) := by ring
    have f1 : |g' t - g t * (t - t₁) / σ ^ 2|
        ≤ B * (1 + |t|) ^ n * (1 + |t|) * (1 + (1 + |t₁|) / σ ^ 2) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_mul, abs_of_pos s0]
      have x1 : |g' t| ≤ B * (1 + |t|) ^ n * (1 + |t|) :=
        (b1 t).trans (le_mul_of_one_le_right (by positivity) (one t))
      have x2 : |g t| * |t - t₁| / σ ^ 2 ≤ (B * (1 + |t|) ^ n) * ((1 + |t₁|) * (1 + |t|)) / σ ^ 2 := by
        have := b0 t; have := gr t₁ t; gcongr
      refine (add_le_add x1 x2).trans_eq (by ring)
    rw [e, abs_mul, abs_mul, abs_mul k, abs_of_pos (Gp t)]
    calc _ ≤ (B * (1 + |t|) ^ n * (1 + |t|) * (1 + (1 + |t₁|) / σ ^ 2)) * G t * (|k| * ((1 + |t₀|) * (1 + |t|))) := by
          have := gr t₀ t; have := (Gp t).le; gcongr
      _ = ((1 + |t|) ^ n * (1 + |t|) ^ 2 * G t) * (B * (1 + (1 + |t₁|) / σ ^ 2) * (|k| * (1 + |t₀|))) := by ring
      _ ≤ C * (B * (1 + (1 + |t₁|) / σ ^ 2) * (|k| * (1 + |t₀|))) := by gcongr; exact up2 t
      _ = _ := by ring
  have m3 : ∀ t, |g t * G t * k| ≤ B * C * |k| := fun t => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (m1 t) (abs_nonneg _)
  have r := phase_core (A := fun t => A₀ + k * (t - t₀) ^ 2 / 2) (L := fun t => k * (t - t₀)) (K := fun _ => k)
    (φ := fun t => g t * G t) (φ' := fun t => g' t * G t + g t * (-((t - t₁) / σ ^ 2) * G t)) (U := Set.univ)
    (t₀ := t₀) (c := |k|)
    (C := max (B * C) (max ((B * C + B * C * (1 + |t₁|) / σ ^ 2) * (|k| * (1 + |t₀|))) (B * C * |k|)))
    isOpen_univ trivial (Set.subset_univ _)
    (fun t _ => by
      refine ((((((hasDerivAt_id t).sub_const t₀).pow 2).const_mul k).div_const 2).const_add A₀).congr_deriv ?_
      simp; ring)
    (fun t _ => by simpa using ((hasDerivAt_id t).sub_const t₀).const_mul k) continuousOn_const
    (fun t => (hg t).mul (Gs t)) (by fun_prop) (by simp) (abs_pos.mpr hk)
    (fun t _ => (abs_mul _ _).ge) (fun t => (m1 t).trans (le_max_left _ _))
    (fun t => (m2 t).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun t => (m3 t).trans ((le_max_right _ _).trans (le_max_right _ _))) i0
  simpa using r

/-- The left-over sum is Fresnel's number. -/
theorem model_eq (k : ℝ) (hk : k ≠ 0) : model k = (2 * π * Complex.I / k) ^ (1 / 2 : ℂ) := by
  have h := bell_phase 1 k 0 0 0 one_ne_zero hk (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)
    continuous_const 0 1 (by simp) (by simp)
  have kc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have lim : Tendsto (fun ħ : ℝ => (2 * π / (ħ - k * Complex.I) : ℂ) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 ((2 * π * Complex.I / k) ^ (1 / 2 : ℂ))) := by
    have e : (2 * π * Complex.I / k : ℂ) = 2 * π / ((0 : ℝ) - k * Complex.I) := by
      have : (0 : ℂ) - k * Complex.I ≠ 0 := by simp [hk]
      rw [Complex.ofReal_zero]; field_simp; ring_nf; simp
    rw [e]
    have ne : ((0 : ℝ) : ℂ) - k * Complex.I ≠ 0 := by simp [hk]
    have sl : (2 * π / ((0 : ℝ) - k * Complex.I) : ℂ) ∈ Complex.slitPlane := by
      rw [← e]
      right
      have : (2 * π * Complex.I / k : ℂ) = ((2 * π / k : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have := pi_ne_zero
      positivity
    have ct : ContinuousAt (fun ħ : ℝ => (2 * π / (ħ - k * Complex.I) : ℂ) ^ (1 / 2 : ℂ)) 0 := by
      refine (continuousAt_cpow_const sl).comp (f := fun ħ : ℝ => (2 * π / (ħ - k * Complex.I) : ℂ)) ?_
      fun_prop (disch := assumption)
    exact ct.tendsto.mono_left nhdsWithin_le_nhds
  have j := tendsto_nhds_unique (h.congr' ?_) lim
  · simpa [bell] using j
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  have hħ : 0 < ħ := hħ
  have hr := sqrt_pos.mpr hħ
  have hrc : ((√ħ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have n0 : (ħ : ℂ) - k * Complex.I ≠ 0 := fun w => hk (by simpa using congrArg Complex.im w)
  have x := bell_sum_exact ħ 1 k 0 0 0 one_ne_zero
  have e1 : (π / (1 / (2 * (1 : ℝ) ^ 2) - k / (2 * ħ) * Complex.I) : ℂ) = (ħ : ℝ) * (2 * π / (ħ - k * Complex.I)) := by
    have : (1 / (2 * (1 : ℝ) ^ 2) - k / (2 * ħ) * Complex.I : ℂ) = (ħ - k * Complex.I) / (2 * ħ) := by
      push_cast; field_simp
    rw [this]; field_simp
  have e2 : ((ħ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (√ħ : ℝ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow hħ.le]; push_cast; rfl
  simp only [one_mul]
  rw [x, e1, Complex.ofReal_mul_cpow hħ.le, e2, arrow]
  simp
  field_simp

theorem model_norm (k : ℝ) (hk : k ≠ 0) : ‖model k‖ = √(2 * π / |k|) := by
  have e : (2 * π * Complex.I / k : ℂ) = ((2 * π / k : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [model_eq k hk, h, Complex.norm_cpow_real, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_div,
    Real.norm_of_nonneg (by positivity), sqrt_eq_rpow, Real.norm_eq_abs]

theorem model_ne (k : ℝ) (hk : k ≠ 0) : model k ≠ 0 := by
  rw [← norm_ne_zero_iff, model_norm k hk]
  have := pi_pos; positivity

theorem size_of {N a : ℝ → ℝ → ℂ} {x₀ : ℝ} {n : ℂ} (ha : ∀ ħ s, ‖a ħ s‖ = 1)
    (h : Tendsto (fun ħ => N ħ x₀ / (√ħ * a ħ x₀)) (𝓝[>] 0) (𝓝 n)) :
    Tendsto (fun ħ => ‖N ħ x₀‖ / √ħ) (𝓝[>] 0) (𝓝 ‖n‖) := by
  refine h.norm.congr fun ħ => ?_
  rw [norm_div, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]

/-- **Histories near a stationary action add up.** The action is a parabola around t₀ and the weight is a bell curve
    around t₁. For small ħ the sum has length √ħ times a fixed number that is not zero: the weight at t₀, times
    √(2π/|k|). Far histories only reach order ħ. -/
theorem stationary_counts (σ k A₀ t₀ t₁ : ℝ) (hσ : σ ≠ 0) (hk : k ≠ 0) :
    Tendsto (fun ħ => ‖∫ t, (bell σ t₁ t : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2)‖ / √ħ) (𝓝[>] 0)
      (𝓝 (bell σ t₁ t₀ * √(2 * π / |k|))) := by
  have h := bell_phase σ k A₀ t₀ t₁ hσ hk (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)
    continuous_const 0 1 (by simp) (by simp)
  have r := size_of (a := arrow) (x₀ := A₀)
    (N := fun ħ _ => ∫ t, ((1 * bell σ t₁ t : ℝ) : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2)) arrow_norm h
  simpa [model_norm k hk, abs_of_pos (bell_pos σ t₁ t₀)] using r

/-! ### Averages -/

theorem ratio_settles {N D s : ℝ → ℂ} {n d : ℂ} (hN : Tendsto (fun ħ => N ħ / s ħ) (𝓝[>] 0) (𝓝 n))
    (hD : Tendsto (fun ħ => D ħ / s ħ) (𝓝[>] 0) (𝓝 d)) (hd : d ≠ 0) :
    Tendsto (fun ħ => N ħ / D ħ) (𝓝[>] 0) (𝓝 (n / d)) := by
  refine (hN.div hD hd).congr' ?_
  filter_upwards [hD.eventually_ne hd] with ħ h
  have : s ħ ≠ 0 := by rintro e; simp [e] at h
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ this]

theorem total_ne {D s : ℝ → ℂ} {d : ℂ} (hD : Tendsto (fun ħ => D ħ / s ħ) (𝓝[>] 0) (𝓝 d)) (hd : d ≠ 0) :
    ∀ᶠ ħ in 𝓝[>] 0, D ħ ≠ 0 := by
  filter_upwards [hD.eventually_ne hd] with ħ h e
  simp [e] at h

/-- What is at most of order ħ fades against what is of order √ħ. -/
theorem fades {N D : ℝ → ℂ} {d : ℂ} {a C : ℝ} (hN : ∀ ħ > 0, ‖N ħ‖ ≤ ħ * C)
    (hD : Tendsto (fun ħ => D ħ / (√ħ * arrow ħ a)) (𝓝[>] 0) (𝓝 d)) (hd : d ≠ 0) :
    Tendsto (fun ħ => N ħ / D ħ) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ħ => N ħ / (√ħ * arrow ħ a)) (𝓝[>] 0) (𝓝 0) := by
    have b : Tendsto (fun ħ : ℝ => √ħ * C) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuous_sqrt.mul_const C).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    refine squeeze_zero_norm' ?_ b
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    have hħ : 0 < ħ := hħ
    have hr := sqrt_pos.mpr hħ
    rw [norm_div, norm_mul, arrow_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]
    refine (hN ħ hħ).trans_eq ?_
    rw [mul_right_comm, mul_self_sqrt hħ.le]
  simpa using ratio_settles h hD hd

/-- The total of the bell-curve sum is not zero once ħ is small, so averages make sense. -/
theorem bell_total_ne (σ k A₀ t₀ t₁ : ℝ) (hσ : σ ≠ 0) (hk : k ≠ 0) :
    ∀ᶠ ħ in 𝓝[>] 0, ∫ t, (bell σ t₁ t : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2) ≠ 0 := by
  have h := bell_phase σ k A₀ t₀ t₁ hσ hk (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)
    continuous_const 0 1 (by simp) (by simp)
  simpa using total_ne h (mul_ne_zero (by exact_mod_cast (mul_pos one_pos (bell_pos σ t₁ t₀)).ne') (model_ne k hk))

/-- **The average settles on the stationary history.** Divide by the total, and the average of any smooth quantity f
    tends to its value at t₀ as ħ → 0. f and its slope may grow like any power. -/
theorem average_settles (σ k A₀ t₀ t₁ : ℝ) (hσ : σ ≠ 0) (hk : k ≠ 0) (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') (n : ℕ) (B : ℝ) (b0 : ∀ t, |f t| ≤ B * (1 + |t|) ^ n) (b1 : ∀ t, |f' t| ≤ B * (1 + |t|) ^ n) :
    Tendsto (fun ħ => (∫ t, ((f t * bell σ t₁ t : ℝ) : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2))
      / ∫ t, (bell σ t₁ t : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2)) (𝓝[>] 0) (𝓝 (f t₀)) := by
  have h := bell_phase σ k A₀ t₀ t₁ hσ hk (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)
    continuous_const 0 1 (by simp) (by simp)
  have hb : ((bell σ t₁ t₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (bell_pos σ t₁ t₀).ne'
  have r := ratio_settles (bell_phase σ k A₀ t₀ t₁ hσ hk f f' hf hf' n B b0 b1) h
    (mul_ne_zero (by simpa using hb) (model_ne k hk))
  have := model_ne k hk
  have e : ((f t₀ * bell σ t₁ t₀ : ℝ) : ℂ) * model k / (((1 * bell σ t₁ t₀ : ℝ) : ℂ) * model k) = f t₀ := by
    push_cast; field_simp
  rw [e] at r
  simpa using r

/-- The average history is the stationary one. -/
theorem average_history (σ k A₀ t₀ t₁ : ℝ) (hσ : σ ≠ 0) (hk : k ≠ 0) :
    Tendsto (fun ħ => (∫ t, ((t * bell σ t₁ t : ℝ) : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2))
      / ∫ t, (bell σ t₁ t : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2)) (𝓝[>] 0) (𝓝 t₀) :=
  average_settles σ k A₀ t₀ t₁ hσ hk (fun t => t) (fun _ => 1) hasDerivAt_id continuous_const 1 1
    (fun t => by simp) (fun t => by simp)

/-- The spread around the stationary history goes to zero. -/
theorem average_spread (σ k A₀ t₀ t₁ : ℝ) (hσ : σ ≠ 0) (hk : k ≠ 0) :
    Tendsto (fun ħ => (∫ t, (((t - t₀) ^ 2 * bell σ t₁ t : ℝ) : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2))
      / ∫ t, (bell σ t₁ t : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
  have h := average_settles σ k A₀ t₀ t₁ hσ hk (fun t => (t - t₀) ^ 2) (fun t => 2 * (t - t₀))
    (fun t => (((hasDerivAt_id t).sub_const t₀).pow 2).congr_deriv (by simp)) (by fun_prop) 2 (2 * (1 + |t₀|) ^ 2)
    (fun t => by
      have g : |t - t₀| ≤ (1 + |t₀|) * (1 + |t|) := by
        nlinarith [abs_sub t t₀, abs_nonneg t, abs_nonneg t₀, mul_nonneg (abs_nonneg t) (abs_nonneg t₀)]
      rw [abs_pow]
      calc _ ≤ ((1 + |t₀|) * (1 + |t|)) ^ 2 := by gcongr
        _ ≤ _ := by rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg (1 + |t₀|)) (sq_nonneg (1 + |t|))])
    (fun t => by
      have g : |t - t₀| ≤ (1 + |t₀|) * (1 + |t|) := by
        nlinarith [abs_sub t t₀, abs_nonneg t, abs_nonneg t₀, mul_nonneg (abs_nonneg t) (abs_nonneg t₀)]
      have o : 1 ≤ (1 + |t₀|) * (1 + |t|) := by
        nlinarith [abs_nonneg t, abs_nonneg t₀, mul_nonneg (abs_nonneg t) (abs_nonneg t₀)]
      rw [abs_mul, abs_two, mul_assoc, ← mul_pow]
      nlinarith)
  simpa using h

/-- **The law holds on average.** The average slope of the action tends to zero: stationary action, from the sum. -/
theorem average_law (σ k A₀ t₀ t₁ : ℝ) (hσ : σ ≠ 0) (hk : k ≠ 0) :
    Tendsto (fun ħ => (∫ t, ((k * (t - t₀) * bell σ t₁ t : ℝ) : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2))
      / ∫ t, (bell σ t₁ t : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
  have h := average_settles σ k A₀ t₀ t₁ hσ hk (fun t => k * (t - t₀)) (fun _ => k)
    (fun t => by simpa using ((hasDerivAt_id t).sub_const t₀).const_mul k) continuous_const 1 (|k| * (1 + |t₀|))
    (fun t => by
      rw [abs_mul, mul_assoc, pow_one]
      have g : |t - t₀| ≤ (1 + |t₀|) * (1 + |t|) := by
        nlinarith [abs_sub t t₀, abs_nonneg t, abs_nonneg t₀, mul_nonneg (abs_nonneg t) (abs_nonneg t₀)]
      gcongr)
    (fun t => by
      rw [mul_assoc, pow_one]
      refine le_mul_of_one_le_right (abs_nonneg _) ?_
      nlinarith [abs_nonneg t, abs_nonneg t₀, mul_nonneg (abs_nonneg t) (abs_nonneg t₀)])
  simpa using h

/-! ### Any smooth action with one stationary point -/

section general
variable {A L K φ φ' f f' : ℝ → ℝ} {U : Set ℝ} {t₀ : ℝ}

/-- **Stationary phase.** Any action A with slope L and second slope K, known on an open set U that holds the support of
    the weight φ. If L vanishes at t₀ only, and K is not zero there, the sum is √ħ · φ(t₀) · √(2πi/K(t₀)) to
    leading order, times the arrow of the stationary history. -/
theorem stationary_phase (hU : IsOpen U) (h0 : t₀ ∈ U) (hs : tsupport φ ⊆ U) (cs : HasCompactSupport φ)
    (hA : ∀ t ∈ U, HasDerivAt A (L t) t) (hL : ∀ t ∈ U, HasDerivAt L (K t) t) (hK : ContinuousOn K U)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ') (z : L t₀ = 0) (k : K t₀ ≠ 0)
    (only : ∀ t ∈ tsupport φ, L t = 0 → t = t₀) :
    Tendsto (fun ħ => (∫ t, (φ t : ℂ) * arrow ħ (A t)) / (√ħ * arrow ħ (A t₀))) (𝓝[>] 0)
      (𝓝 (φ t₀ * (2 * π * Complex.I / K t₀) ^ (1 / 2 : ℂ))) := by
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have cL : ContinuousOn L U := fun t ht => (hL t ht).continuousAt.continuousWithinAt
  have sup : ∀ F : ℝ → ℝ, (∀ t, φ t = 0 → φ' t = 0 → F t = 0) → (∀ t ∈ U, ContinuousAt F t) →
      ∃ C, ∀ t, |F t| ≤ C := fun F h1 h2 => by
    have off : ∀ t ∉ tsupport φ, F =ᶠ[𝓝 t] 0 := fun t s => by
      filter_upwards [weight_off hφ t s] with r hr using h1 r hr.1 hr.2
    have c : Continuous F := cont_of (φ := φ) (fun t s => h2 t (hs s)) off
    exact (HasCompactSupport.intro cs.isCompact fun t s => (off t s).self_of_nhds).exists_bound_of_continuous c
  obtain ⟨C1, h1⟩ := sup φ (fun t a _ => a) fun t _ => cφ.continuousAt
  obtain ⟨C2, h2⟩ := sup (fun t => φ' t * L t) (fun t _ b => by simp [b]) fun t ht =>
    hφ'.continuousAt.mul (hL t ht).continuousAt
  obtain ⟨C3, h3⟩ := sup (fun t => φ t * K t) (fun t a _ => by simp [a]) fun t ht =>
    cφ.continuousAt.mul (hK.continuousAt (hU.mem_nhds ht))
  have slope : ContinuousOn (dslope L t₀) (tsupport φ) :=
    ((continuousOn_dslope (hU.mem_nhds h0)).mpr ⟨cL, (hL t₀ h0).differentiableAt⟩).mono hs
  have pos : ∀ t ∈ tsupport φ, 0 < |dslope L t₀ t| := fun t ht => by
    rw [abs_pos]
    by_cases e : t = t₀
    · rw [e, dslope_same, (hL t₀ h0).deriv]; exact k
    · rw [dslope_of_ne _ e, slope_def_field, z, sub_zero]
      exact div_ne_zero (fun w => e (only t ht w)) (sub_ne_zero.mpr e)
  obtain ⟨c, c0, hc⟩ : ∃ c > 0, ∀ t ∈ tsupport φ, c ≤ |dslope L t₀ t| :=
    cs.isCompact.exists_forall_le' (continuous_abs.comp_continuousOn slope) pos
  rw [← model_eq _ k]
  refine phase_core hU h0 hs hA hL hK hφ hφ' z c0 (fun t ht => ?_) (C := max C1 (max C2 C3))
    (fun t => (h1 t).trans (le_max_left _ _)) (fun t => (h2 t).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun t => (h3 t).trans ((le_max_right _ _).trans (le_max_right _ _))) (cφ.integrable_of_hasCompactSupport cs)
  have e : L t = (t - t₀) * dslope L t₀ t := by
    have := sub_smul_dslope L t₀ t
    rw [z, sub_zero, smul_eq_mul] at this; exact this.symm
  rw [e, abs_mul, mul_comm]
  gcongr; exact hc t ht

/-- The length of the sum is √ħ · |φ(t₀)| · √(2π/|K(t₀)|), to leading order. -/
theorem stationary_phase_size (hU : IsOpen U) (h0 : t₀ ∈ U) (hs : tsupport φ ⊆ U) (cs : HasCompactSupport φ)
    (hA : ∀ t ∈ U, HasDerivAt A (L t) t) (hL : ∀ t ∈ U, HasDerivAt L (K t) t) (hK : ContinuousOn K U)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ') (z : L t₀ = 0) (k : K t₀ ≠ 0)
    (only : ∀ t ∈ tsupport φ, L t = 0 → t = t₀) :
    Tendsto (fun ħ => ‖∫ t, (φ t : ℂ) * arrow ħ (A t)‖ / √ħ) (𝓝[>] 0) (𝓝 (|φ t₀| * √(2 * π / |K t₀|))) := by
  have r := size_of (a := arrow) (x₀ := A t₀) (N := fun ħ _ => ∫ t, (φ t : ℂ) * arrow ħ (A t)) arrow_norm
    (stationary_phase hU h0 hs cs hA hL hK hφ hφ' z k only)
  rwa [norm_mul, ← model_eq _ k, model_norm _ k, Complex.norm_real, Real.norm_eq_abs] at r

/-- **The average settles, for any action.** The average of any smooth quantity f tends to its value at the stationary
    history. The total is not zero for small ħ: `general_total_ne`. -/
theorem general_average_settles (hU : IsOpen U) (h0 : t₀ ∈ U) (hs : tsupport φ ⊆ U) (cs : HasCompactSupport φ)
    (hA : ∀ t ∈ U, HasDerivAt A (L t) t) (hL : ∀ t ∈ U, HasDerivAt L (K t) t) (hK : ContinuousOn K U)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ') (z : L t₀ = 0) (k : K t₀ ≠ 0)
    (only : ∀ t ∈ tsupport φ, L t = 0 → t = t₀) (w : φ t₀ ≠ 0)
    (hf : ∀ t ∈ U, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' U) :
    Tendsto (fun ħ => (∫ t, ((f t * φ t : ℝ) : ℂ) * arrow ħ (A t)) / ∫ t, (φ t : ℂ) * arrow ħ (A t))
      (𝓝[>] 0) (𝓝 (f t₀)) := by
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have sub : tsupport (fun t => f t * φ t) ⊆ tsupport φ := tsupport_mul_subset_right
  have d : ∀ t, HasDerivAt (fun t => f t * φ t) (f' t * φ t + f t * φ' t) t := fun t => by
    by_cases s : t ∈ tsupport φ
    · exact (hf t (hs s)).mul (hφ t)
    · have w := weight_off hφ t s
      have f0 : (fun t => f t * φ t) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [w] with r hr
        simp [hr.1]
      simpa [w.self_of_nhds.1, w.self_of_nhds.2] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq f0
  have c : Continuous fun t => f' t * φ t + f t * φ' t := by
    refine cont_of (φ := φ) (fun t s => ?_) fun t s => ?_
    · exact ((hf'.continuousAt (hU.mem_nhds (hs s))).mul cφ.continuousAt).add
        ((hf t (hs s)).continuousAt.mul hφ'.continuousAt)
    · filter_upwards [weight_off hφ t s] with r hr
      simp [hr.1, hr.2]
  have hm : (2 * π * Complex.I / K t₀ : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by rw [← model_eq _ k]; exact model_ne _ k
  have wc : (φ t₀ : ℂ) ≠ 0 := by exact_mod_cast w
  have r := ratio_settles (stationary_phase hU h0 (sub.trans hs) (cs.mul_left (f := f)) hA hL hK d c z k
    fun t ht => only t (sub ht)) (stationary_phase hU h0 hs cs hA hL hK hφ hφ' z k only) (mul_ne_zero wc hm)
  refine r.trans_eq ?_
  congr 1
  push_cast
  rw [mul_div_mul_right _ _ hm, mul_div_assoc, div_self wc, mul_one]

theorem general_total_ne (hU : IsOpen U) (h0 : t₀ ∈ U) (hs : tsupport φ ⊆ U) (cs : HasCompactSupport φ)
    (hA : ∀ t ∈ U, HasDerivAt A (L t) t) (hL : ∀ t ∈ U, HasDerivAt L (K t) t) (hK : ContinuousOn K U)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ') (z : L t₀ = 0) (k : K t₀ ≠ 0)
    (only : ∀ t ∈ tsupport φ, L t = 0 → t = t₀) (w : φ t₀ ≠ 0) :
    ∀ᶠ ħ in 𝓝[>] 0, ∫ t, (φ t : ℂ) * arrow ħ (A t) ≠ 0 := by
  have hm : (2 * π * Complex.I / K t₀ : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by rw [← model_eq _ k]; exact model_ne _ k
  exact total_ne (stationary_phase hU h0 hs cs hA hL hK hφ hφ' z k only) (mul_ne_zero (by exact_mod_cast w) hm)

/-- **The law holds on average, for any action.** Adding up histories, the average slope of the action tends to zero. -/
theorem general_average_law (hU : IsOpen U) (h0 : t₀ ∈ U) (hs : tsupport φ ⊆ U) (cs : HasCompactSupport φ)
    (hA : ∀ t ∈ U, HasDerivAt A (L t) t) (hL : ∀ t ∈ U, HasDerivAt L (K t) t) (hK : ContinuousOn K U)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ') (z : L t₀ = 0) (k : K t₀ ≠ 0)
    (only : ∀ t ∈ tsupport φ, L t = 0 → t = t₀) (w : φ t₀ ≠ 0) :
    Tendsto (fun ħ => (∫ t, ((L t * φ t : ℝ) : ℂ) * arrow ħ (A t)) / ∫ t, (φ t : ℂ) * arrow ħ (A t))
      (𝓝[>] 0) (𝓝 0) := by
  simpa [z] using general_average_settles hU h0 hs cs hA hL hK hφ hφ' z k only w hL hK

/-- **Histories with no stationary action fade.** Any sum whose action B has a slope M that is never zero, divided by a sum
    that does hold a stationary history, goes to zero with ħ. The bound on the first sum is `others_cancel`. -/
theorem others_fade (hU : IsOpen U) (h0 : t₀ ∈ U) (hs : tsupport φ ⊆ U) (cs : HasCompactSupport φ)
    (hA : ∀ t ∈ U, HasDerivAt A (L t) t) (hL : ∀ t ∈ U, HasDerivAt L (K t) t) (hK : ContinuousOn K U)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ') (z : L t₀ = 0) (k : K t₀ ≠ 0)
    (only : ∀ t ∈ tsupport φ, L t = 0 → t = t₀) (w : φ t₀ ≠ 0)
    (B M χ ψ' : ℝ → ℝ) (hB : ∀ t, HasDerivAt B (M t) t) (slope : ∀ t, M t ≠ 0)
    (hψ : ∀ t, HasDerivAt (fun t => χ t / M t) (ψ' t) t) (i0 : Integrable χ) (i1 : Integrable fun t => χ t / M t)
    (i2 : Integrable ψ') :
    Tendsto (fun ħ => (∫ t, (χ t : ℂ) * arrow ħ (B t)) / ∫ t, (φ t : ℂ) * arrow ħ (A t)) (𝓝[>] 0) (𝓝 0) := by
  have hm : (2 * π * Complex.I / K t₀ : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by rw [← model_eq _ k]; exact model_ne _ k
  exact fades (fun ħ hħ => others_cancel ħ hħ B M χ ψ' hB slope hψ i0 i1 i2)
    (stationary_phase hU h0 hs cs hA hL hK hφ hφ' z k only) (mul_ne_zero (by exact_mod_cast w) hm)
end general

/-- The same, against the bell curve: histories with no stationary action fade. -/
theorem others_fade_bell (σ k A₀ t₀ t₁ : ℝ) (hσ : σ ≠ 0) (hk : k ≠ 0)
    (B M χ ψ' : ℝ → ℝ) (hB : ∀ t, HasDerivAt B (M t) t) (slope : ∀ t, M t ≠ 0)
    (hψ : ∀ t, HasDerivAt (fun t => χ t / M t) (ψ' t) t) (i0 : Integrable χ) (i1 : Integrable fun t => χ t / M t)
    (i2 : Integrable ψ') :
    Tendsto (fun ħ => (∫ t, (χ t : ℂ) * arrow ħ (B t))
      / ∫ t, (bell σ t₁ t : ℂ) * arrow ħ (A₀ + k * (t - t₀) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
  have h := bell_phase σ k A₀ t₀ t₁ hσ hk (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)
    continuous_const 0 1 (by simp) (by simp)
  have hb : ((1 * bell σ t₁ t₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos one_pos (bell_pos σ t₁ t₀)).ne'
  simpa using fades (fun ħ hħ => others_cancel ħ hħ B M χ ψ' hB slope hψ i0 i1 i2) h
    (mul_ne_zero hb (model_ne k hk))

/-- **Stationary phase, in one line.** A is twice and φ once continuously differentiable, on the whole line. -/
theorem stationary_phase_smooth (A φ : ℝ → ℝ) (t₀ : ℝ) (hA : ContDiff ℝ 2 A) (hφ : ContDiff ℝ 1 φ)
    (cs : HasCompactSupport φ) (z : deriv A t₀ = 0) (k : deriv (deriv A) t₀ ≠ 0)
    (only : ∀ t ∈ tsupport φ, deriv A t = 0 → t = t₀) :
    Tendsto (fun ħ => ‖∫ t, (φ t : ℂ) * arrow ħ (A t)‖ / √ħ) (𝓝[>] 0)
      (𝓝 (|φ t₀| * √(2 * π / |deriv (deriv A) t₀|))) := by
  have h1 : ContDiff ℝ 1 (deriv A) := (contDiff_succ_iff_deriv.mp (one_add_one_eq_two (R := WithTop ℕ∞) ▸ hA)).2.2
  exact stationary_phase_size isOpen_univ trivial (Set.subset_univ _) cs
    (fun t _ => (hA.differentiable (by norm_num) t).hasDerivAt)
    (fun t _ => (h1.differentiable (by norm_num) t).hasDerivAt) (h1.continuous_deriv le_rfl).continuousOn
    (fun t => (hφ.differentiable (by norm_num) t).hasDerivAt) (hφ.continuous_deriv le_rfl) z k only

/-! ### Many struts at once, parabola of an action -/

section many
open FourierTransform SchwartzMap
open scoped InnerProductSpace
variable {ι : Type*} [Fintype ι]

/-- A bell in many directions, each with its own complex width. -/
noncomputable def tent (b : ι → ℂ) (x : EuclideanSpace ℝ ι) : ℂ := Complex.exp (-∑ i, b i * (x i : ℂ) ^ 2)

theorem tent_cont (b : ι → ℂ) : Continuous (tent b) := by unfold tent; fun_prop

theorem tent_norm (b : ι → ℂ) (hb : ∀ i, 0 ≤ (b i).re) (x : EuclideanSpace ℝ ι) : ‖tent b x‖ ≤ 1 := by
  rw [tent, Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, Complex.re_sum, neg_nonpos]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul]
  exact mul_nonneg (sq_nonneg _) (hb i)

theorem tent_integrable (b : ι → ℂ) (hb : ∀ i, 0 < (b i).re) : Integrable (tent b) := by
  rw [← (PiLp.volume_preserving_toLp ι).integrable_comp_emb (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simpa [Function.comp_def, tent] using GaussianFourier.integrable_cexp_neg_sum_mul_add hb fun _ => 0

/-- Fourier turns a bell into a bell. -/
theorem tent_fourier (b : ι → ℂ) (hb : ∀ i, 0 < (b i).re) (w : EuclideanSpace ℝ ι) :
    𝓕 (tent b) w = (∏ i, (π / b i) ^ (1 / 2 : ℂ)) * tent (fun i => π ^ 2 / b i) w := by
  rw [Real.fourier_eq', ← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have e := GaussianFourier.integral_cexp_neg_sum_mul_add hb fun i => -2 * π * Complex.I * w i
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum] at e
  convert e using 1
  · refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [tent, smul_eq_mul]
    rw [← Complex.exp_add, add_comm]
    congr 2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [tent]; congr 2
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : b i ≠ 0 := by intro h; simpa [h] using hb i
    field_simp
    ring_nf; simp

theorem swap_sum (b : ι → ℂ) (hb : ∀ i, 0 < (b i).re) (φ ψ : EuclideanSpace ℝ ι → ℂ) (iψ : Integrable ψ)
    (h1 : ∀ x, 𝓕 ψ x = φ x) :
    ∫ x, φ x * tent b x = (∏ i, (π / b i) ^ (1 / 2 : ℂ)) * ∫ w, ψ w * tent (fun i => π ^ 2 / b i) w := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (EuclideanSpace ℝ ι))
    Real.continuous_fourierChar continuous_inner iψ (tent_integrable b hb)
  have h1 : ∀ x, VectorFourier.fourierIntegral 𝐞 volume (innerₗ (EuclideanSpace ℝ ι)) ψ x = φ x := h1
  have h2 : ∀ x, VectorFourier.fourierIntegral 𝐞 volume (innerₗ (EuclideanSpace ℝ ι)).flip (tent b) x
      = 𝓕 (tent b) x := fun x => by
    have : (innerₗ (EuclideanSpace ℝ ι)).flip = innerₗ (EuclideanSpace ℝ ι) := by
      ext x y; simp
    rw [this]; rfl
  simp only [h1, h2, smul_eq_mul, tent_fourier b hb] at h
  rw [h, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun w => by ring)

/-- A sum against bells follows its bells, when they change continuously and stay below one. -/
theorem tent_limit (φ : EuclideanSpace ℝ ι → ℂ) (cφ : Continuous φ) (iφ : Integrable φ) (b : ℝ → ι → ℂ)
    (bc : ∀ i, Continuous fun ε => b ε i) (bp : ∀ ε > 0, ∀ i, 0 ≤ (b ε i).re) :
    Tendsto (fun ε => ∫ x, φ x * tent (b ε) x) (𝓝[>] 0) (𝓝 (∫ x, φ x * tent (b 0) x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖) ?_ ?_ iφ.norm ?_
  · exact .of_forall fun ε => (cφ.mul (tent_cont _)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine .of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (tent_norm _ (bp ε hε) x)
  · refine .of_forall fun x => ?_
    have : Continuous fun ε => φ x * tent (b ε) x := continuous_const.mul (Complex.continuous_exp.comp
      (continuous_finsetSum _ fun i _ => (bc i).mul continuous_const).neg)
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds

theorem root_model (ħ k : ℝ) (hħ : 0 < ħ) (hk : k ≠ 0) :
    (π / (-(k / (2 * ħ)) * Complex.I) : ℂ) ^ (1 / 2 : ℂ) = √ħ * model k := by
  have kc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have e : (π / (-(k / (2 * ħ)) * Complex.I) : ℂ) = (ħ : ℝ) * (2 * π * Complex.I / k) := by
    field_simp; simp
  have e2 : ((ħ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (√ħ : ℝ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow hħ.le]; push_cast; rfl
  rw [e, Complex.ofReal_mul_cpow hħ.le, e2, model_eq k hk]

theorem root_cont (β : ℝ) (h2 : β ≠ 0) :
    ContinuousAt (fun ε : ℝ => (π / (ε - β * Complex.I) : ℂ) ^ (1 / 2 : ℂ)) 0 := by
  have im : (((0 : ℝ) : ℂ) - β * Complex.I).im = -β := by
    rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im]; ring
  have n : ((0 : ℝ) : ℂ) - β * Complex.I ≠ 0 := fun h => h2 (by
    rw [h, Complex.zero_im] at im; linarith)
  have sl : (π / ((0 : ℝ) - β * Complex.I) : ℂ) ∈ Complex.slitPlane := by
    right
    have h1 := Complex.normSq_pos.mpr n
    rw [div_eq_mul_inv, Complex.im_ofReal_mul, Complex.inv_im, im, neg_neg]
    exact mul_ne_zero pi_ne_zero (div_ne_zero h2 h1.ne')
  have c : ContinuousAt (fun ε : ℝ => (π / (ε - β * Complex.I) : ℂ)) 0 := by
    fun_prop (disch := assumption)
  exact c.cpow continuousAt_const sl

theorem root_limit (ħ k : ℝ) (hħ : 0 < ħ) (hk : k ≠ 0) :
    Tendsto (fun ε : ℝ => (π / (ε - (k / (2 * ħ) : ℝ) * Complex.I) : ℂ) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 (√ħ * model k)) := by
  have c := (root_cont (k / (2 * ħ)) (div_ne_zero hk (by positivity))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e : (π / (((0 : ℝ) : ℂ) - (k / (2 * ħ) : ℝ) * Complex.I) : ℂ) = π / (-(k / (2 * ħ)) * Complex.I) := by
    push_cast; congr 1; ring
  rwa [e, root_model ħ k hħ hk] at c

/-- **The sum over many struts, exactly.** Any weight φ that fades fast, and a parabola of an action: the sum equals
    √ħ for each strut, times a fixed number, times a sum that tends to φ(0). -/
theorem many_exact (ħ : ℝ) (hħ : 0 < ħ) (k : ι → ℝ) (hk : ∀ i, k i ≠ 0) (φ ψ : EuclideanSpace ℝ ι → ℂ)
    (cφ : Continuous φ) (iφ : Integrable φ) (cψ : Continuous ψ) (iψ : Integrable ψ) (h1 : ∀ x, 𝓕 ψ x = φ x) :
    ∫ x, φ x * arrow ħ ((∑ i, k i * x i ^ 2) / 2)
      = (∏ i, (√ħ * model (k i))) * ∫ w, ψ w * tent (fun i => 2 * π ^ 2 * ħ / k i * Complex.I) w := by
  have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have kc : ∀ i, (k i : ℂ) ≠ 0 := fun i => by exact_mod_cast hk i
  have pc : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ι → ℂ, b = fun (ε : ℝ) i => (ε : ℂ) - (k i / (2 * ħ) : ℝ) * Complex.I := ⟨_, rfl⟩
  have bre : ∀ ε i, (b ε i).re = ε := fun ε i => by
    simp only [hb, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring
  have bim : ∀ ε i, (b ε i).im = -(k i / (2 * ħ)) := fun ε i => by
    simp only [hb, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring
  have bne : ∀ ε i, b ε i ≠ 0 := fun ε i h => by
    have := bim ε i
    rw [h, Complex.zero_im] at this
    have := div_ne_zero (hk i) (show 2 * ħ ≠ 0 by positivity)
    simp_all
  have bc : ∀ i, Continuous fun ε => b ε i := fun i => by simp only [hb]; fun_prop
  have b0 : ∀ i, b 0 i = -(k i / (2 * ħ)) * Complex.I := fun i => by simp only [hb]; push_cast; ring
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have l1 := tent_limit φ cφ iφ b bc fun ε hε i => by rw [bre]; exact le_of_lt hε
  have l2 := tent_limit ψ cψ iψ (fun ε i => π ^ 2 / b ε i)
    (fun i => continuous_const.div (bc i) fun ε => bne ε i) fun ε hε i => by
      rw [← Complex.ofReal_pow, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, bre]
      have := Complex.normSq_nonneg (b ε i)
      have : 0 < ε := hε
      positivity
  have l3 : Tendsto (fun ε => ∏ i, (π / b ε i) ^ (1 / 2 : ℂ)) (𝓝[>] 0) (𝓝 (∏ i, (√ħ * model (k i)))) := by
    rw [hb]; exact tendsto_finsetProd _ fun i _ => root_limit ħ (k i) hħ (hk i)
  have u := tendsto_nhds_unique (l1.congr' (by
    filter_upwards [pos] with ε hε using swap_sum (b ε) (fun i => by rw [bre]; exact hε) φ ψ iψ h1)) (l3.mul l2)
  have t0 : ∀ x : EuclideanSpace ℝ ι, tent (b 0) x = arrow ħ ((∑ i, k i * x i ^ 2) / 2) := fun x => by
    rw [tent, arrow]; congr 1
    simp only [b0]; push_cast
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have t1 : (fun i => (π : ℂ) ^ 2 / b 0 i) = fun i => 2 * π ^ 2 * ħ / k i * Complex.I := by
    funext i
    rw [b0]
    have := kc i
    field_simp; simp
  simp only [t0, t1] at u
  exact u

theorem many_diagonal (k : ι → ℝ) (hk : ∀ i, k i ≠ 0) (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    Tendsto (fun ħ => (∫ x, φ x * arrow ħ ((∑ i, k i * x i ^ 2) / 2)) / (√ħ : ℂ) ^ Fintype.card ι) (𝓝[>] 0)
      (𝓝 (φ 0 * ∏ i, model (k i))) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓢(EuclideanSpace ℝ ι, ℂ), 𝓕 ψ = φ := ⟨𝓕⁻ φ, FourierTransform.fourier_fourierInv_eq φ⟩
  have h1 : ∀ x, 𝓕 (ψ : EuclideanSpace ℝ ι → ℂ) x = φ x := fun x => by rw [← SchwartzMap.fourier_coe, hψ]
  have l := tent_limit ψ ψ.continuous ψ.integrable (fun ħ i => 2 * π ^ 2 * ħ / k i * Complex.I)
    (fun i => by fun_prop) fun ħ _ i => by
      have : (2 * π ^ 2 * ħ / k i * Complex.I : ℂ) = ((2 * π ^ 2 * ħ / k i : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have e : ∫ x, ψ x * tent (fun i => 2 * π ^ 2 * ((0 : ℝ) : ℂ) / k i * Complex.I) x = φ 0 := by
    rw [← h1, Real.fourier_eq']; simp [tent]
  rw [e] at l
  rw [mul_comm]
  refine (l.const_mul (∏ i, model (k i))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  have hħ : 0 < ħ := hħ
  have hrc : ((√ħ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hħ).ne'
  rw [many_exact ħ hħ k hk φ ψ φ.continuous φ.integrable ψ.continuous ψ.integrable h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  field_simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- The fixed number of a parabola T: one Fresnel number for each principal direction. -/
noncomputable def manyModel (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) : ℂ := ∏ i, model (hT.eigenvalues rfl i)

omit [MeasurableSpace V] [BorelSpace V] in
theorem eigen_ne (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) (d : T.det ≠ 0) (i) : hT.eigenvalues rfl i ≠ 0 := by
  rw [hT.det_eq_prod_eigenvalues rfl] at d
  exact fun h => d (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))

omit [MeasurableSpace V] [BorelSpace V] in
theorem manyModel_ne (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) (d : T.det ≠ 0) : manyModel T hT ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => model_ne _ (eigen_ne T hT d i)

omit [MeasurableSpace V] [BorelSpace V] in
/-- Its size is √((2π)ⁿ/|det T|). -/
theorem manyModel_norm (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) (d : T.det ≠ 0) :
    ‖manyModel T hT‖ = √((2 * π) ^ Module.finrank ℝ V / |T.det|) := by
  rw [manyModel, norm_prod, Finset.prod_congr rfl fun i _ => model_norm _ (eigen_ne T hT d i),
    ← Real.sqrt_prod _ fun i _ => by positivity, Finset.prod_div_distrib, hT.det_eq_prod_eigenvalues rfl]
  simp [Finset.abs_prod]

/-- **Many struts at once.** The action is a parabola T in any number of directions, up or down in each, but flat in none.
    The sum over all histories is √ħ for each direction, times φ at the stationary history, times a fixed number. -/
theorem many_struts (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) (d : T.det ≠ 0) (φ : 𝓢(V, ℂ)) :
    Tendsto (fun ħ => (∫ x, φ x * arrow ħ (⟪T x, x⟫_ℝ / 2)) / (√ħ : ℂ) ^ Module.finrank ℝ V) (𝓝[>] 0)
      (𝓝 (φ 0 * manyModel T hT)) := by
  set r := (hT.eigenvectorBasis rfl).repr with hr
  have h := many_diagonal (hT.eigenvalues rfl) (eigen_ne T hT d)
    (compCLMOfContinuousLinearEquiv ℂ r.symm.toContinuousLinearEquiv φ)
  simp only [Fintype.card_fin] at h
  refine (h.congr fun ħ => ?_).trans_eq (by simp [manyModel])
  congr 1
  rw [← r.measurePreserving.integral_comp r.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e : ⟪T x, x⟫_ℝ = ∑ i, hT.eigenvalues rfl i * r x i ^ 2 := by
    rw [← r.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr, hT.eigenvectorBasis_apply_self_apply rfl]
    simp; ring
  simp [e]
end many

/-! ### Tools for many struts and any smooth action -/

section tools
open Set
open scoped ContDiff InnerProductSpace

/-- A smooth window: one on the compact set K, and zero outside Ω. -/
theorem window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (h : K ⊆ Ω) :
    ∃ κ : E → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ tsupport κ ⊆ Ω ∧ ∀ x ∈ K, κ x = 1 := by
  obtain ⟨M, hM, h1, h2⟩ := exists_compact_between hK hΩ h
  obtain ⟨κ, k1, -, k3, k4⟩ := exists_contDiff_support_eq_eq_one_iff isOpen_interior hK.isClosed h1
  have t : tsupport κ ⊆ M := by
    rw [tsupport, k3]; exact closure_minimal interior_subset hM.isClosed
  exact ⟨κ, k1, hM.of_isClosed_subset (isClosed_tsupport _) t, t.trans h2, fun x hx => (k4 x).mp hx⟩

/-- Smooth where κ lives is enough, once multiplied by κ. -/
theorem smooth_window {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {κ : E → ℝ} {F : E → W} (hκ : ContDiff ℝ ∞ κ) (hF : ∀ x ∈ tsupport κ, ContDiffAt ℝ ∞ F x) :
    ContDiff ℝ ∞ fun x => κ x • F x := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases s : x ∈ tsupport κ
  · exact hκ.contDiffAt.smul (hF x s)
  · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp s] with y hy
    simp [show κ y = 0 from hy]

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The slope in x, when s is held fixed. -/
noncomputable def slopeX (F : ℝ × V → W) (p : ℝ × V) : V →L[ℝ] W :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ V)

theorem slopeX_smooth {F : ℝ × V → W} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (slopeX F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem slopeX_has {F : ℝ × V → W} (hF : ContDiff ℝ ∞ F) (s : ℝ) (x : V) :
    HasFDerivAt (fun x => F (s, x)) (slopeX F (s, x)) x :=
  (hF.differentiable (by simp) (s, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)

/-- The average slope between 0 and x. -/
noncomputable def chord (F : ℝ × V → W) (p : ℝ × V) : V →L[ℝ] W := ∫ r in (0 : ℝ)..1, slopeX F (p.1, r • p.2)

theorem chord_smooth {F : ℝ × V → W} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (chord F) := by
  refine ContDiff.parametric_intervalIntegral (f := fun q : (ℝ × V) × ℝ => slopeX F (q.1.1, q.2 • q.1.2)) (n := ⊤) ?_
  exact (slopeX_smooth hF).comp (by fun_prop)

theorem chord_cont {F : ℝ × V → W} (hF : ContDiff ℝ ∞ F) (s : ℝ) (x : V) :
    Continuous fun r : ℝ => slopeX F (s, r • x) := (slopeX_smooth hF).continuous.comp (by fun_prop)

theorem chord_apply [CompleteSpace W] {F : ℝ × V → W} (hF : ContDiff ℝ ∞ F) (s : ℝ) (x y : V) :
    chord F (s, x) y = ∫ r in (0 : ℝ)..1, slopeX F (s, r • x) y :=
  ContinuousLinearMap.intervalIntegral_apply ((chord_cont hF s x).intervalIntegrable 0 1) y

theorem chord_eq [CompleteSpace W] {F : ℝ × V → W} (hF : ContDiff ℝ ∞ F) (s : ℝ) (x : V) :
    F (s, x) = F (s, 0) + chord F (s, x) x := by
  have d : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => F (s, r • x)) (slopeX F (s, r • x) x) r := fun r _ => by
    have h := (slopeX_has hF s (r • x)).comp_hasDerivAt r ((hasDerivAt_id r).smul_const x)
    simpa [Function.comp_def] using h
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (((chord_cont hF s x).clm_apply continuous_const).intervalIntegrable 0 1)
  rw [chord_apply hF, this]; simp

theorem chord_zero [CompleteSpace W] (F : ℝ × V → W) (s : ℝ) : chord F (s, 0) = slopeX F (s, 0) := by
  simp [chord]

end tools

section parts
open Set
open scoped ContDiff InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- How much a field of arrows h spreads. -/
noncomputable def spread (D : V →L[ℝ] V) : ℝ := ∑ i, ⟪stdOrthonormalBasis ℝ V i, D (stdOrthonormalBasis ℝ V i)⟫_ℝ

omit [MeasurableSpace V] [BorelSpace V] in
theorem spread_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : E → V →L[ℝ] V} (h : ContDiff ℝ ∞ D) :
    ContDiff ℝ ∞ fun x => spread (D x) := by
  unfold spread
  exact ContDiff.sum fun i _ => contDiff_const.inner ℝ (h.clm_apply contDiff_const)

/-- The sum over all histories x, with weight a and action A. -/
noncomputable def total (ħ : ℝ) (A a : V → ℝ) : ℂ := ∫ x, (a x : ℂ) * arrow ħ (A x)

/-- **Integration by parts in many directions.** If the weight is the slope of the action along a field h, the sum
    is ħ times the sum of the spread of h. -/
theorem parts_many (ħ : ℝ) (hħ : ħ ≠ 0) (A : V → ℝ) (h : V → V) (hA : ContDiff ℝ 1 A) (hh : ContDiff ℝ 1 h)
    (ch : HasCompactSupport h) :
    total ħ A (fun x => fderiv ℝ A x (h x)) = Complex.I * ħ * total ħ A (fun x => spread (fderiv ℝ h x)) := by
  set e := stdOrthonormalBasis ℝ V
  have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have cA : Continuous fun x => arrow ħ (A x) := (arrow_cont ħ).comp hA.continuous
  have cD : Continuous (fderiv ℝ A) := hA.continuous_fderiv (by simp)
  have cD' : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have dE : ∀ x, HasFDerivAt (fun x => arrow ħ (A x))
      ((arrow ħ (A x) * Complex.I / ħ) • Complex.ofRealCLM.comp (fderiv ℝ A x)) x := fun x => by
    have a1 := (hA.differentiable (by simp) x).hasFDerivAt
    have a2 := (arrow_moves ħ (fun t => t) 1 (A x) (hasDerivAt_id _)).hasFDerivAt.comp x a1
    refine a2.congr_fderiv ?_
    ext v
    simp
    ring
  have one : ∀ i, ∫ x, ((⟪e i, h x⟫_ℝ : ℝ) : ℂ) * ((arrow ħ (A x) * Complex.I / ħ) * (fderiv ℝ A x (e i) : ℝ))
      = -∫ x, ((⟪e i, fderiv ℝ h x (e i)⟫_ℝ : ℝ) : ℂ) * arrow ħ (A x) := fun i => by
    have dF : ∀ x, HasFDerivAt (fun x => ((⟪e i, h x⟫_ℝ : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((innerSL ℝ (e i)).comp (fderiv ℝ h x))) x := fun x =>
      Complex.ofRealCLM.hasFDerivAt.comp x ((innerSL ℝ (e i)).hasFDerivAt.comp x
        (hh.differentiable (by simp) x).hasFDerivAt)
    have cs : ∀ f : V → ℂ, Continuous f → (∀ x ∉ tsupport h, f x = 0) → Integrable f := fun f c z =>
      c.integrable_of_hasCompactSupport (HasCompactSupport.intro ch.isCompact z)
    have z1 : ∀ x ∉ tsupport h, h x = 0 := fun x s => image_eq_zero_of_notMem_tsupport s
    have z2 : ∀ x ∉ tsupport h, fderiv ℝ h x = 0 := fun x s =>
      image_eq_zero_of_notMem_tsupport fun q => s (tsupport_fderiv_subset ℝ q)
    have r := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure V)) (v := e i)
      (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun x => ((⟪e i, h x⟫_ℝ : ℝ) : ℂ)) (g := fun x => arrow ħ (A x))
      (f' := fun x => Complex.ofRealCLM.comp ((innerSL ℝ (e i)).comp (fderiv ℝ h x)))
      (g' := fun x => (arrow ħ (A x) * Complex.I / ħ) • Complex.ofRealCLM.comp (fderiv ℝ A x))
      (cs _ (by simp; fun_prop) fun x s => by simp [z2 x s])
      (cs _ (by have := hh.continuous; simp; fun_prop) fun x s => by simp [z1 x s])
      (cs _ (by have := hh.continuous; simp; fun_prop) fun x s => by simp [z1 x s])
      (fun x _ => dF x) fun x _ => dE x
    simpa using r
  have i1 : ∀ i, Integrable fun x => ((⟪e i, h x⟫_ℝ : ℝ) : ℂ)
      * ((arrow ħ (A x) * Complex.I / ħ) * (fderiv ℝ A x (e i) : ℝ)) := fun i => by
    have := hh.continuous
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro ch.isCompact fun x s => by
      simp [image_eq_zero_of_notMem_tsupport s])
  have i2 : ∀ i, Integrable fun x => ((⟪e i, fderiv ℝ h x (e i)⟫_ℝ : ℝ) : ℂ) * arrow ħ (A x) := fun i =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro ch.isCompact fun x s => by
      have : fderiv ℝ h x = 0 := image_eq_zero_of_notMem_tsupport fun q => s (tsupport_fderiv_subset ℝ q)
      simp [this])
  have sum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (Module.finrank ℝ V))) = Finset.univ)
    fun i _ => one i
  rw [← integral_finsetSum _ fun i _ => i1 i, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => i2 i] at sum
  have l : ∀ x, ∑ i, ((⟪e i, h x⟫_ℝ : ℝ) : ℂ) * ((arrow ħ (A x) * Complex.I / ħ) * (fderiv ℝ A x (e i) : ℝ))
      = (Complex.I / ħ) * ((fderiv ℝ A x (h x) : ℝ) * arrow ħ (A x)) := fun x => by
    have : fderiv ℝ A x (h x) = ∑ i, ⟪e i, h x⟫_ℝ * fderiv ℝ A x (e i) := by
      conv_lhs => rw [← e.sum_repr (h x)]
      simp [e.repr_apply_apply]
    rw [this]; push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have m : ∀ x, ∑ i, ((⟪e i, fderiv ℝ h x (e i)⟫_ℝ : ℝ) : ℂ) * arrow ħ (A x)
      = (spread (fderiv ℝ h x) : ℝ) * arrow ħ (A x) := fun x => by
    rw [spread, ← Finset.sum_mul]; push_cast; rfl
  simp only [l, m] at sum
  rw [integral_const_mul] at sum
  unfold total
  have sq := Complex.I_sq
  have k : ∫ x, ((fderiv ℝ A x (h x) : ℝ) : ℂ) * arrow ħ (A x)
      = -(Complex.I * ħ) * ((Complex.I / ħ) * ∫ x, ((fderiv ℝ A x (h x) : ℝ) : ℂ) * arrow ħ (A x)) := by
    field_simp; rw [sq]; ring
  rw [k, sum]; ring
end parts

/-! ### Many struts at once, any smooth action -/

section morse
open Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A weight that may change with s: smooth, and zero outside a closed and bounded part of Ω. -/
def Amp (Ω : Set (ℝ × V)) (a : ℝ × V → ℝ) : Prop := ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ Ω

/-- Where the average second slope can be undone. -/
def Free (𝒜 : ℝ × V → ℝ) : Set (ℝ × V) :=
  {p | chord (slopeX 𝒜) p ∈ range ((↑) : (V ≃L[ℝ] (V →L[ℝ] ℝ)) → V →L[ℝ] (V →L[ℝ] ℝ))}

theorem free_open {𝒜 : ℝ × V → ℝ} (h𝒜 : ContDiff ℝ ∞ 𝒜) : IsOpen (Free 𝒜) :=
  ContinuousLinearEquiv.isOpen.preimage (chord_smooth (slopeX_smooth h𝒜)).continuous

omit [FiniteDimensional ℝ V] in
theorem chord_symm {𝒜 : ℝ × V → ℝ} (h𝒜 : ContDiff ℝ ∞ 𝒜) (s : ℝ) (x v w : V) :
    chord (slopeX 𝒜) (s, x) v w = chord (slopeX 𝒜) (s, x) w v := by
  have h1 := slopeX_smooth h𝒜
  have sy : ∀ y : V, slopeX (slopeX 𝒜) (s, y) v w = slopeX (slopeX 𝒜) (s, y) w v := fun y => by
    have c : ContDiff ℝ ∞ fun x => 𝒜 (s, x) := h𝒜.comp (by fun_prop)
    have e : fderiv ℝ (fun x => 𝒜 (s, x)) = fun x => slopeX 𝒜 (s, x) := funext fun x => (slopeX_has h𝒜 s x).fderiv
    have e2 : fderiv ℝ (fderiv ℝ fun x => 𝒜 (s, x)) y = slopeX (slopeX 𝒜) (s, y) := by
      rw [e]; exact (slopeX_has h1 s y).fderiv
    have := (c.contDiffAt (x := y)).isSymmSndFDerivAt (by simp) v w
    rwa [e2] at this
  have ap : ∀ v w : V, chord (slopeX 𝒜) (s, x) v w = ∫ r in (0 : ℝ)..1, slopeX (slopeX 𝒜) (s, r • x) v w := fun v w => by
    rw [chord_apply h1]
    exact ContinuousLinearMap.intervalIntegral_apply
      (((chord_cont h1 s x).clm_apply continuous_const).intervalIntegrable 0 1) w
  rw [ap, ap]; simp only [sy]

/-- The matrix that turns a slope into a field, cut off by the window κ. -/
noncomputable def undo (𝒜 : ℝ × V → ℝ) (κ : ℝ × V → ℝ) (p : ℝ × V) : (V →L[ℝ] ℝ) →L[ℝ] V :=
  κ p • (chord (slopeX 𝒜) p).inverse

theorem undo_smooth {𝒜 κ : ℝ × V → ℝ} (h𝒜 : ContDiff ℝ ∞ 𝒜) (hκ : Amp (Free 𝒜) κ) : ContDiff ℝ ∞ (undo 𝒜 κ) := by
  refine smooth_window hκ.1 fun p hp => ?_
  obtain ⟨e, he⟩ := hκ.2.2 hp
  have h := (chord_smooth (slopeX_smooth h𝒜)).contDiffAt (x := p)
  have k := contDiffAt_map_inverse (n := ∞) e
  rw [he] at k
  exact k.comp p h

/-- The field that carries the weight κ·G(x)x. -/
noncomputable def field (𝒜 κ : ℝ × V → ℝ) (G : ℝ × V → V →L[ℝ] ℝ) (p : ℝ × V) : V := undo 𝒜 κ p (G p)

omit [FiniteDimensional ℝ V] in
theorem field_slope {𝒜 κ : ℝ × V → ℝ} (h𝒜 : ContDiff ℝ ∞ 𝒜) (flat : ∀ s, slopeX 𝒜 (s, 0) = 0) (hκ : Amp (Free 𝒜) κ)
    (G : ℝ × V → V →L[ℝ] ℝ) (s : ℝ) (x : V) :
    slopeX 𝒜 (s, x) (field 𝒜 κ G (s, x)) = κ (s, x) * G (s, x) x := by
  by_cases hp : (s, x) ∈ tsupport κ
  · obtain ⟨e, he⟩ := hκ.2.2 hp
    rw [chord_eq (slopeX_smooth h𝒜) s x, flat, zero_add, chord_symm h𝒜, field, undo, ← he]
    simp
  · have : κ (s, x) = 0 := image_eq_zero_of_notMem_tsupport hp
    simp [field, undo, this]

theorem field_smooth {𝒜 κ : ℝ × V → ℝ} (h𝒜 : ContDiff ℝ ∞ 𝒜) (hκ : Amp (Free 𝒜) κ) {G : ℝ × V → V →L[ℝ] ℝ}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (field 𝒜 κ G) := (undo_smooth h𝒜 hκ).clm_apply hG

omit [FiniteDimensional ℝ V] in
theorem field_off {𝒜 κ : ℝ × V → ℝ} {G : ℝ × V → V →L[ℝ] ℝ} : tsupport (field 𝒜 κ G) ⊆ tsupport κ :=
  closure_mono fun p hp h => hp (by simp [field, undo, h])

theorem spread_amp {Ω : Set (ℝ × V)} {κ : ℝ × V → ℝ} (hκ : Amp Ω κ) {h : ℝ × V → V} (hh : ContDiff ℝ ∞ h)
    (sub : tsupport h ⊆ tsupport κ) : Amp Ω fun p => spread (slopeX h p) := by
  have t : tsupport (fun p => spread (slopeX h p)) ⊆ tsupport h := by
    refine closure_minimal (fun p hp => ?_) (isClosed_tsupport _)
    by_contra q
    have : fderiv ℝ h p = 0 := image_eq_zero_of_notMem_tsupport fun q' => q (tsupport_fderiv_subset ℝ q')
    exact hp (by simp [slopeX, this, spread])
  exact ⟨spread_smooth (slopeX_smooth hh), hκ.2.1.of_isClosed_subset (isClosed_tsupport _) (t.trans sub),
    (t.trans sub).trans hκ.2.2⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem slice_cs {E : Type*} [NormedAddCommGroup E] {a : ℝ × V → E} (c : HasCompactSupport a) (s : ℝ) :
    HasCompactSupport fun x => a (s, x) :=
  HasCompactSupport.intro (c.isCompact.image continuous_snd) fun x hx => by
    by_contra q
    exact hx ⟨(s, x), subset_tsupport _ q, rfl⟩

variable [MeasurableSpace V] [BorelSpace V]

theorem field_parts {𝒜 κ : ℝ × V → ℝ} (h𝒜 : ContDiff ℝ ∞ 𝒜) (flat : ∀ s, slopeX 𝒜 (s, 0) = 0) (hκ : Amp (Free 𝒜) κ)
    {G : ℝ × V → V →L[ℝ] ℝ} (hG : ContDiff ℝ ∞ G) (s ħ : ℝ) (hħ : 0 < ħ) :
    total ħ (fun x => 𝒜 (s, x)) (fun x => κ (s, x) * G (s, x) x)
      = Complex.I * ħ * total ħ (fun x => 𝒜 (s, x)) (fun x => spread (slopeX (field 𝒜 κ G) (s, x))) := by
  have hh := field_smooth h𝒜 hκ hG
  have i : ContDiff ℝ ∞ fun x : V => (s, x) := by fun_prop
  have r := parts_many ħ hħ.ne' (fun x => 𝒜 (s, x)) (fun x => field 𝒜 κ G (s, x)) ((h𝒜.comp i).of_le (by simp))
    ((hh.comp i).of_le (by simp))
    (slice_cs (hκ.2.1.of_isClosed_subset (isClosed_tsupport _) field_off) s)
  simpa only [(slopeX_has h𝒜 s _).fderiv, (slopeX_has hh s _).fderiv, field_slope h𝒜 flat hκ] using r

/-- A weight that is zero at the stationary history gains a factor ħ. -/
theorem gain {𝒜 : ℝ × V → ℝ} (h𝒜 : ContDiff ℝ ∞ 𝒜) (flat : ∀ s, slopeX 𝒜 (s, 0) = 0) {a : ℝ × V → ℝ}
    (ha : Amp (Free 𝒜) a) : ∃ b, Amp (Free 𝒜) b ∧ ∀ s, a (s, 0) = 0 → ∀ ħ > 0,
      total ħ (fun x => 𝒜 (s, x)) (fun x => a (s, x)) = Complex.I * ħ * total ħ (fun x => 𝒜 (s, x)) fun x => b (s, x) := by
  obtain ⟨κ, k1, k2, k3, k4⟩ := window ha.2.1.isCompact (free_open h𝒜) ha.2.2
  have hκ : Amp (Free 𝒜) κ := ⟨k1, k2, k3⟩
  refine ⟨_, spread_amp hκ (field_smooth h𝒜 hκ (chord_smooth ha.1)) field_off, fun s z ħ hħ => ?_⟩
  rw [← field_parts h𝒜 flat hκ (chord_smooth ha.1) s ħ hħ]
  congr 1; funext x
  have e := chord_eq ha.1 s x
  rw [z, zero_add] at e
  rw [← e]
  by_cases hp : (s, x) ∈ tsupport a
  · rw [k4 _ hp, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]

/-- Every weight is a multiple of one window κ₀, up to a factor ħ. -/
theorem reduce {𝒜 : ℝ × V → ℝ} (h𝒜 : ContDiff ℝ ∞ 𝒜) (flat : ∀ s, slopeX 𝒜 (s, 0) = 0) {a κ₀ : ℝ × V → ℝ}
    (ha : Amp (Free 𝒜) a) (h₀ : Amp (Free 𝒜) κ₀) : ∃ b, Amp (Free 𝒜) b ∧ ∀ s, κ₀ (s, 0) = 1 → ∀ ħ > 0,
      total ħ (fun x => 𝒜 (s, x)) (fun x => a (s, x)) = a (s, 0) * total ħ (fun x => 𝒜 (s, x)) (fun x => κ₀ (s, x))
        + Complex.I * ħ * total ħ (fun x => 𝒜 (s, x)) fun x => b (s, x) := by
  have sl : ContDiff ℝ ∞ fun p : ℝ × V => a (p.1, 0) := ha.1.comp (by fun_prop)
  have t : tsupport (fun p : ℝ × V => a (p.1, 0) * κ₀ p) ⊆ tsupport κ₀ := tsupport_mul_subset_right
  have hc : Amp (Free 𝒜) fun p => a p - a (p.1, 0) * κ₀ p :=
    ⟨ha.1.sub (sl.mul h₀.1), ha.2.1.sub h₀.2.1.mul_left,
      (tsupport_sub _ _).trans (union_subset ha.2.2 (t.trans h₀.2.2))⟩
  obtain ⟨b, hb, h⟩ := gain h𝒜 flat hc
  refine ⟨b, hb, fun s z ħ hħ => ?_⟩
  rw [← h s (by simp [z]) ħ hħ]
  have c : Continuous fun x => arrow ħ (𝒜 (s, x)) := (arrow_cont ħ).comp (h𝒜.continuous.comp (by fun_prop))
  have ca : Continuous fun x => a (s, x) := ha.1.continuous.comp (by fun_prop)
  have c0 : Continuous fun x => κ₀ (s, x) := h₀.1.continuous.comp (by fun_prop)
  have i1 : Integrable fun x => (a (s, x) : ℂ) * arrow ħ (𝒜 (s, x)) :=
    Continuous.integrable_of_hasCompactSupport ((Complex.continuous_ofReal.comp ca).mul c)
      (HasCompactSupport.intro (slice_cs ha.2.1 s).isCompact fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have i2 : Integrable fun x => (κ₀ (s, x) : ℂ) * arrow ħ (𝒜 (s, x)) :=
    Continuous.integrable_of_hasCompactSupport ((Complex.continuous_ofReal.comp c0).mul c)
      (HasCompactSupport.intro (slice_cs h₀.2.1 s).isCompact fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])
  unfold total
  rw [← integral_const_mul, ← integral_add (i2.const_mul _) (by
    refine (i1.sub (i2.const_mul (a (s, 0) : ℂ))).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; push_cast; ring)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only; push_cast; ring

/-- One bound for all s. -/
theorem one_bound {E : Type*} [NormedAddCommGroup E] {Ψ : ℝ × V → E}
    (c : Continuous Ψ) (cs : HasCompactSupport Ψ) :
    ∃ β : V → ℝ, Integrable β ∧ ∀ s x, ‖Ψ (s, x)‖ ≤ β x := by
  obtain ⟨C, hC⟩ := cs.exists_bound_of_continuous c
  have K : IsCompact (Prod.snd '' tsupport Ψ) := cs.isCompact.image continuous_snd
  refine ⟨(Prod.snd '' tsupport Ψ).indicator fun _ => C,
    (integrable_indicator_iff K.measurableSet).mpr (integrableOn_const K.measure_lt_top.ne), fun s x => ?_⟩
  by_cases hx : x ∈ Prod.snd '' tsupport Ψ
  · rw [indicator_of_mem hx]; exact hC _
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun q => hx ⟨(s, x), q, rfl⟩, norm_zero]

theorem total_bound {Ω : Set (ℝ × V)} (𝒜 : ℝ × V → ℝ) {a : ℝ × V → ℝ} (ha : Amp Ω a) :
    ∃ C, 0 ≤ C ∧ ∀ s ħ, ‖total ħ (fun x => 𝒜 (s, x)) fun x => a (s, x)‖ ≤ C := by
  obtain ⟨β, h1, h2⟩ := one_bound ha.1.continuous ha.2.1
  refine ⟨∫ x, β x, integral_nonneg fun x => (norm_nonneg _).trans (h2 0 x), fun s ħ => ?_⟩
  refine norm_integral_le_of_norm_le h1 (.of_forall fun x => ?_)
  rw [norm_mul, arrow_norm, mul_one, Complex.norm_real]; exact h2 s x

/-- Every sum is controlled by the sum with the window κ₀, up to any power of ħ. -/
theorem controlled {𝒜 : ℝ × V → ℝ} (h𝒜 : ContDiff ℝ ∞ 𝒜) (flat : ∀ s, slopeX 𝒜 (s, 0) = 0) {κ₀ : ℝ × V → ℝ}
    (h₀ : Amp (Free 𝒜) κ₀) (one : ∀ s ∈ Icc (0 : ℝ) 1, κ₀ (s, 0) = 1) (N : ℕ) : ∀ a, Amp (Free 𝒜) a →
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ ħ ∈ Ioc (0 : ℝ) 1, ‖total ħ (fun x => 𝒜 (s, x)) fun x => a (s, x)‖
      ≤ C * (‖total ħ (fun x => 𝒜 (s, x)) fun x => κ₀ (s, x)‖ + ħ ^ N) := by
  induction N with
  | zero =>
    intro a ha
    obtain ⟨C, C0, h⟩ := total_bound 𝒜 ha
    refine ⟨C, C0, fun s _ ħ _ => (h s ħ).trans ?_⟩
    rw [pow_zero]
    nlinarith [norm_nonneg (total ħ (fun x => 𝒜 (s, x)) fun x => κ₀ (s, x))]
  | succ N ih =>
    intro a ha
    obtain ⟨b, hb, h⟩ := reduce h𝒜 flat ha h₀
    obtain ⟨C, C0, hC⟩ := ih b hb
    obtain ⟨D, hD⟩ := ha.2.1.exists_bound_of_continuous ha.1.continuous
    have D0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    refine ⟨D + C, by positivity, fun s hs ħ hħ => ?_⟩
    have p := hC s hs ħ hħ
    rw [h s (one s hs) ħ hħ.1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hħ.1.le]
    have q := hD (s, 0)
    set X := ‖total ħ (fun x => 𝒜 (s, x)) fun x => κ₀ (s, x)‖
    have X0 : 0 ≤ X := norm_nonneg _
    have P : 0 ≤ ħ ^ N := pow_nonneg hħ.1.le N
    calc _ ≤ D * X + ħ * (C * (X + ħ ^ N)) := by have := hħ.1.le; gcongr
      _ = D * X + ħ * (C * X) + C * ħ ^ (N + 1) := by ring
      _ ≤ D * X + 1 * (C * X) + C * ħ ^ (N + 1) := by have := hħ.2; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg D0 (pow_nonneg hħ.1.le (N + 1))]
end morse

section family
open Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The slope in s, when x is held fixed. -/
noncomputable def slopeS (F : ℝ × V → ℝ) (p : ℝ × V) : ℝ := fderiv ℝ F p (1, 0)

omit [FiniteDimensional ℝ V] in
theorem slopeS_smooth {F : ℝ × V → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (slopeS F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [FiniteDimensional ℝ V] in
theorem slopeS_has {F : ℝ × V → ℝ} (hF : ContDiff ℝ ∞ F) (s : ℝ) (x : V) :
    HasDerivAt (fun s => F (s, x)) (slopeS F (s, x)) s := by
  have h := (hF.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  simpa [Function.comp_def, slopeS] using h

omit [FiniteDimensional ℝ V] in
theorem slopeS_amp {Ω : Set (ℝ × V)} {a : ℝ × V → ℝ} (ha : Amp Ω a) : Amp Ω (slopeS a) := by
  have t : tsupport (slopeS a) ⊆ tsupport a := by
    refine closure_minimal (fun p hp => ?_) (isClosed_tsupport _)
    by_contra q
    have : fderiv ℝ a p = 0 := image_eq_zero_of_notMem_tsupport fun q' => q (tsupport_fderiv_subset ℝ q')
    exact hp (by simp [slopeS, this])
  exact ⟨slopeS_smooth ha.1, ha.2.1.of_isClosed_subset (isClosed_tsupport _) t, t.trans ha.2.2⟩

variable [MeasurableSpace V] [BorelSpace V]

/-- How the sum changes when the action is changed. -/
theorem total_moves {Ω : Set (ℝ × V)} {𝒜 a : ℝ × V → ℝ} (h𝒜 : ContDiff ℝ ∞ 𝒜) (ha : Amp Ω a) (ħ s : ℝ) :
    HasDerivAt (fun s => total ħ (fun x => 𝒜 (s, x)) fun x => a (s, x))
      (total ħ (fun x => 𝒜 (s, x)) (fun x => slopeS a (s, x))
        + Complex.I / ħ * total ħ (fun x => 𝒜 (s, x)) fun x => a (s, x) * slopeS 𝒜 (s, x)) s := by
  have cA : Continuous fun p => arrow ħ (𝒜 p) := (arrow_cont ħ).comp h𝒜.continuous
  have hs := slopeS_amp ha
  have c1 : Continuous fun p => (slopeS a p : ℂ) * arrow ħ (𝒜 p) :=
    (Complex.continuous_ofReal.comp hs.1.continuous).mul cA
  have c2 : Continuous fun p => ((a p * slopeS 𝒜 p : ℝ) : ℂ) * arrow ħ (𝒜 p) :=
    (Complex.continuous_ofReal.comp (ha.1.continuous.mul (slopeS_smooth h𝒜).continuous)).mul cA
  have c3 : Continuous fun p => (a p : ℂ) * arrow ħ (𝒜 p) := (Complex.continuous_ofReal.comp ha.1.continuous).mul cA
  have s1 : HasCompactSupport fun p => (slopeS a p : ℂ) * arrow ħ (𝒜 p) :=
    HasCompactSupport.intro hs.2.1.isCompact fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]
  have s2 : HasCompactSupport fun p => ((a p * slopeS 𝒜 p : ℝ) : ℂ) * arrow ħ (𝒜 p) :=
    HasCompactSupport.intro ha.2.1.isCompact fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]
  have s3 : HasCompactSupport fun p => (a p : ℂ) * arrow ħ (𝒜 p) :=
    HasCompactSupport.intro ha.2.1.isCompact fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]
  have c4 := c1.add (c2.const_smul (Complex.I / ħ : ℂ))
  have s4 := s1.add (s2.smul_left (f := fun _ => (Complex.I / ħ : ℂ)))
  obtain ⟨β, b1, b2⟩ := one_bound c4 s4
  have sec : ∀ s : ℝ, Continuous fun x : V => (s, x) := fun s => by fun_prop
  have i : ∀ {Ψ : ℝ × V → ℂ}, Continuous Ψ → HasCompactSupport Ψ → ∀ s, Integrable fun x => Ψ (s, x) :=
    fun c k s => (c.comp (sec s)).integrable_of_hasCompactSupport (slice_cs k s)
  have r := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure V)) (s := univ) (x₀ := s)
    (F := fun s x => (a (s, x) : ℂ) * arrow ħ (𝒜 (s, x)))
    (F' := fun s x => (slopeS a (s, x) : ℂ) * arrow ħ (𝒜 (s, x))
      + (Complex.I / ħ) • (((a (s, x) * slopeS 𝒜 (s, x) : ℝ) : ℂ) * arrow ħ (𝒜 (s, x)))) (bound := β)
    Filter.univ_mem (.of_forall fun s => (c3.comp (sec s)).aestronglyMeasurable) (i c3 s3 s)
    (c4.comp (sec s)).aestronglyMeasurable (.of_forall fun x s _ => b2 s x) b1 (.of_forall fun x s _ => by
      have d := ((slopeS_has ha.1 s x).ofReal_comp).mul (arrow_moves ħ (fun s => 𝒜 (s, x)) _ s (slopeS_has h𝒜 s x))
      refine d.congr_deriv ?_
      simp only [smul_eq_mul]; push_cast; ring)).2
  refine r.congr_deriv ?_
  have i2 : Integrable fun x => (Complex.I / ħ : ℂ) • (((a (s, x) * slopeS 𝒜 (s, x) : ℝ) : ℂ) * arrow ħ (𝒜 (s, x))) :=
    (i c2 s2 s).smul (Complex.I / ħ : ℂ)
  rw [integral_add (i c1 s1 s) i2, integral_smul]
  rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If the slope of g starts like a square, so does the average slope, and its own slope is zero at the start. -/
theorem chord_flat {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (g1 : fderiv ℝ g 0 = 0) (g2 : fderiv ℝ (fderiv ℝ g) 0 = 0) (s : ℝ) :
    chord (fun p : ℝ × V => g p.2) (s, 0) = 0 ∧
    HasFDerivAt (fun x => chord (fun p : ℝ × V => g p.2) (s, x)) (0 : V →L[ℝ] V →L[ℝ] ℝ) 0 := by
  have sg : ContDiff ℝ ∞ fun p : ℝ × V => g p.2 := hg.comp contDiff_snd
  have e : ∀ x, slopeX (fun p : ℝ × V => g p.2) (s, x) = fderiv ℝ g x := fun x =>
    (slopeX_has sg s x).fderiv.symm
  have z : chord (fun p : ℝ × V => g p.2) (s, 0) = 0 := by rw [chord_zero, e, g1]
  refine ⟨z, ?_⟩
  have h : HasFDerivAt (fderiv ℝ g) (0 : V →L[ℝ] V →L[ℝ] ℝ) 0 := by
    rw [← g2]; exact ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff_ball.mp (h hε)
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, δ0, fun x hx => ?_⟩
  simp only [zero_add, z, sub_zero, zero_apply, g1] at hδ ⊢
  have b : ∀ r ∈ uIoc (0 : ℝ) 1, ‖slopeX (fun p : ℝ × V => g p.2) (s, r • x)‖ ≤ ε * ‖x‖ := fun r hr => by
    rw [uIoc_of_le zero_le_one] at hr
    have n : ‖r • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le]; exact mul_le_of_le_one_left (norm_nonneg _) hr.2
    rw [e]
    have m : r • x ∈ Metric.ball (0 : V) δ := by
      rw [mem_ball_zero_iff] at hx ⊢; exact n.trans_lt hx
    exact (hδ _ m).trans (by gcongr)
  simpa [chord] using intervalIntegral.norm_integral_le_of_norm_le_const b

/-- **From a parabola to any action.** Take the action q + s·g, where g starts like a cube. The sum with s = 1 and the sum
    with s = 0 have the same leading size, if the second is of order √ħ for each direction. -/
theorem same_size {q g : V → ℝ} (hq : ContDiff ℝ ∞ q) (hg : ContDiff ℝ ∞ g) (q1 : fderiv ℝ q 0 = 0)
    (g0 : g 0 = 0) (g1 : fderiv ℝ g 0 = 0) (g2 : fderiv ℝ (fderiv ℝ g) 0 = 0) {κ₀ : ℝ × V → ℝ}
    (h₀ : Amp (Free fun p : ℝ × V => q p.2 + p.1 * g p.2) κ₀) (one : ∀ s ∈ Icc (-1 : ℝ) 2, κ₀ (s, 0) = 1)
    (n : ℕ) (c : ℂ) (lim : Tendsto (fun ħ => total ħ q (fun x => κ₀ (0, x)) / (√ħ : ℂ) ^ n) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun ħ => total ħ (fun x => q x + g x) (fun x => κ₀ (1, x)) / (√ħ : ℂ) ^ n) (𝓝[>] 0) (𝓝 c) := by
  set 𝒜 : ℝ × V → ℝ := fun p => q p.2 + p.1 * g p.2 with h𝒜d
  have sg : ContDiff ℝ ∞ fun p : ℝ × V => g p.2 := hg.comp contDiff_snd
  have h𝒜 : ContDiff ℝ ∞ 𝒜 := (hq.comp contDiff_snd).add (contDiff_fst.mul sg)
  have flat : ∀ s, slopeX 𝒜 (s, 0) = 0 := fun s => by
    have d : HasFDerivAt (fun x => 𝒜 (s, x)) (fderiv ℝ q 0 + s • fderiv ℝ g 0) 0 :=
      (hq.differentiable (by simp) 0).hasFDerivAt.add ((hg.differentiable (by simp) 0).hasFDerivAt.const_mul s)
    rw [(slopeX_has h𝒜 s 0).unique d, q1, g1]; simp
  have dS : ∀ s x, slopeS 𝒜 (s, x) = g x := fun s x =>
    (slopeS_has h𝒜 s x).unique ((((hasDerivAt_id s).mul_const (g x)).const_add (q x)).congr_deriv (one_mul _))
  have one' : ∀ s ∈ Icc (0 : ℝ) 1, κ₀ (s, 0) = 1 := fun s hs => one s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the change of the window
  obtain ⟨b, hb, eb⟩ := gain h𝒜 flat (slopeS_amp h₀)
  have zb : ∀ s ∈ Icc (0 : ℝ) 1, slopeS κ₀ (s, 0) = 0 := fun s hs => by
    refine (slopeS_has h₀.1 s 0).unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Icc_mem_nhds (show -1 < s by linarith [hs.1]) (show s < 2 by linarith [hs.2])] with r hr
      using one r hr
  -- the change of the action
  set G := chord fun p : ℝ × V => g p.2
  have hG : ContDiff ℝ ∞ G := chord_smooth sg
  have hh := field_smooth h𝒜 h₀ hG
  have ha := spread_amp h₀ hh field_off
  have za : ∀ s, spread (slopeX (field 𝒜 κ₀ G) (s, 0)) = 0 := fun s => by
    have f := chord_flat hg g1 g2 s
    have u := ((undo_smooth h𝒜 h₀).comp (by fun_prop : ContDiff ℝ ∞ fun x : V => (s, x))).differentiable
      (by simp) 0
    have d := u.hasFDerivAt.clm_apply f.2
    rw [(slopeX_has hh s 0).unique d, f.1]
    simp [spread]
  obtain ⟨b', hb', eb'⟩ := gain h𝒜 flat ha
  obtain ⟨C, C0, hC⟩ := controlled h𝒜 flat h₀ one' n b hb
  obtain ⟨C', C0', hC'⟩ := controlled h𝒜 flat h₀ one' n b' hb'
  set f : ℝ → ℝ → ℂ := fun ħ s => total ħ (fun x => 𝒜 (s, x)) fun x => κ₀ (s, x) with hf
  set K : ℝ := C + C' + 1 with hK
  have K0 : 0 < K := by positivity
  have step : ∀ ħ ∈ Ioc (0 : ℝ) 1, ‖f ħ 1 - f ħ 0‖ ≤ (‖f ħ 0‖ + ħ ^ n) * (rexp (K * ħ) - 1) := by
    intro ħ hħ
    have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.1.ne'
    have der := fun s => total_moves h𝒜 h₀ ħ s
    have bd : ∀ s ∈ Ico (0 : ℝ) 1, ‖total ħ (fun x => 𝒜 (s, x)) (fun x => slopeS κ₀ (s, x))
        + Complex.I / ħ * total ħ (fun x => 𝒜 (s, x)) fun x => κ₀ (s, x) * slopeS 𝒜 (s, x)‖
        ≤ (K * ħ) * ‖f ħ s - f ħ 0‖ + (K * ħ) * (‖f ħ 0‖ + ħ ^ n) := fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
      have e1 : (fun x => κ₀ (s, x) * slopeS 𝒜 (s, x)) = fun x => κ₀ (s, x) * G (s, x) x := by
        funext x
        have := chord_eq sg s x
        simp only [g0, zero_add] at this
        rw [dS, this]
      rw [eb s (zb s hs') ħ hħ.1, e1, field_parts h𝒜 flat h₀ hG s ħ hħ.1, eb' s (za s) ħ hħ.1]
      have p1 := hC s hs' ħ hħ
      have p2 := hC' s hs' ħ hħ
      set x1 := total ħ (fun x => 𝒜 (s, x)) fun x => b (s, x)
      set x2 := total ħ (fun x => 𝒜 (s, x)) fun x => b' (s, x)
      have tri : ‖f ħ s‖ ≤ ‖f ħ s - f ħ 0‖ + ‖f ħ 0‖ := by simpa using norm_add_le (f ħ s - f ħ 0) (f ħ 0)
      have P : 0 ≤ ħ ^ n := pow_nonneg hħ.1.le n
      have e2 : Complex.I * ħ * x1 + Complex.I / ħ * (Complex.I * ħ * (Complex.I * ħ * x2))
          = Complex.I * ħ * (x1 - x2) := by
        field_simp; rw [Complex.I_sq]; ring
      rw [e2, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hħ.1.le]
      have p3 : ‖x1 - x2‖ ≤ K * (‖f ħ s‖ + ħ ^ n) := by
        refine (norm_sub_le _ _).trans ((add_le_add p1 p2).trans ?_)
        have : 0 ≤ ‖f ħ s‖ + ħ ^ n := by positivity
        rw [hK]; change C * (‖f ħ s‖ + ħ ^ n) + C' * (‖f ħ s‖ + ħ ^ n) ≤ _; nlinarith
      calc _ ≤ ħ * (K * (‖f ħ s - f ħ 0‖ + ‖f ħ 0‖ + ħ ^ n)) := by
            have := hħ.1.le; refine mul_le_mul_of_nonneg_left (p3.trans ?_) this; gcongr
        _ = _ := by ring
    have gr := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => f ħ s - f ħ 0) (a := 0) (b := 1) (δ := 0)
      (fun s _ => ((der s).sub_const _).continuousAt.continuousWithinAt)
      (fun s _ => ((der s).sub_const _).hasDerivWithinAt) (by simp) bd 1 (by simp)
    have Kh : K * ħ ≠ 0 := (mul_pos K0 hħ.1).ne'
    rw [gronwallBound_of_K_ne_0 Kh] at gr
    refine gr.trans_eq ?_
    have := hħ.1.ne'
    have := K0.ne'
    simp only [zero_mul, zero_add, sub_zero, mul_one]
    field_simp
  have small : Tendsto (fun ħ : ℝ => ‖f ħ 1 / (√ħ : ℂ) ^ n - f ħ 0 / (√ħ : ℂ) ^ n‖) (𝓝[>] 0) (𝓝 0) := by
    have m : Tendsto (fun ħ : ℝ => (‖f ħ 0 / (√ħ : ℂ) ^ n‖ + 1) * (rexp (K * ħ) - 1)) (𝓝[>] 0) (𝓝 0) := by
      have l1 : Tendsto (fun ħ : ℝ => rexp (K * ħ) - 1) (𝓝[>] 0) (𝓝 0) := by
        have c : Continuous fun ħ : ℝ => rexp (K * ħ) - 1 := by fun_prop
        simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have l2 : Tendsto (fun ħ => f ħ 0 / (√ħ : ℂ) ^ n) (𝓝[>] 0) (𝓝 c) := by simpa [hf, h𝒜d] using lim
      simpa using (l2.norm.add_const 1).mul l1
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ m
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ħ hħ
    have hr := sqrt_pos.mpr hħ.1
    have P : 0 < √ħ ^ n := pow_pos hr n
    have nn : ‖(√ħ : ℂ) ^ n‖ = √ħ ^ n := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [← sub_div, norm_div, norm_div, nn, div_le_iff₀ P]
    refine (step ħ hħ).trans ?_
    have le : ħ ^ n ≤ √ħ ^ n := by
      refine pow_le_pow_left₀ hħ.1.le ?_ n
      exact Real.le_sqrt_of_sq_le (by nlinarith [hħ.1, hħ.2])
    have E0 : 0 ≤ rexp (K * ħ) - 1 := by
      have := Real.one_le_exp (mul_pos K0 hħ.1).le; linarith
    calc _ ≤ (‖f ħ 0‖ + √ħ ^ n) * (rexp (K * ħ) - 1) := by gcongr
      _ = _ := by field_simp
  have l2 : Tendsto (fun ħ => f ħ 0 / (√ħ : ℂ) ^ n) (𝓝[>] 0) (𝓝 c) := by simpa [hf, h𝒜d] using lim
  have r := (tendsto_zero_iff_norm_tendsto_zero.mpr small).add l2
  simpa [hf, h𝒜d] using r
end family

section final
open Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- How the action bends at x: its second slope, as a matrix. -/
noncomputable def bend (A : V → ℝ) (x : V) : V →ₗ[ℝ] V where
  toFun v := (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fderiv ℝ A) x v)
  map_add' v w := by simp
  map_smul' c v := by simp

theorem bend_inner (A : V → ℝ) (x v w : V) : ⟪bend A x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ A) x v w :=
  InnerProductSpace.toDual_symm_apply

theorem bend_symm {A : V → ℝ} {x : V} (hA : ContDiffAt ℝ ∞ A x) : (bend A x).IsSymmetric := fun v w => by
  rw [bend_inner, real_inner_comm, bend_inner]; exact hA.isSymmSndFDerivAt (by simp) v w

variable [MeasurableSpace V] [BorelSpace V]

/-- **Far from every stationary history the sum is tiny**: smaller than any power of ħ. -/
theorem far_tiny {A : V → ℝ} (hA : ContDiff ℝ ∞ A) (N : ℕ) : ∀ a : V → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
    (∀ x ∈ tsupport a, fderiv ℝ A x ≠ 0) → ∃ C, 0 ≤ C ∧ ∀ ħ > 0, ‖total ħ A a‖ ≤ C * ħ ^ N := by
  induction N with
  | zero =>
    intro a ha ca _
    refine ⟨∫ x, ‖a x‖, integral_nonneg fun x => norm_nonneg _, fun ħ _ => ?_⟩
    rw [pow_zero, mul_one]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x => ?_))
    simp only
    rw [norm_mul, arrow_norm, mul_one, Complex.norm_real]
  | succ N ih =>
    intro a ha ca na
    set e := stdOrthonormalBasis ℝ V
    have hD : ContDiff ℝ ∞ (fderiv ℝ A) := hA.fderiv_right (by simp)
    set grad : V → V := fun x => ∑ i, fderiv ℝ A x (e i) • e i
    set size : V → ℝ := fun x => ∑ i, fderiv ℝ A x (e i) ^ 2
    have s1 : ContDiff ℝ ∞ grad := ContDiff.sum fun i _ => (hD.clm_apply contDiff_const).smul contDiff_const
    have s2 : ContDiff ℝ ∞ size := ContDiff.sum fun i _ => (hD.clm_apply contDiff_const).pow 2
    have ne : ∀ x ∈ tsupport a, size x ≠ 0 := fun x hx z => na x hx (by
      have q := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp z
      refine ContinuousLinearMap.coe_injective (e.toBasis.ext fun i => ?_)
      simpa using q i (Finset.mem_univ i))
    have along : ∀ x, fderiv ℝ A x (grad x) = size x := fun x => by
      simp [grad, size, pow_two]
    set h : V → V := fun x => a x • ((size x)⁻¹ • grad x)
    have hh : ContDiff ℝ ∞ h := smooth_window ha fun x hx => (s2.contDiffAt.inv (ne x hx)).smul s1.contDiffAt
    have t1 : tsupport h ⊆ tsupport a := closure_mono fun x hx z => hx (by simp [h, z])
    have ch : HasCompactSupport h := ca.of_isClosed_subset (isClosed_tsupport _) t1
    have t2 : tsupport (fun x => spread (fderiv ℝ h x)) ⊆ tsupport h := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
      by_contra q
      have : fderiv ℝ h x = 0 := image_eq_zero_of_notMem_tsupport fun q' => q (tsupport_fderiv_subset ℝ q')
      exact hx (by simp [this, spread])
    obtain ⟨C, C0, hC⟩ := ih (fun x => spread (fderiv ℝ h x)) (spread_smooth (hh.fderiv_right (by simp)))
      (ch.of_isClosed_subset (isClosed_tsupport _) t2) fun x hx => na x (t1 (t2 hx))
    refine ⟨C, C0, fun ħ hħ => ?_⟩
    have r := parts_many ħ (ne_of_gt hħ) A h (hA.of_le (by simp)) (hh.of_le (by simp)) ch
    have same : (fun x => fderiv ℝ A x (h x)) = a := funext fun x => by
      simp only [h, map_smul, along, smul_eq_mul]
      by_cases hx : x ∈ tsupport a
      · rw [inv_mul_cancel₀ (ne x hx), mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    rw [same] at r
    rw [r, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hħ)]
    calc _ ≤ ħ * (C * ħ ^ N) := mul_le_mul_of_nonneg_left (hC ħ hħ) (le_of_lt hħ)
      _ = _ := by ring

theorem total_integrable {A a : V → ℝ} (ħ : ℝ) (hA : Continuous A) (ha : Continuous a) (ca : HasCompactSupport a) :
    Integrable fun x => (a x : ℂ) * arrow ħ (A x) :=
  ((Complex.continuous_ofReal.comp ha).mul ((arrow_cont ħ).comp hA)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro ca.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])

omit [MeasurableSpace V] [BorelSpace V] in
theorem parabola_slopes (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) :
    ∃ L : V →L[ℝ] V →L[ℝ] ℝ, (∀ v w, L v w = ⟪T v, w⟫_ℝ) ∧ ContDiff ℝ ∞ (fun x => ⟪T x, x⟫_ℝ / 2) ∧
      (fderiv ℝ fun x => ⟪T x, x⟫_ℝ / 2) = L := by
  set T' : V →L[ℝ] V := LinearMap.toContinuousLinearMap T
  refine ⟨(innerSL ℝ).comp T', fun v w => rfl, ?_, ?_⟩
  · exact (T'.contDiff.inner ℝ contDiff_id).div_const 2
  · funext x
    have h := ((T'.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)).mul_const (2⁻¹ : ℝ)
    have h' : HasFDerivAt (fun x => ⟪T x, x⟫_ℝ / 2) _ x := h
    rw [h'.fderiv]
    ext v
    have sy : ⟪T v, x⟫_ℝ = ⟪T x, v⟫_ℝ := by rw [hT, real_inner_comm]
    have a1 : T' x = T x := rfl
    have a2 : T' v = T v := rfl
    simp [a1, a2, sy]
    ring

/-- Stationary phase with the stationary history at 0. -/
theorem many_phase_zero {A φ : V → ℝ} (hA : ContDiff ℝ ∞ A) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    (z : fderiv ℝ A 0 = 0) (d : (bend A 0).det ≠ 0) (only : ∀ x ∈ tsupport φ, fderiv ℝ A x = 0 → x = 0) :
    Tendsto (fun ħ => total ħ A φ / ((√ħ : ℂ) ^ Module.finrank ℝ V * arrow ħ (A 0))) (𝓝[>] 0)
      (𝓝 (φ 0 * manyModel (bend A 0) (bend_symm hA.contDiffAt))) := by
  have hT := bend_symm (hA.contDiffAt (x := 0))
  set T := bend A 0 with hTd
  set n := Module.finrank ℝ V
  obtain ⟨L, L1, L2, L3⟩ := parabola_slopes T hT
  set q : V → ℝ := fun x => ⟪T x, x⟫_ℝ / 2 with hq
  set g : V → ℝ := fun x => A x - A 0 - q x with hg
  have sg : ContDiff ℝ ∞ g := (hA.sub contDiff_const).sub L2
  have Dg : fderiv ℝ g = fun x => fderiv ℝ A x - L x := funext fun x => by
    have h1 := ((hA.differentiable (by simp) x).hasFDerivAt.sub_const (A 0)).sub
      (L2.differentiable (by simp) x).hasFDerivAt
    rw [L3] at h1; exact h1.fderiv
  have q1 : fderiv ℝ q 0 = 0 := by rw [L3]; simp
  have g0 : g 0 = 0 := by simp [hg, hq]
  have g1 : fderiv ℝ g 0 = 0 := by rw [Dg]; simp [z]
  have hD : ContDiff ℝ ∞ (fderiv ℝ A) := hA.fderiv_right (by simp)
  have g2 : fderiv ℝ (fderiv ℝ g) 0 = 0 := by
    have h1 : HasFDerivAt (fun x => fderiv ℝ A x - L x) (fderiv ℝ (fderiv ℝ A) 0 - L) 0 :=
      (hD.differentiable (by simp) 0).hasFDerivAt.sub L.hasFDerivAt
    rw [Dg, h1.fderiv]
    ext v w
    rw [sub_apply, sub_apply, L1, hTd, bend_inner]; simp
  set 𝒜 : ℝ × V → ℝ := fun p => q p.2 + p.1 * g p.2 with h𝒜d
  have h𝒜 : ContDiff ℝ ∞ 𝒜 := (L2.comp contDiff_snd).add (contDiff_fst.mul (sg.comp contDiff_snd))
  have sX : ∀ s x, slopeX 𝒜 (s, x) = L x + s • fderiv ℝ g x := fun s x => by
    have d1 := (L2.differentiable (by simp) x).hasFDerivAt
    rw [L3] at d1
    exact (slopeX_has h𝒜 s x).unique (d1.add ((sg.differentiable (by simp) x).hasFDerivAt.const_mul s))
  have flat : ∀ s, slopeX 𝒜 (s, 0) = 0 := fun s => by rw [sX, g1]; simp
  have free : ∀ s, (s, (0 : V)) ∈ Free 𝒜 := fun s => by
    have e : chord (slopeX 𝒜) (s, 0) = L := by
      rw [chord_zero]
      refine (slopeX_has (slopeX_smooth h𝒜) s 0).unique ?_
      have h : HasFDerivAt (fun x => L x + s • fderiv ℝ g x) (L + s • fderiv ℝ (fderiv ℝ g) 0) 0 :=
        L.hasFDerivAt.add (((sg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0).hasFDerivAt.const_smul s)
      have k : L + s • fderiv ℝ (fderiv ℝ g) 0 = L := by rw [g2]; ext v w; change L v w + s * 0 = L v w; ring
      rw [k] at h
      exact h.congr_of_eventuallyEq (.of_forall fun x => sX s x)
    have T1 : Function.Bijective T := (LinearMap.equivOfDetNeZero T d).bijective
    have T2 : Function.Bijective L := by
      have : (L : V → V →L[ℝ] ℝ) = (InnerProductSpace.toDual ℝ V) ∘ T := by
        funext v; ext w; simp [L1]
      rw [this]; exact (InnerProductSpace.toDual ℝ V).bijective.comp T1
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr T2.1) (LinearMap.range_eq_top.mpr T2.2), by
      rw [e]; rfl⟩
  obtain ⟨K, hK, k1, k2⟩ := exists_compact_between ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod
    (isCompact_singleton (x := (0 : V)))) (free_open h𝒜) (by rintro ⟨s, x⟩ ⟨-, rfl⟩; exact free s)
  obtain ⟨κ₀, w1, w2, w3, w4⟩ := window hK (free_open h𝒜) k2
  have h₀ : Amp (Free 𝒜) κ₀ := ⟨w1, w2, w3⟩
  have one : ∀ s ∈ Icc (-1 : ℝ) 2, κ₀ (s, 0) = 1 := fun s hs => w4 _ (interior_subset (k1 ⟨hs, rfl⟩))
  have one' : ∀ s ∈ Icc (0 : ℝ) 1, κ₀ (s, 0) = 1 := fun s hs => one s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have sl : ∀ s : ℝ, ContDiff ℝ ∞ fun x : V => (s, x) := fun s => by fun_prop
  -- the parabola
  have lim0 : Tendsto (fun ħ => total ħ q (fun x => κ₀ (0, x)) / (√ħ : ℂ) ^ n) (𝓝[>] 0) (𝓝 (manyModel T hT)) := by
    have cs : HasCompactSupport fun x => (κ₀ (0, x) : ℂ) :=
      HasCompactSupport.intro (slice_cs w2 0).isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
    have sm : ContDiff ℝ ∞ fun x => (κ₀ (0, x) : ℂ) := Complex.ofRealCLM.contDiff.comp (w1.comp (sl 0))
    have r := many_struts T hT d (cs.toSchwartzMap sm)
    simpa [one 0 (by norm_num), total] using r
  have lim1 := same_size L2 sg q1 g0 g1 g2 h₀ one n _ lim0
  -- the weight, near and far
  have hB : ContDiff ℝ ∞ fun x => q x + g x := L2.add sg
  have ta : tsupport (fun p : ℝ × V => κ₀ p * φ p.2) ⊆ tsupport κ₀ := tsupport_mul_subset_left
  have ha : Amp (Free 𝒜) fun p => κ₀ p * φ p.2 :=
    ⟨w1.mul (hφ.comp contDiff_snd), w2.mul_right, ta.trans w3⟩
  obtain ⟨b, hb, eb⟩ := reduce h𝒜 flat ha h₀
  obtain ⟨C, C0, hC⟩ := controlled h𝒜 flat h₀ one' n b hb
  have one1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have s𝒜 : (fun x => 𝒜 (1, x)) = fun x => q x + g x := by funext x; simp [h𝒜d]
  have far0 : ∀ᶠ x in 𝓝 (0 : V), κ₀ (1, x) = 1 := by
    have c : ContinuousAt (fun x : V => ((1 : ℝ), x)) 0 := by fun_prop
    filter_upwards [c.preimage_mem_nhds (isOpen_interior.mem_nhds (k1 ⟨by norm_num, rfl⟩))] with x hx
      using w4 _ (interior_subset hx)
  have hr : ContDiff ℝ ∞ fun x => (1 - κ₀ (1, x)) * φ x := (contDiff_const.sub (w1.comp (sl 1))).mul hφ
  have tr : tsupport (fun x => (1 - κ₀ (1, x)) * φ x) ⊆ tsupport φ := tsupport_mul_subset_right
  obtain ⟨D, D0, hDD⟩ := far_tiny hB (n + 1) _ hr cφ.mul_left fun x hx zx => by
    have e : fderiv ℝ (fun x => q x + g x) x = fderiv ℝ A x := by
      have : (fun x => q x + g x) = fun x => A x - A 0 := by funext x; simp [hg]
      rw [this, fderiv_sub_const]
    rw [e] at zx
    have x0 := only x (tr hx) zx
    rw [x0] at hx
    exact (notMem_tsupport_iff_eventuallyEq.mpr (by
      filter_upwards [far0] with y hy
      simp [hy])) hx
  have hn : ContDiff ℝ ∞ fun x => κ₀ (1, x) * φ x := (w1.comp (sl 1)).mul hφ
  have split : ∀ ħ, total ħ (fun x => q x + g x) φ = total ħ (fun x => q x + g x) (fun x => κ₀ (1, x) * φ x)
      + total ħ (fun x => q x + g x) fun x => (1 - κ₀ (1, x)) * φ x := fun ħ => by
    refine Eq.trans ?_ (integral_add (total_integrable ħ hB.continuous hn.continuous cφ.mul_left)
      (total_integrable ħ hB.continuous hr.continuous cφ.mul_left))
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only; push_cast; ring
  have shift : ∀ ħ, total ħ A φ = total ħ (fun x => q x + g x) φ * arrow ħ (A 0) := fun ħ => by
    unfold total
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [mul_assoc, ← arrow_add]; congr 2; simp [hg]
  have h0 : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have rest : Tendsto (fun ħ => (total ħ (fun x => q x + g x) φ
      - φ 0 * total ħ (fun x => q x + g x) fun x => κ₀ (1, x)) / (√ħ : ℂ) ^ n) (𝓝[>] 0) (𝓝 0) := by
    have m : Tendsto (fun ħ : ℝ => ħ * (C * (‖total ħ (fun x => q x + g x) (fun x => κ₀ (1, x)) / (√ħ : ℂ) ^ n‖ + 1) + D))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using h0.mul (((lim1.norm.add_const 1).const_mul C).add_const D)
    refine squeeze_zero_norm' ?_ m
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ħ hħ
    have hr := sqrt_pos.mpr hħ.1
    have P : 0 < √ħ ^ n := pow_pos hr n
    have nn : ‖(√ħ : ℂ) ^ n‖ = √ħ ^ n := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have le : ħ ^ n ≤ √ħ ^ n :=
      pow_le_pow_left₀ hħ.1.le (Real.le_sqrt_of_sq_le (by nlinarith [hħ.1, hħ.2])) n
    have e1 := eb 1 (one' 1 one1) ħ hħ.1
    have e2 := hC 1 one1 ħ hħ
    have e3 := hDD ħ hħ.1
    simp only [s𝒜, one' 1 one1, one_mul] at e1 e2
    rw [norm_div, norm_div, nn, div_le_iff₀ P, split, e1, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hħ.1.le]
    have := hħ.1.le
    calc _ ≤ ħ * (C * (‖total ħ (fun x => q x + g x) fun x => κ₀ (1, x)‖ + √ħ ^ n)) + D * (ħ * √ħ ^ n) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) this) (e3.trans ?_)
          rw [pow_succ, mul_comm (ħ ^ n)]; gcongr
      _ = _ := by field_simp
  have fin := rest.add (lim1.const_mul (φ 0 : ℂ))
  rw [zero_add] at fin
  refine fin.congr fun ħ => ?_
  rw [shift, mul_div_mul_right _ _ (arrow_ne _ _)]
  ring
omit [MeasurableSpace V] [BorelSpace V] in
theorem manyModel_same {T T' : V →ₗ[ℝ] V} (h : T = T') (hT : T.IsSymmetric) (hT' : T'.IsSymmetric) :
    manyModel T hT = manyModel T' hT' := by subst h; rfl

/-- **Stationary phase for many struts.** Any smooth action A of any number of lengths, on an open set U. The weight φ is
    smooth and lives on a closed and bounded part of U. If x₀ is the only stationary history there, and A is flat at x₀ in
    no direction, the sum over all histories is √ħ for each direction, times φ(x₀), times a fixed number, times the arrow
    of the stationary history, to leading order. -/
theorem many_phase {A φ : V → ℝ} {U : Set V} {x₀ : V} (hU : IsOpen U) (h0 : x₀ ∈ U) (hs : tsupport φ ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (z : fderiv ℝ A x₀ = 0)
    (d : (bend A x₀).det ≠ 0) (only : ∀ x ∈ tsupport φ, fderiv ℝ A x = 0 → x = x₀) :
    Tendsto (fun ħ => total ħ A φ / ((√ħ : ℂ) ^ Module.finrank ℝ V * arrow ħ (A x₀))) (𝓝[>] 0)
      (𝓝 (φ x₀ * manyModel (bend A x₀) (bend_symm (hA.contDiffAt (hU.mem_nhds h0))))) := by
  have hKc : IsCompact (tsupport φ ∪ {x₀}) := cφ.isCompact.union isCompact_singleton
  obtain ⟨M, hM, m1, m2⟩ := exists_compact_between hKc hU (union_subset hs (singleton_subset_iff.mpr h0))
  obtain ⟨κ, k1, k2, k3, k4⟩ := window hM hU m2
  set B : V → ℝ := fun x => κ x • A x with hBd
  have hB : ContDiff ℝ ∞ B := smooth_window k1 fun x hx => hA.contDiffAt (hU.mem_nhds (k3 hx))
  have near : ∀ x ∈ tsupport φ ∪ {x₀}, B =ᶠ[𝓝 x] A := fun x hx => by
    filter_upwards [isOpen_interior.mem_nhds (m1 hx)] with y hy
    simp [hBd, k4 y (interior_subset hy)]
  have nx := near x₀ (Or.inr rfl)
  -- move x₀ to zero
  set B' : V → ℝ := fun x => B (x + x₀) with hB'
  have mv : ContDiff ℝ ∞ fun x : V => x + x₀ := by fun_prop
  have hB'' : ContDiff ℝ ∞ B' := hB.comp mv
  have D1 : ∀ x, fderiv ℝ B' x = fderiv ℝ B (x + x₀) := fun x => fderiv_comp_add_right x₀
  have bB : bend B' 0 = bend A x₀ := by
    have e : fderiv ℝ (fderiv ℝ B') 0 = fderiv ℝ (fderiv ℝ A) x₀ := by
      have : fderiv ℝ B' = fun x => fderiv ℝ B (x + x₀) := funext D1
      rw [this, fderiv_comp_add_right (f := fderiv ℝ B) x₀, zero_add]
      exact nx.fderiv.fderiv_eq
    ext v; simp [bend, e]
  have tφ : ∀ x ∈ tsupport (fun x => φ (x + x₀)), x + x₀ ∈ tsupport φ := fun x hx =>
    tsupport_comp_subset_preimage φ (f := fun x => x + x₀) mv.continuous hx
  have r := many_phase_zero (A := B') (φ := fun x => φ (x + x₀)) hB'' (hφ.comp mv)
    (cφ.comp_homeomorph (Homeomorph.addRight x₀)) (by rw [D1, zero_add, nx.fderiv_eq, z]) (by rw [bB]; exact d)
    fun x hx zx => by
      have t := tφ x hx
      rw [D1, (near _ (Or.inl t)).fderiv_eq] at zx
      simpa using only _ t zx
  simp only [zero_add] at r
  rw [manyModel_same bB _ (bend_symm (hA.contDiffAt (hU.mem_nhds h0)))] at r
  refine r.congr fun ħ => ?_
  have e1 : B' 0 = A x₀ := by simp only [hB', zero_add]; exact nx.self_of_nhds
  have e2 : total ħ B' (fun x => φ (x + x₀)) = total ħ A φ := by
    unfold total
    rw [integral_add_right_eq_self (μ := (volume : Measure V)) (fun x => (φ x : ℂ) * arrow ħ (B x)) x₀]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    by_cases hx : x ∈ tsupport φ
    · rw [(near x (Or.inl hx)).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [e1, e2]

/-- **The size.** To leading order the sum has length √ħⁿ · |φ(x₀)| · √((2π)ⁿ/|det|), with det taken of the second slopes
    of A at x₀. -/
theorem many_size {A φ : V → ℝ} {U : Set V} {x₀ : V} (hU : IsOpen U) (h0 : x₀ ∈ U) (hs : tsupport φ ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (z : fderiv ℝ A x₀ = 0)
    (d : (bend A x₀).det ≠ 0) (only : ∀ x ∈ tsupport φ, fderiv ℝ A x = 0 → x = x₀) :
    Tendsto (fun ħ => ‖∫ x, (φ x : ℂ) * arrow ħ (A x)‖ / √ħ ^ Module.finrank ℝ V) (𝓝[>] 0)
      (𝓝 (|φ x₀| * √((2 * π) ^ Module.finrank ℝ V / |(bend A x₀).det|))) := by
  have r := (many_phase hU h0 hs hA hφ cφ z d only).norm
  rw [norm_mul, manyModel_norm _ _ d, Complex.norm_real, Real.norm_eq_abs] at r
  refine r.congr fun ħ => ?_
  rw [norm_div, norm_mul, arrow_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
  rfl

/-- The total is not zero once ħ is small, so averages make sense. -/
theorem many_total_ne {A φ : V → ℝ} {U : Set V} {x₀ : V} (hU : IsOpen U) (h0 : x₀ ∈ U) (hs : tsupport φ ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (z : fderiv ℝ A x₀ = 0)
    (d : (bend A x₀).det ≠ 0) (only : ∀ x ∈ tsupport φ, fderiv ℝ A x = 0 → x = x₀) (w : φ x₀ ≠ 0) :
    ∀ᶠ ħ in 𝓝[>] 0, ∫ x, (φ x : ℂ) * arrow ħ (A x) ≠ 0 :=
  total_ne (many_phase hU h0 hs hA hφ cφ z d only) (mul_ne_zero (by exact_mod_cast w) (manyModel_ne _ _ d))

/-- **The average settles, for many struts.** Divide by the total, and the average of any smooth quantity f tends to its
    value at the stationary history. -/
theorem many_average_settles {A φ f : V → ℝ} {U : Set V} {x₀ : V} (hU : IsOpen U) (h0 : x₀ ∈ U) (hs : tsupport φ ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (z : fderiv ℝ A x₀ = 0)
    (d : (bend A x₀).det ≠ 0) (only : ∀ x ∈ tsupport φ, fderiv ℝ A x = 0 → x = x₀) (w : φ x₀ ≠ 0)
    (hf : ContDiffOn ℝ ∞ f U) :
    Tendsto (fun ħ => (∫ x, ((f x * φ x : ℝ) : ℂ) * arrow ħ (A x)) / ∫ x, (φ x : ℂ) * arrow ħ (A x)) (𝓝[>] 0)
      (𝓝 (f x₀)) := by
  have sm : ContDiff ℝ ∞ fun x => f x * φ x := by
    simpa [mul_comm] using smooth_window hφ fun x hx => hf.contDiffAt (hU.mem_nhds (hs hx))
  have t : tsupport (fun x => f x * φ x) ⊆ tsupport φ := tsupport_mul_subset_right
  have wc : (φ x₀ : ℂ) ≠ 0 := by exact_mod_cast w
  have hm := manyModel_ne _ (bend_symm (hA.contDiffAt (hU.mem_nhds h0))) d
  have r := ratio_settles (many_phase hU h0 (t.trans hs) hA sm cφ.mul_left z d fun x hx => only x (t hx))
    (many_phase hU h0 hs hA hφ cφ z d only) (mul_ne_zero wc hm)
  rw [mul_div_mul_right _ _ hm] at r
  push_cast at r
  rw [mul_div_assoc, div_self wc, mul_one] at r
  simpa only [total, Complex.ofReal_mul] using r

/-- **The law holds on average, for every strut at once.** In any direction v, the average slope of the action tends to zero:
    stationary action, from adding up histories. -/
theorem many_average_law {A φ : V → ℝ} {U : Set V} {x₀ : V} (hU : IsOpen U) (h0 : x₀ ∈ U) (hs : tsupport φ ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (z : fderiv ℝ A x₀ = 0)
    (d : (bend A x₀).det ≠ 0) (only : ∀ x ∈ tsupport φ, fderiv ℝ A x = 0 → x = x₀) (w : φ x₀ ≠ 0) (v : V) :
    Tendsto (fun ħ => (∫ x, ((fderiv ℝ A x v * φ x : ℝ) : ℂ) * arrow ħ (A x)) / ∫ x, (φ x : ℂ) * arrow ħ (A x))
      (𝓝[>] 0) (𝓝 0) := by
  have h := many_average_settles (f := fun x => fderiv ℝ A x v) hU h0 hs hA hφ cφ z d only w
    ((hA.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  simpa [z] using h

/-- **Histories with no stationary action fade, for many struts.** A sum whose action B is stationary nowhere that its
    weight χ lives, divided by a sum that holds a stationary history, goes to zero with ħ. -/
theorem many_others_fade {A φ B χ : V → ℝ} {U : Set V} {x₀ : V} (hU : IsOpen U) (h0 : x₀ ∈ U) (hs : tsupport φ ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (z : fderiv ℝ A x₀ = 0)
    (d : (bend A x₀).det ≠ 0) (only : ∀ x ∈ tsupport φ, fderiv ℝ A x = 0 → x = x₀) (w : φ x₀ ≠ 0)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ)
    (slope : ∀ x ∈ tsupport χ, fderiv ℝ B x ≠ 0) :
    Tendsto (fun ħ => (∫ x, (χ x : ℂ) * arrow ħ (B x)) / ∫ x, (φ x : ℂ) * arrow ħ (A x)) (𝓝[>] 0) (𝓝 0) := by
  set n := Module.finrank ℝ V
  obtain ⟨C, C0, hC⟩ := far_tiny hB (n + 1) χ hχ cχ slope
  have h : Tendsto (fun ħ => total ħ B χ / ((√ħ : ℂ) ^ n * arrow ħ (A x₀))) (𝓝[>] 0) (𝓝 0) := by
    have m : Tendsto (fun ħ : ℝ => C * ħ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0)).const_mul C
    refine squeeze_zero_norm' ?_ m
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ħ hħ
    have hr := sqrt_pos.mpr hħ.1
    have le : ħ ^ n ≤ √ħ ^ n :=
      pow_le_pow_left₀ hħ.1.le (Real.le_sqrt_of_sq_le (by nlinarith [hħ.1, hħ.2])) n
    rw [norm_div, norm_mul, arrow_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_le_iff₀ (pow_pos hr n)]
    refine (hC ħ hħ.1).trans ?_
    have := hħ.1.le
    rw [pow_succ, mul_comm (ħ ^ n), ← mul_assoc]; gcongr
  simpa [total] using ratio_settles h (many_phase hU h0 hs hA hφ cφ z d only)
    (mul_ne_zero (by exact_mod_cast w) (manyModel_ne _ _ d))
end final

end Histories.StationaryCounts

end QTS

/-
  QTS · Why extra species must appear
  Massless particles on a lattice come in pairs of opposite hand.
  Section §109 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.HeavyPairs

open Real

namespace QTS

/-! ## §109 Why extra species must appear

The phase θ of a wave on a truss repeats. This forces massless particles to come in pairs of
opposite hand.

* On a line, any continuous energy that repeats has as many right-movers as left-movers
  (`right_movers_eq_left_movers`). Any rule whose weights can be added up is of this kind
  (`rule_movers_balance`).
* In three dimensions the same holds for every smooth rule with two bands, however it mixes the
  axes (`two_band_no_go`, `reachRule_no_go`). Here the hand is the sign of a determinant.
* Each way out gives something up. Long reach: `slac_one_species`. Wilson's term mixes the hands:
  `wilson_way_out`. A hand that depends on the phase: `modified_hand_way_out`.

**Scope.** The massless points must be simple: nonzero slope, or nonzero determinant. In three
dimensions the rule must have exactly two bands and continuous second slopes. -/

namespace HandsCancel
open Filter Topology

section OneLine

/-- Just to the right of a crossing the energy has the sign of the slope. Just to the left it has
the opposite sign. -/
theorem sign_near_crossing {E : ℝ → ℝ} {z : ℝ} (h0 : E z = 0) (hd : deriv E z ≠ 0) :
    (∀ᶠ x in 𝓝[>] z, SignType.sign (E x) = SignType.sign (deriv E z)) ∧
      ∀ᶠ x in 𝓝[<] z, SignType.sign (E x) = -SignType.sign (deriv E z) := by
  have sl := hasDerivAt_iff_tendsto_slope.mp (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  have ev : ∀ᶠ x in 𝓝[≠] z, SignType.sign (slope E z x) = SignType.sign (deriv E z) := by
    rcases lt_or_gt_of_ne hd with h | h
    · filter_upwards [sl.eventually (gt_mem_nhds h)] with x hx
      rw [sign_neg hx, sign_neg h]
    · filter_upwards [sl.eventually (lt_mem_nhds h)] with x hx
      rw [sign_pos hx, sign_pos h]
  have key : ∀ x, x ≠ z → E x = slope E z x * (x - z) := by
    intro x hx
    rw [slope_def_field, h0, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  constructor
  · filter_upwards [ev.filter_mono (nhdsWithin_mono z fun x hx => ne_of_gt hx),
      self_mem_nhdsWithin] with x hx hz
    have hz' : z < x := hz
    rw [key x hz'.ne', sign_mul, hx, sign_pos (sub_pos.mpr hz'), mul_one]
  · filter_upwards [ev.filter_mono (nhdsWithin_mono z fun x hx => ne_of_lt hx),
      self_mem_nhdsWithin] with x hx hz
    have hz' : x < z := hz
    rw [key x hz'.ne, sign_mul, hx, sign_neg (sub_neg.mpr hz')]
    simp

/-- A continuous energy that never vanishes keeps its sign. -/
theorem same_sign {E : ℝ → ℝ} (cont : Continuous E) {a b : ℝ} (hab : a ≤ b)
    (nz : ∀ x ∈ Set.Icc a b, E x ≠ 0) : SignType.sign (E a) = SignType.sign (E b) := by
  rcases lt_or_gt_of_ne (nz a ⟨le_rfl, hab⟩) with ha | ha <;>
    rcases lt_or_gt_of_ne (nz b ⟨hab, le_rfl⟩) with hb | hb
  · rw [sign_neg ha, sign_neg hb]
  · obtain ⟨x, hx, h0⟩ := intermediate_value_Icc hab cont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (E a) (E b) from ⟨ha.le, hb.le⟩)
    exact absurd h0 (nz x hx)
  · obtain ⟨x, hx, h0⟩ := intermediate_value_Icc' hab cont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (E b) (E a) from ⟨hb.le, ha.le⟩)
    exact absurd h0 (nz x hx)
  · rw [sign_pos ha, sign_pos hb]

/-- On any stretch, upward crossings minus downward crossings is fixed by the signs at the two
ends. -/
theorem crossing_sum {E : ℝ → ℝ} (cont : Continuous E) {a : ℝ} (ha : E a ≠ 0) (Z : Finset ℝ) :
    ∀ b, a ≤ b → E b ≠ 0 → (∀ x, x ∈ Z ↔ x ∈ Set.Ioo a b ∧ E x = 0) →
      (∀ x ∈ Z, deriv E x ≠ 0) →
      2 * ∑ x ∈ Z, (SignType.sign (deriv E x) : ℤ) =
        (SignType.sign (E b) : ℤ) - (SignType.sign (E a) : ℤ) := by
  induction Z using Finset.induction_on_max with
  | empty =>
    intro b hab hb hZ _
    have : SignType.sign (E a) = SignType.sign (E b) := by
      refine same_sign cont hab fun x hx h0 => ?_
      have h1 : x ≠ a := by rintro rfl; exact ha h0
      have h2 : x ≠ b := by rintro rfl; exact hb h0
      simpa using (hZ x).mpr ⟨⟨lt_of_le_of_ne hx.1 h1.symm, lt_of_le_of_ne hx.2 h2⟩, h0⟩
    simp [this]
  | insert z s hs ih =>
    intro b hab hb hZ hd
    have hz := (hZ z).mp (Finset.mem_insert_self z s)
    have dz := hd z (Finset.mem_insert_self z s)
    obtain ⟨R, L⟩ := sign_near_crossing hz.2 dz
    have evs : ∀ᶠ x in 𝓝[<] z, ∀ w ∈ s, w < x :=
      (Finset.eventually_all s).mpr fun w hw =>
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (hs w hw))
    have eva : ∀ᶠ x in 𝓝[<] z, a < x :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds hz.1.1)
    obtain ⟨c, hcL, hcs, hca, hcz⟩ := (L.and (evs.and (eva.and self_mem_nhdsWithin))).exists
    have hcz' : c < z := hcz
    have evb : ∀ᶠ x in 𝓝[>] z, x < b :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hz.1.2)
    obtain ⟨d, hdR, hdb, hdz⟩ := (R.and (evb.and self_mem_nhdsWithin)).exists
    have hdz' : z < d := hdz
    have zn : z ∉ s := fun h => (hs z h).false
    have hc0 : E c ≠ 0 := by
      intro h
      rw [h, _root_.sign_zero] at hcL
      have := (sign_ne_zero (a := deriv E z)).mpr dz
      revert hcL this
      cases SignType.sign (deriv E z) <;> decide
    have h1 := ih c hca.le hc0 (fun x => by
      constructor
      · intro hx
        have := (hZ x).mp (Finset.mem_insert_of_mem hx)
        exact ⟨⟨this.1.1, hcs x hx⟩, this.2⟩
      · rintro ⟨hx, h0⟩
        have := (hZ x).mpr ⟨⟨hx.1, hx.2.trans (hcz'.trans hz.1.2)⟩, h0⟩
        rcases Finset.mem_insert.mp this with h | h
        · subst h; exact absurd hx.2 hcz'.not_gt
        · exact h) fun x hx => hd x (Finset.mem_insert_of_mem hx)
    have h2 : SignType.sign (E d) = SignType.sign (E b) := by
      refine same_sign cont hdb.le fun x hx h0 => ?_
      have hxb : x ≠ b := by rintro rfl; exact hb h0
      have := (hZ x).mpr ⟨⟨hz.1.1.trans (hdz'.trans_le hx.1), lt_of_le_of_ne hx.2 hxb⟩, h0⟩
      have zx : z < x := hdz'.trans_le hx.1
      rcases Finset.mem_insert.mp this with h | h
      · exact zx.ne' h
      · exact (hs x h).not_gt zx
    rw [Finset.sum_insert zn, mul_add, h1, hcL, ← h2, hdR]
    cases SignType.sign (deriv E z) <;> simp <;> ring

/-- Massless particles that are crossed with nonzero slope cannot pile up: there are finitely many
in a period. -/
theorem finitely_many_species {E : ℝ → ℝ} (cont : Continuous E)
    (simple : ∀ k, E k = 0 → deriv E k ≠ 0) (a b : ℝ) :
    {k | k ∈ Set.Ico a b ∧ E k = 0}.Finite := by
  by_contra inf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact inf
    (isCompact_Icc (a := a) (b := b)) fun k hk => Set.Ico_subset_Icc_self hk.1
  have fr := accPt_iff_frequently_nhdsNE.mp hx
  have h0 : E x = 0 := by
    by_contra h
    have : ∀ᶠ y in 𝓝[≠] x, E y ≠ 0 :=
      (cont.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds
    obtain ⟨y, hy, hy'⟩ := (fr.and_eventually this).exists
    exact hy' hy.2
  have hd := (differentiableAt_of_deriv_ne_zero (simple x h0)).hasDerivAt
  obtain ⟨y, hy, hy'⟩ := (fr.and_eventually (hd.eventually_ne (c := 0) (simple x h0))).exists
  exact hy' hy.2

/-- **No lone mover.** In one period of a continuous energy that repeats, the signs of the slopes at
the massless points add up to zero. -/
theorem slope_signs_cancel {E : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (cont : Continuous E)
    (per : Function.Periodic E T) (a : ℝ) (Z : Finset ℝ)
    (hZ : ∀ k, k ∈ Z ↔ k ∈ Set.Ico a (a + T) ∧ E k = 0) (simple : ∀ k ∈ Z, deriv E k ≠ 0) :
    ∑ k ∈ Z, (SignType.sign (deriv E k) : ℤ) = 0 := by
  have evs : ∀ᶠ x in 𝓝[<] (a + T), ∀ w ∈ Z, w < x :=
    (Finset.eventually_all Z).mpr fun w hw =>
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds ((hZ w).mp hw).1.2)
  have eva : ∀ᶠ x in 𝓝[<] (a + T), a < x :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (by linarith))
  obtain ⟨c, hcs, hca, hc⟩ := (evs.and (eva.and self_mem_nhdsWithin)).exists
  have hc' : c < a + T := hc
  have nz : ∀ x, c ≤ x → x < a + T → E x ≠ 0 := fun x h1 h2 h0 =>
    (hcs x ((hZ x).mpr ⟨⟨hca.le.trans h1, h2⟩, h0⟩)).not_ge h1
  have e : E (c - T) = E c := by rw [← per (c - T), sub_add_cancel]
  have h0 : E c ≠ 0 := nz c le_rfl hc'
  have := crossing_sum cont (a := c - T) (by rwa [e]) Z c (by linarith) h0 (fun k => by
    rw [hZ k]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith [h1.1], hcs k ((hZ k).mpr ⟨h1, h2⟩)⟩, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h1.2.trans hc'⟩, h2⟩
      by_contra h
      refine nz (k + T) (by linarith [h1.1]) (by linarith [not_le.mp h]) ?_
      rw [per k, h2]) simple
  rw [e, sub_self] at this
  omega

/-- The sum of signs is the number of right-movers minus the number of left-movers. -/
theorem sum_sign_eq {α : Type*} (Z : Finset α) (v : α → ℝ) :
    ∑ k ∈ Z, (SignType.sign (v k) : ℤ) =
      ((Z.filter fun k => 0 < v k).card : ℤ) - ((Z.filter fun k => v k < 0).card : ℤ) := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy (v k) 0 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

/-- **Right-movers equal left-movers.** Let the energy E of a one-handed particle be continuous and
repeat with period T, and let it cross zero with nonzero slope. In every period there are as many
right-movers (slope up) as left-movers (slope down). -/
theorem right_movers_eq_left_movers {E : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (cont : Continuous E)
    (per : Function.Periodic E T) (simple : ∀ k, E k = 0 → deriv E k ≠ 0) (a : ℝ) :
    {k | k ∈ Set.Ico a (a + T) ∧ E k = 0 ∧ 0 < deriv E k}.ncard =
      {k | k ∈ Set.Ico a (a + T) ∧ E k = 0 ∧ deriv E k < 0}.ncard := by
  classical
  have fin := finitely_many_species cont simple a (a + T)
  have h := slope_signs_cancel hT cont per a fin.toFinset (fun k => by simp)
    fun k hk => simple k ((fin.mem_toFinset.mp hk).2)
  rw [sum_sign_eq] at h
  have e1 : {k | k ∈ Set.Ico a (a + T) ∧ E k = 0 ∧ 0 < deriv E k} =
      ↑(fin.toFinset.filter fun k => 0 < deriv E k) := by ext k; simp [and_assoc]
  have e2 : {k | k ∈ Set.Ico a (a + T) ∧ E k = 0 ∧ deriv E k < 0} =
      ↑(fin.toFinset.filter fun k => deriv E k < 0) := by ext k; simp [and_assoc]
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  omega

/-- One right-mover forces a left-mover, and one left-mover forces a right-mover. -/
theorem opposite_partner {E : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (cont : Continuous E)
    (per : Function.Periodic E T) (simple : ∀ k, E k = 0 → deriv E k ≠ 0) {k₀ : ℝ}
    (h0 : E k₀ = 0) :
    ∃ k ∈ Set.Ioo k₀ (k₀ + T), E k = 0 ∧ deriv E k * deriv E k₀ < 0 := by
  have fin := finitely_many_species cont simple k₀ (k₀ + T)
  have h := slope_signs_cancel hT cont per k₀ fin.toFinset (fun k => by simp)
    fun k hk => simple k ((fin.mem_toFinset.mp hk).2)
  by_contra no
  push Not at no
  have mem : k₀ ∈ fin.toFinset := by simp [h0, hT]
  have same : ∀ k ∈ fin.toFinset,
      SignType.sign (deriv E k) = SignType.sign (deriv E k₀) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := fin.mem_toFinset.mp hk
    rcases eq_or_lt_of_le hk1.1 with e | l
    · rw [e]
    · have p := lt_of_le_of_ne (no k ⟨l, hk1.2⟩ hk2)
        (mul_ne_zero (simple k hk2) (simple k₀ h0)).symm
      rcases mul_pos_iff.mp p with q | q
      · rw [sign_pos q.1, sign_pos q.2]
      · rw [sign_neg q.1, sign_neg q.2]
  rw [Finset.sum_congr rfl fun k hk => by rw [same k hk], Finset.sum_const, nsmul_eq_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · have := Finset.card_pos.mpr ⟨k₀, mem⟩
    omega
  · have := (sign_ne_zero (a := deriv E k₀)).mpr (simple k₀ h0)
    revert h this
    cases SignType.sign (deriv E k₀) <;> decide

/-- One particle crossed with nonzero slope forces a second massless point, whatever the slopes of
the others are. This contains `second_species` of §74. -/
theorem another_species {E : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (cont : Continuous E)
    (per : Function.Periodic E T) {k₀ : ℝ} (h0 : E k₀ = 0) (hd : deriv E k₀ ≠ 0) :
    ∃ k ∈ Set.Ioo k₀ (k₀ + T), E k = 0 := by
  obtain ⟨R, L⟩ := sign_near_crossing h0 hd
  obtain ⟨c, hcL, hc1, hc2⟩ := (L.and ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (lt_mem_nhds (show k₀ - T / 2 < k₀ by linarith))).and self_mem_nhdsWithin)).exists
  obtain ⟨d, hdR, hd1, hd2⟩ := (R.and ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (gt_mem_nhds (show k₀ < k₀ + T / 2 by linarith))).and self_mem_nhdsWithin)).exists
  have hc2' : c < k₀ := hc2
  have hd2' : k₀ < d := hd2
  by_contra no
  push Not at no
  have := same_sign cont (show d ≤ c + T by linarith) fun x hx =>
    no x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [per c, hcL, hdR] at this
  have nz := (sign_ne_zero (a := deriv E k₀)).mpr hd
  revert this nz
  cases SignType.sign (deriv E k₀) <;> decide

end OneLine

section Rules

/-- A rule on a line of struts: node j receives the amplitude of node j + n with weight w n. -/
noncomputable def lineHop (w : ℤ → ℂ) (ψ : ℤ → ℂ) (j : ℤ) : ℂ := ∑' n, w n * ψ (j + n)

/-- A wave with phase θ per strut. -/
noncomputable def lineWave (θ : ℝ) (j : ℤ) : ℂ := Complex.exp (j * θ * Complex.I)

/-- What the rule multiplies a wave by. -/
noncomputable def ruleFactor (w : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑' n : ℤ, w n * Complex.exp (n * θ * Complex.I)

/-- The energy of a wave of wave number k, when the struts have length a. -/
noncomputable def ruleEnergy (w : ℤ → ℂ) (a k : ℝ) : ℝ := (ruleFactor w (k * a)).re

/-- The rule turns a wave into the same wave times a number. -/
theorem lineHop_wave (w : ℤ → ℂ) (θ : ℝ) (j : ℤ) :
    lineHop w (lineWave θ) j = ruleFactor w θ * lineWave θ j := by
  rw [lineHop, ruleFactor, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [lineWave, lineWave, mul_assoc (w n), ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- If the weight back is the conjugate of the weight forward, the number is real: it is an
energy. -/
theorem ruleFactor_real (w : ℤ → ℂ) (herm : ∀ n, w (-n) = (starRingEnd ℂ) (w n)) (a k : ℝ) :
    ruleFactor w (k * a) = (ruleEnergy w a k : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  rw [ruleFactor, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Equiv.neg_apply, herm, map_mul, Complex.conj_conj, ← Complex.exp_conj]
  congr 2
  simp

theorem norm_wave_term (w : ℤ → ℂ) (n : ℤ) (θ : ℝ) :
    ‖w n * Complex.exp (n * θ * Complex.I)‖ = ‖w n‖ := by
  rw [norm_mul, show ((n : ℂ) * θ * Complex.I) = ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Weights that can be added up give a continuous energy. -/
theorem ruleEnergy_continuous (w : ℤ → ℂ) (sum : Summable fun n => ‖w n‖) (a : ℝ) :
    Continuous (ruleEnergy w a) := by
  refine Complex.continuous_re.comp (continuous_tsum (fun n => by fun_prop) sum fun n k => ?_)
  exact (norm_wave_term w n _).le

/-- The energy repeats when the wave number grows by 2π/a. -/
theorem ruleEnergy_periodic (w : ℤ → ℂ) {a : ℝ} (ha : 0 < a) :
    Function.Periodic (ruleEnergy w a) (2 * π / a) := by
  intro k
  refine congrArg Complex.re (tsum_congr fun n => ?_)
  have e : (n : ℂ) * (((k + 2 * π / a) * a : ℝ) : ℂ) * Complex.I =
      n * ((k * a : ℝ) : ℂ) * Complex.I + n * (2 * π * Complex.I) := by
    rw [show (k + 2 * π / a) * a = k * a + 2 * π by field_simp]
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- If even n times the weights can be added up, the energy has a continuous slope. -/
theorem ruleEnergy_contDiff (w : ℤ → ℂ) (sum : Summable fun n : ℤ => |(n : ℝ)| * ‖w n‖) (a : ℝ) :
    ContDiff ℝ 1 (ruleEnergy w a) := by
  have s0 : Summable fun n => ‖w n‖ := by
    refine Summable.of_norm_bounded_eventually sum ?_
    have : ({0} : Set ℤ)ᶜ ∈ (cofinite : Filter ℤ) := (Set.finite_singleton 0).compl_mem_cofinite
    filter_upwards [this] with n hn
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [norm_norm]
    nlinarith [norm_nonneg (w n)]
  have slope_term : ∀ (n : ℤ) (θ : ℝ),
      ‖w n * (Complex.exp (n * θ * Complex.I) * (n * Complex.I))‖ = |(n : ℝ)| * ‖w n‖ := by
    intro n θ
    rw [← mul_assoc, norm_mul, norm_wave_term, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_intCast, mul_comm]
  have der : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => ruleFactor w θ)
      (∑' n : ℤ, w n * (Complex.exp (n * θ * Complex.I) * (n * Complex.I))) θ := by
    intro θ
    have s1 : Summable fun n : ℤ => w n * Complex.exp (n * ((0 : ℝ) : ℂ) * Complex.I) :=
      .of_norm (by simpa only [norm_wave_term] using s0)
    refine hasDerivAt_tsum (g := fun (n : ℤ) (θ : ℝ) => w n * Complex.exp (n * θ * Complex.I))
      (g' := fun (n : ℤ) (θ : ℝ) => w n * (Complex.exp (n * θ * Complex.I) * (n * Complex.I)))
      (y₀ := (0 : ℝ)) sum (fun n θ => ?_) (fun n θ => ?_) s1 θ
    · have : HasDerivAt (fun θ : ℝ => (n : ℂ) * θ * Complex.I) (n * Complex.I) θ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (n : ℂ)).mul_const Complex.I
      exact this.cexp.const_mul (w n)
    · exact (slope_term n θ).le
  have der2 : ∀ k : ℝ, HasDerivAt (ruleEnergy w a)
      ((∑' n : ℤ, w n * (Complex.exp (n * (k * a : ℝ) * Complex.I) * (n * Complex.I))).re * a)
      k := by
    intro k
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (k * a) (der (k * a))
    have h2 := HasDerivAt.comp k h1 (hasDerivAt_mul_const a)
    exact h2
  rw [contDiff_one_iff_deriv]
  refine ⟨fun k => (der2 k).differentiableAt, ?_⟩
  rw [funext fun k => (der2 k).deriv]
  have ct : ∀ n : ℤ, Continuous fun θ : ℝ =>
      w n * (Complex.exp (n * θ * Complex.I) * (n * Complex.I)) := fun n =>
    continuous_const.mul ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul continuous_const)
  have cts : Continuous fun θ : ℝ =>
      ∑' n : ℤ, w n * (Complex.exp (n * θ * Complex.I) * (n * Complex.I)) :=
    continuous_tsum ct sum fun n θ => (slope_term n θ).le
  exact (Complex.continuous_re.comp (cts.comp (continuous_mul_const a))).mul_const a

/-- **No rule with summable weights has a lone mover.** On a line of struts of length a, any rule
whose weights can be added up has as many right-movers as left-movers. -/
theorem rule_movers_balance (w : ℤ → ℂ) (sum : Summable fun n => ‖w n‖) {a : ℝ} (ha : 0 < a)
    (simple : ∀ k, ruleEnergy w a k = 0 → deriv (ruleEnergy w a) k ≠ 0) (b : ℝ) :
    {k | k ∈ Set.Ico b (b + 2 * π / a) ∧ ruleEnergy w a k = 0 ∧
        0 < deriv (ruleEnergy w a) k}.ncard =
      {k | k ∈ Set.Ico b (b + 2 * π / a) ∧ ruleEnergy w a k = 0 ∧
        deriv (ruleEnergy w a) k < 0}.ncard :=
  right_movers_eq_left_movers (by positivity) (ruleEnergy_continuous w sum a)
    (ruleEnergy_periodic w ha) simple b

/-- A rule with summable weights and one species has a partner of opposite handedness. -/
theorem rule_partner (w : ℤ → ℂ) (sum : Summable fun n => ‖w n‖) {a : ℝ} (ha : 0 < a)
    (simple : ∀ k, ruleEnergy w a k = 0 → deriv (ruleEnergy w a) k ≠ 0) {k₀ : ℝ}
    (h0 : ruleEnergy w a k₀ = 0) :
    ∃ k ∈ Set.Ioo k₀ (k₀ + 2 * π / a), ruleEnergy w a k = 0 ∧
      deriv (ruleEnergy w a) k * deriv (ruleEnergy w a) k₀ < 0 :=
  opposite_partner (by positivity) (ruleEnergy_continuous w sum a) (ruleEnergy_periodic w ha)
    simple h0

end Rules

section WhatMustGo

/-- The long-reach rule: the energy is the phase itself on (−π, π], repeated. -/
noncomputable def slac (θ : ℝ) : ℝ := toIocMod Real.two_pi_pos (-π) θ

theorem slac_eq {θ : ℝ} (h : θ ∈ Set.Ioc (-π) π) : slac θ = θ :=
  (toIocMod_eq_self Real.two_pi_pos).mpr ⟨h.1, by linarith [h.2]⟩

/-- The long-reach rule repeats and has one species in a period, a right-mover. So continuity
cannot be dropped. -/
theorem slac_one_species : Function.Periodic slac (2 * π) ∧
    (∀ θ ∈ Set.Ioc (-π) π, slac θ = 0 ↔ θ = 0) ∧ HasDerivAt slac 1 0 := by
  refine ⟨toIocMod_periodic Real.two_pi_pos (-π), fun θ h => by rw [slac_eq h], ?_⟩
  refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos] with θ h
  exact slac_eq ⟨h.1, h.2.le⟩

/-- The energy of the long-reach rule jumps. -/
theorem slac_not_continuous : ¬ Continuous slac := by
  intro cont
  obtain ⟨per, one, der⟩ := slac_one_species
  obtain ⟨θ, hθ, h0⟩ := another_species Real.two_pi_pos cont per (k₀ := 0)
    ((one 0 ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩).mpr rfl) (by rw [der.deriv]; simp)
  rw [zero_add] at hθ
  rcases le_or_gt θ π with h | h
  · exact hθ.1.ne' ((one θ ⟨by linarith [hθ.1, Real.pi_pos], h⟩).mp h0)
  · have : slac (θ - 2 * π) = 0 := by rw [per.sub_eq, h0]
    have := (one (θ - 2 * π) ⟨by linarith, by linarith [hθ.2, Real.pi_pos]⟩).mp this
    linarith [hθ.2]

/-- No rule whose weights can be added up has this energy. -/
theorem slac_needs_long_reach :
    ¬ ∃ w : ℤ → ℂ, (Summable fun n => ‖w n‖) ∧ ∀ θ, ruleEnergy w 1 θ = slac θ := by
  rintro ⟨w, sum, h⟩
  exact slac_not_continuous (funext h ▸ ruleEnergy_continuous w sum 1)

/-- The weights of the long-reach rule fall off only as one over the distance. -/
noncomputable def slacWeight (n : ℤ) : ℂ := Complex.I * (-1) ^ n / n

/-- They are the Fourier weights of the repeated phase. -/
theorem slacWeight_eq (n : ℤ) (hn : n ≠ 0) :
    (∫ θ : ℝ in (-π)..π, (θ : ℂ) * Complex.exp (-(n * θ * Complex.I))) / (2 * π) =
      slacWeight n := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have I2 := Complex.I_sq
  have der : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => ((θ : ℂ) * (Complex.I / n) + 1 / (n : ℂ) ^ 2) *
      Complex.exp (-(n * θ * Complex.I))) ((θ : ℂ) * Complex.exp (-(n * θ * Complex.I))) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
    have h2 := (((h1.const_mul (n : ℂ)).mul_const Complex.I).fun_neg).cexp
    have h3 := ((h1.mul_const (Complex.I / n)).add_const (1 / (n : ℂ) ^ 2)).mul h2
    refine h3.congr_deriv ?_
    field_simp
    linear_combination (-(n : ℂ) * θ) * I2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => der θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 : Complex.exp (-(n * (π : ℝ) * Complex.I)) = (-1) ^ n := by
    rw [show -((n : ℂ) * (π : ℝ) * Complex.I) = ((-n : ℤ) : ℂ) * (π * Complex.I) by
      push_cast; ring, Complex.exp_intCast_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow]
    norm_num
  have e2 : Complex.exp (-(n * ((-π : ℝ) : ℂ) * Complex.I)) = (-1) ^ n := by
    rw [show -((n : ℂ) * ((-π : ℝ) : ℂ) * Complex.I) = (n : ℂ) * (π * Complex.I) by
      push_cast; ring, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  rw [e1, e2, slacWeight]
  push_cast
  field_simp
  ring

/-- These weights cannot be added up. -/
theorem slacWeight_not_summable : ¬ Summable fun n => ‖slacWeight n‖ := by
  intro h
  refine Real.not_summable_one_div_natCast ((h.comp_injective Nat.cast_injective).congr ?_)
  intro n
  simp [slacWeight]

/-- Without the lattice's repeat there is no partner: E = k has one species on the whole line. -/
theorem repeat_is_needed : ∃ E : ℝ → ℝ, Continuous E ∧ (∀ k, E k = 0 ↔ k = 0) ∧
    HasDerivAt E 1 0 := ⟨fun k => k, continuous_id, fun _ => Iff.rfl, hasDerivAt_id 0⟩

/-- Nonzero slopes are needed for the count. Here one massless point has slope 0. The other is a
left-mover, and there is no right-mover. -/
theorem slope_is_needed : ∃ E : ℝ → ℝ, Continuous E ∧ Function.Periodic E (2 * π) ∧
    (∀ k ∈ Set.Ico 0 (2 * π), E k = 0 ↔ k = 0 ∨ k = π) ∧ deriv E 0 = 0 ∧ deriv E π = -2 := by
  have der : ∀ x, HasDerivAt (fun x => Real.sin x * (1 - Real.cos x))
      (Real.cos x * (1 - Real.cos x) + Real.sin x * Real.sin x) x := by
    intro x
    have := (Real.hasDerivAt_sin x).fun_mul ((Real.hasDerivAt_cos x).const_sub 1)
    simpa using this
  refine ⟨fun x => Real.sin x * (1 - Real.cos x), by fun_prop, fun x => by simp, ?_, ?_, ?_⟩
  · intro k hk
    have pi := Real.pi_pos
    constructor
    · intro h
      have s : Real.sin k = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · exact h
        · have := Real.sin_sq_add_cos_sq k
          rw [show Real.cos k = 1 by linarith] at this
          simpa using this
      obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.mp s
      have h1 : (-1 : ℝ) < n := by nlinarith [hk.1]
      have h2 : (n : ℝ) < 2 := by nlinarith [hk.2]
      have h1' : -1 < n := by exact_mod_cast h1
      have h2' : n < 2 := by exact_mod_cast h2
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl) <;> simp
  · rw [(der 0).deriv]; simp
  · rw [(der π).deriv]; norm_num

/-- The two hands of matter on a line: +1 for right, −1 for left. -/
def hand : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Two-component matter with Wilson's term of strength r. -/
noncomputable def wilsonRule (r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sin θ, r * (1 - Real.cos θ); r * (1 - Real.cos θ), -Real.sin θ]

/-- A rule that respects the two hands does not mix them. Each hand then has its own energy, to
which `right_movers_eq_left_movers` applies. -/
theorem hands_separate (H : Matrix (Fin 2) (Fin 2) ℝ) :
    hand * H = H * hand ↔ H = !![H 0 0, 0; 0, H 1 1] := by
  constructor
  · intro h
    have h1 := congrFun (congrFun h 0) 1
    have h2 := congrFun (congrFun h 1) 0
    simp [hand, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · intro h
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hand, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Wilson's way out.** With Wilson's term only one massless point is left in a period. The price
is that the two hands mix: the rule respects them only where the term vanishes. -/
theorem wilson_way_out (r : ℝ) (hr : r ≠ 0) (θ : ℝ) :
    ((∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (wilsonRule r θ).mulVec v = 0) ↔ ∃ n : ℤ, n * (2 * π) = θ) ∧
      (hand * wilsonRule r θ = wilsonRule r θ * hand ↔ ∃ n : ℤ, n * (2 * π) = θ) := by
  have cs := Real.sin_sq_add_cos_sq θ
  constructor
  · rw [Matrix.exists_mulVec_eq_zero_iff, ← Real.cos_eq_one_iff, wilsonRule,
      Matrix.det_fin_two_of]
    constructor
    · intro h
      have h1 : (r * (1 - Real.cos θ)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (r * (1 - Real.cos θ)), sq_nonneg (Real.sin θ)]
      rcases mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1) with h | h
      · exact absurd h hr
      · linarith
    · intro h
      rw [h] at cs ⊢
      nlinarith
  · rw [hands_separate, ← Real.cos_eq_one_iff]
    constructor
    · intro h
      have := congrFun (congrFun h 0) 1
      simp [wilsonRule, hr] at this
      linarith
    · intro h
      simp [wilsonRule, h]

end WhatMustGo

section ModifiedHand

/-- **A modified hand.** Let g be a hand (g² = 1) and let the rule satisfy gD + Dg = DgD. Then
g(1 − D) is again a hand, and the rule exactly reverses it against g. -/
theorem modified_hand {R : Type*} [Ring R] (g D : R) (g2 : g * g = 1)
    (gw : g * D + D * g = D * g * D) :
    (g * (1 - D)) * (g * (1 - D)) = 1 ∧ g * D = -(D * (g * (1 - D))) := by
  constructor
  · have h : g * (g * D + D * g) = g * (D * g * D) := by rw [gw]
    have e : (g * (1 - D)) * (g * (1 - D)) =
        g * g - g * (g * D + D * g) + g * (D * g * D) := by noncomm_ring
    rw [e, g2, h]
    abel
  · have e : -(D * (g * (1 - D))) = D * g * D - D * g := by noncomm_ring
    rw [e, ← gw]
    abel

/-- If V is unitary then D = 1 + V satisfies D + D* = D*D. -/
theorem one_add_unitary {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) (hV : star V * V = 1) :
    (1 + V) + star (1 + V) = star (1 + V) * (1 + V) := by
  rw [star_add, star_one, add_mul, mul_add, mul_add, hV, one_mul, one_mul, mul_one]
  abel

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq ι] [DecidableEq n]

open Matrix

/-- Wilson's mass on a truss with any number of axes, lowered by 1. -/
noncomputable def gapMass (p : ι → ℝ) : ℝ := ∑ i, (1 - Real.cos (p i)) - 1

/-- The plain rule Σ sin(pᵢ) Γᵢ. -/
noncomputable def plainRule (Γ : ι → Matrix n n ℂ) (p : ι → ℝ) : Matrix n n ℂ :=
  ∑ i, ((Real.sin (p i) : ℝ) : ℂ) • Γ i

noncomputable def gapSize (p : ι → ℝ) : ℝ := √(gapMass p ^ 2 + ∑ i, Real.sin (p i) ^ 2)

/-- The turning part V of the rule. -/
noncomputable def turnPart (Γ : ι → Matrix n n ℂ) (p : ι → ℝ) : Matrix n n ℂ :=
  ((gapSize p)⁻¹ : ℂ) • ((gapMass p : ℂ) • (1 : Matrix n n ℂ) + Complex.I • plainRule Γ p)

/-- The rule D = 1 + V. -/
noncomputable def turnRule (Γ : ι → Matrix n n ℂ) (p : ι → ℝ) : Matrix n n ℂ := 1 + turnPart Γ p

omit [DecidableEq ι] in
/-- If every sine vanishes, the mass is −1 at zero phase and at least 1 everywhere else. -/
theorem gapMass_cases (p : ι → ℝ) (h : ∑ i, Real.sin (p i) ^ 2 = 0) :
    (∀ i, Real.cos (p i) = 1) ∨ 1 ≤ gapMass p := by
  have s : ∀ i, Real.sin (p i) = 0 := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (Real.sin (p i))).mp h i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  by_cases all : ∀ i, Real.cos (p i) = 1
  · exact Or.inl all
  · right
    push Not at all
    obtain ⟨i, hi⟩ := all
    have c : Real.cos (p i) = -1 := by
      have := Real.sin_sq_add_cos_sq (p i)
      rw [s i] at this
      have : (Real.cos (p i) - 1) * (Real.cos (p i) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (by linarith) hi
      · linarith
    have := Finset.single_le_sum (f := fun i => 1 - Real.cos (p i))
      (fun j _ => by linarith [Real.cos_le_one (p j)]) (Finset.mem_univ i)
    simp only [c] at this
    rw [gapMass]
    linarith

omit [DecidableEq ι] in
theorem gapSize_pos (p : ι → ℝ) : 0 < gapSize p := by
  refine Real.sqrt_pos.mpr ?_
  have h : 0 ≤ ∑ i, Real.sin (p i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases h.eq_or_lt with h | h
  · rw [← h, add_zero]
    rcases gapMass_cases p h.symm with c | c
    · simp [gapMass, c]
    · positivity
  · positivity

omit [DecidableEq ι] in
theorem gapSize_sq (p : ι → ℝ) :
    gapSize p ^ 2 = gapMass p ^ 2 + ∑ i, Real.sin (p i) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem plainRule_sq (Γ : ι → Matrix n n ℂ)
    (cliff : ∀ i j, Γ i * Γ j + Γ j * Γ i = if i = j then 2 else 0) (p : ι → ℝ) :
    plainRule Γ p * plainRule Γ p =
      ((∑ i, Real.sin (p i) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have e1 : plainRule Γ p * plainRule Γ p = ∑ i, ∑ j,
      ((Real.sin (p i) : ℂ) * (Real.sin (p j) : ℂ)) • (Γ i * Γ j) := by
    simp only [plainRule, Finset.sum_mul_sum, smul_mul_smul_comm]
  have e2 : plainRule Γ p * plainRule Γ p = ∑ i, ∑ j,
      ((Real.sin (p i) : ℂ) * (Real.sin (p j) : ℂ)) • (Γ j * Γ i) := by
    rw [e1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have e3 : (2 : ℂ) • (plainRule Γ p * plainRule Γ p) =
      (2 : ℂ) • (((∑ i, Real.sin (p i) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by
    rw [two_smul]
    nth_rw 1 [e1]
    rw [e2, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ← smul_add, cliff, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [smul_smul, ← Finset.sum_smul, show (2 : Matrix n n ℂ) = (2 : ℂ) • 1 by
      rw [two_smul, one_add_one_eq_two], smul_smul, mul_comm (2 : ℂ)]
    push_cast
    simp only [sq]
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) e3

omit [Fintype n] [DecidableEq ι] in
theorem turn_star (Γ : ι → Matrix n n ℂ) (herm : ∀ i, (Γ i)ᴴ = Γ i) (p : ι → ℝ) :
    (turnPart Γ p)ᴴ = ((gapSize p)⁻¹ : ℂ) •
      ((gapMass p : ℂ) • (1 : Matrix n n ℂ) - Complex.I • plainRule Γ p) := by
  have h : (plainRule Γ p)ᴴ = plainRule Γ p := by
    simp only [plainRule, conjTranspose_sum, conjTranspose_smul, herm, Complex.star_def,
      Complex.conj_ofReal]
  rw [turnPart, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, h]
  simp [sub_eq_add_neg]

/-- V is unitary. -/
theorem turn_unitary (Γ : ι → Matrix n n ℂ) (herm : ∀ i, (Γ i)ᴴ = Γ i)
    (cliff : ∀ i j, Γ i * Γ j + Γ j * Γ i = if i = j then 2 else 0) (p : ι → ℝ) :
    (turnPart Γ p)ᴴ * turnPart Γ p = 1 := by
  have N : (gapSize p : ℂ) ≠ 0 := by exact_mod_cast (gapSize_pos p).ne'
  have N2 : (gapSize p : ℂ) ^ 2 = (gapMass p : ℂ) ^ 2 + ((∑ i, Real.sin (p i) ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast gapSize_sq p
  rw [turn_star Γ herm, turnPart, smul_mul_smul_comm]
  have : ((gapMass p : ℂ) • (1 : Matrix n n ℂ) - Complex.I • plainRule Γ p) *
      ((gapMass p : ℂ) • (1 : Matrix n n ℂ) + Complex.I • plainRule Γ p) =
      ((gapSize p : ℂ) ^ 2) • (1 : Matrix n n ℂ) := by
    rw [N2, add_smul, ← plainRule_sq Γ cliff p]
    simp only [sub_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, Complex.I_mul_I,
      mul_comm Complex.I, sq, neg_smul, one_smul]
    abel
  rw [this, smul_smul, show ((gapSize p : ℂ)⁻¹ * (gapSize p : ℂ)⁻¹ * (gapSize p : ℂ) ^ 2) = 1 by
    field_simp, one_smul]

/-- D + D* = D*D, on a truss with any number of axes. -/
theorem turnRule_relation (Γ : ι → Matrix n n ℂ) (herm : ∀ i, (Γ i)ᴴ = Γ i)
    (cliff : ∀ i j, Γ i * Γ j + Γ j * Γ i = if i = j then 2 else 0) (p : ι → ℝ) :
    turnRule Γ p + (turnRule Γ p)ᴴ = (turnRule Γ p)ᴴ * turnRule Γ p :=
  one_add_unitary (turnPart Γ p) (turn_unitary Γ herm cliff p)

omit [DecidableEq ι] in
theorem hand_conj (Γ : ι → Matrix n n ℂ) (herm : ∀ i, (Γ i)ᴴ = Γ i) (g : Matrix n n ℂ)
    (anti : ∀ i, g * Γ i = -(Γ i * g)) (p : ι → ℝ) :
    g * turnRule Γ p = (turnRule Γ p)ᴴ * g := by
  have h : g * plainRule Γ p = -(plainRule Γ p * g) := by
    simp only [plainRule, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, anti,
      smul_neg, Finset.sum_neg_distrib]
  rw [turnRule, conjTranspose_add, conjTranspose_one, turn_star Γ herm, turnPart]
  simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, h,
    smul_neg, sub_eq_add_neg, neg_mul]

/-- The hand g obeys the relation gD + Dg = DgD. -/
theorem turnRule_hand (Γ : ι → Matrix n n ℂ) (herm : ∀ i, (Γ i)ᴴ = Γ i)
    (cliff : ∀ i j, Γ i * Γ j + Γ j * Γ i = if i = j then 2 else 0) (g : Matrix n n ℂ)
    (g2 : g * g = 1) (anti : ∀ i, g * Γ i = -(Γ i * g)) (p : ι → ℝ) :
    g * turnRule Γ p + turnRule Γ p * g = turnRule Γ p * g * turnRule Γ p := by
  have h := hand_conj Γ herm g anti p
  have h' : turnRule Γ p * g = g * (turnRule Γ p)ᴴ := by
    calc turnRule Γ p * g = g * (g * turnRule Γ p) * g := by rw [← mul_assoc g, g2, one_mul]
      _ = g * (turnRule Γ p)ᴴ := by rw [h, mul_assoc, mul_assoc, g2, mul_one]
  rw [h', mul_assoc, ← turnRule_relation Γ herm cliff p, mul_add]

/-- The size of D: D*D is the number 2(1 + m/N). -/
theorem turnRule_size (Γ : ι → Matrix n n ℂ) (herm : ∀ i, (Γ i)ᴴ = Γ i)
    (cliff : ∀ i j, Γ i * Γ j + Γ j * Γ i = if i = j then 2 else 0) (p : ι → ℝ) :
    (turnRule Γ p)ᴴ * turnRule Γ p =
      ((2 * (1 + gapMass p / gapSize p) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rw [← turnRule_relation Γ herm cliff p, turnRule, conjTranspose_add, conjTranspose_one,
    turn_star Γ herm, turnPart]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast
  ring

/-- **One species, not 2^d.** Here time is one of the axes, so D is a rule for whole histories and
not an energy. On a truss with any number of axes the rule D = 1 + V has a massless
wave only at zero phase, and there it vanishes exactly. -/
theorem turnRule_one_species [Nonempty n] (Γ : ι → Matrix n n ℂ) (herm : ∀ i, (Γ i)ᴴ = Γ i)
    (cliff : ∀ i j, Γ i * Γ j + Γ j * Γ i = if i = j then 2 else 0) (p : ι → ℝ) :
    (∃ v : n → ℂ, v ≠ 0 ∧ turnRule Γ p *ᵥ v = 0) ↔ ∀ i, ∃ k : ℤ, k * (2 * π) = p i := by
  simp only [← Real.cos_eq_one_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    have h1 : ((turnRule Γ p)ᴴ * turnRule Γ p) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    rw [turnRule_size Γ herm cliff p, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    have h2 : 2 * (1 + gapMass p / gapSize p) = 0 := by
      rcases smul_eq_zero.mp h1 with h | h
      · exact_mod_cast h
      · exact absurd h hv
    have N := gapSize_pos p
    have h3 : gapMass p = -gapSize p := by
      field_simp at h2
      linarith
    have sq := gapSize_sq p
    rcases gapMass_cases p (by rw [h3] at sq; linarith) with c | c
    · exact c
    · linarith
  · intro c
    have s : ∀ i, Real.sin (p i) = 0 := fun i => by
      have := Real.sin_sq_add_cos_sq (p i)
      rw [c i] at this
      simpa using this
    refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Classical.arbitrary n)), ?_⟩
    have : turnRule Γ p = 0 := by
      simp [turnRule, turnPart, plainRule, gapSize, gapMass, c, s]
    rw [this, Matrix.zero_mulVec]

omit [Fintype n] [DecidableEq ι] in
/-- The rule is continuous in the phases. How fast its weights fall off with distance is not proved
here. -/
theorem turnRule_continuous (Γ : ι → Matrix n n ℂ) : Continuous (turnRule Γ) := by
  have m : Continuous (gapMass : (ι → ℝ) → ℝ) := by unfold gapMass; fun_prop
  have N : Continuous (gapSize : (ι → ℝ) → ℝ) := by unfold gapSize; fun_prop
  have P : Continuous (plainRule Γ) := by unfold plainRule; fun_prop
  have N' : Continuous fun p : ι → ℝ => ((gapSize p : ℂ))⁻¹ :=
    (Complex.continuous_ofReal.comp N).inv₀ fun p =>
      Complex.ofReal_ne_zero.mpr (gapSize_pos p).ne'
  exact continuous_const.add (N'.smul (((Complex.continuous_ofReal.comp m).smul
    continuous_const).add (P.const_smul Complex.I)))

omit [Fintype n] [DecidableEq ι] in
/-- Near zero phase the rule is the ordinary massless one, i Σ vᵢ Γᵢ. -/
theorem turnRule_slope (Γ : ι → Matrix n n ℂ) (v : ι → ℝ) (a b : n) :
    HasDerivAt (fun t : ℝ => turnRule Γ (fun i => t * v i) a b)
      (Complex.I * ∑ i, (v i : ℂ) * Γ i a b) 0 := by
  have hl : ∀ i, HasDerivAt (fun t : ℝ => t * v i) (v i) 0 := fun i => hasDerivAt_mul_const (v i)
  have hs : ∀ i, HasDerivAt (fun t : ℝ => Real.sin (t * v i)) (v i) 0 := fun i => by
    simpa using (hl i).sin
  have hc : ∀ i, HasDerivAt (fun t : ℝ => 1 - Real.cos (t * v i)) 0 0 := fun i => by
    simpa using (hl i).cos.const_sub 1
  have hm : HasDerivAt (fun t : ℝ => gapMass fun i => t * v i) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hc i).sub_const 1
    simpa [gapMass] using this
  have hq : HasDerivAt (fun t : ℝ => gapMass (fun i => t * v i) ^ 2 +
      ∑ i, Real.sin (t * v i) ^ 2) 0 0 := by
    have h1 := hm.fun_pow 2
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hs i).fun_pow 2
    simpa using h1.fun_add h2
  have hN : HasDerivAt (fun t : ℝ => gapSize fun i => t * v i) 0 0 := by
    have := hq.sqrt (by simp [gapMass])
    simpa [gapSize] using this
  have hN' := (hN.fun_inv (gapSize_pos _).ne').ofReal_comp
  have hP : HasDerivAt (fun t : ℝ => ∑ i, ((Real.sin (t * v i) : ℝ) : ℂ) * Γ i a b)
      (∑ i, (v i : ℂ) * Γ i a b) 0 :=
    HasDerivAt.fun_sum fun i _ => (hs i).ofReal_comp.mul_const _
  have hT := (hN'.fun_mul ((hm.ofReal_comp.mul_const ((1 : Matrix n n ℂ) a b)).fun_add
    (hP.const_mul Complex.I))).const_add ((1 : Matrix n n ℂ) a b)
  have fe : (fun t : ℝ => turnRule Γ (fun i => t * v i) a b) = fun t : ℝ =>
      (1 : Matrix n n ℂ) a b + (((gapSize fun i => t * v i)⁻¹ : ℝ) : ℂ) *
        (((gapMass fun i => t * v i : ℝ) : ℂ) * (1 : Matrix n n ℂ) a b +
          Complex.I * ∑ i, ((Real.sin (t * v i) : ℝ) : ℂ) * Γ i a b) := by
    funext t
    simp [turnRule, turnPart, plainRule, Matrix.sum_apply, mul_add]
  rw [fe]
  refine hT.congr_deriv ?_
  simp [gapSize, gapMass]

/-- **Giving up a little of the hand is enough.** On a truss with any number of axes there is a
continuous rule D with one species only. It has an exact hand ĝ = g(1 − D), with ĝ² = 1 and
gD = −Dĝ. This hand depends on the phase, which is what the no-go theorem does not allow. -/
theorem modified_hand_way_out [Nonempty n] (Γ : ι → Matrix n n ℂ) (herm : ∀ i, (Γ i)ᴴ = Γ i)
    (cliff : ∀ i j, Γ i * Γ j + Γ j * Γ i = if i = j then 2 else 0) (g : Matrix n n ℂ)
    (g2 : g * g = 1) (anti : ∀ i, g * Γ i = -(Γ i * g)) :
    Continuous (turnRule Γ) ∧
      (∀ p, (∃ v : n → ℂ, v ≠ 0 ∧ turnRule Γ p *ᵥ v = 0) ↔ ∀ i, ∃ k : ℤ, k * (2 * π) = p i) ∧
      ∀ p, (g * (1 - turnRule Γ p)) * (g * (1 - turnRule Γ p)) = 1 ∧
        g * turnRule Γ p = -(turnRule Γ p * (g * (1 - turnRule Γ p))) :=
  ⟨turnRule_continuous Γ, turnRule_one_species Γ herm cliff, fun p =>
    modified_hand g _ g2 (turnRule_hand Γ herm cliff g g2 anti p)⟩

/-- The off-diagonal blocks of the four matrices of matter in space and time. -/
def gammaBlock : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, -Complex.I; -Complex.I, 0], !![0, -1; 1, 0], !![-Complex.I, 0; 0, Complex.I], 1]

/-- The four matrices of matter in space and time. -/
def gammaFour (i : Fin 4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks 0 (gammaBlock i) (gammaBlock i)ᴴ 0

/-- The hand: +1 on the first two components, −1 on the last two. -/
def gammaHand : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks 1 0 0 (-1)

/-- Such matrices exist in four dimensions, so the way out is open for ordinary matter. -/
theorem gammaFour_works : (∀ i, (gammaFour i)ᴴ = gammaFour i) ∧
    (∀ i j, gammaFour i * gammaFour j + gammaFour j * gammaFour i = if i = j then 2 else 0) ∧
    gammaHand * gammaHand = 1 ∧ ∀ i, gammaHand * gammaFour i = -(gammaFour i * gammaHand) := by
  have two : (2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = fromBlocks 2 0 0 2 := by
    refine one_add_one_eq_two.symm.trans ?_
    rw [← fromBlocks_one, fromBlocks_add, one_add_one_eq_two, add_zero]
  have st : ∀ i, (gammaBlock i)ᴴ = (![!![0, Complex.I; Complex.I, 0], !![0, 1; -1, 0],
      !![Complex.I, 0; 0, -Complex.I], 1] : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) i := by
    intro i
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [gammaBlock, conjTranspose_apply]
  have b1 : ∀ i j, gammaBlock i * (gammaBlock j)ᴴ + gammaBlock j * (gammaBlock i)ᴴ =
      if i = j then 2 else 0 := by
    intro i j
    rw [st, st]
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [gammaBlock, Matrix.ofNat_apply]
  have b2 : ∀ i j, (gammaBlock i)ᴴ * gammaBlock j + (gammaBlock j)ᴴ * gammaBlock i =
      if i = j then 2 else 0 := by
    intro i j
    rw [st, st]
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [gammaBlock, Matrix.ofNat_apply]
  refine ⟨fun i => ?_, fun i j => ?_, ?_, fun i => ?_⟩
  · simp [gammaFour, fromBlocks_conjTranspose]
  · rw [gammaFour, gammaFour, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
    simp only [zero_mul, mul_zero, zero_add, add_zero, b1, b2]
    split_ifs
    · exact two.symm
    · exact fromBlocks_zero
  · simp [gammaHand, fromBlocks_multiply]
  · simp [gammaFour, gammaHand, fromBlocks_multiply, fromBlocks_neg]

end ModifiedHand

section Axes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Matter built axis by axis.** With at least one axis, the massless points are all combinations
of the zeros along the axes, and the hand of each is the product of the signs of the slopes. The
hands add up to zero: as many right-handed species as left-handed. -/
theorem axis_hands_cancel [Nonempty ι] (f : ι → ℝ → ℝ) (cont : ∀ i, Continuous (f i))
    (per : ∀ i, Function.Periodic (f i) (2 * π)) (Z : ι → Finset ℝ)
    (hZ : ∀ i k, k ∈ Z i ↔ k ∈ Set.Ico 0 (2 * π) ∧ f i k = 0)
    (simple : ∀ i, ∀ k ∈ Z i, deriv (f i) k ≠ 0) :
    ∑ k ∈ Fintype.piFinset Z, ∏ i, (SignType.sign (deriv (f i) (k i)) : ℤ) = 0 := by
  rw [← Finset.prod_univ_sum Z fun i x => (SignType.sign (deriv (f i) x) : ℤ)]
  refine Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary ι)) ?_
  exact slope_signs_cancel Real.two_pi_pos (cont _) (per _) 0 _ (by simpa using hZ _) (simple _)

/-- The number of species is a multiple of 2^d, where d is the number of axes. -/
theorem axis_species_count (f : ι → ℝ → ℝ) (cont : ∀ i, Continuous (f i))
    (per : ∀ i, Function.Periodic (f i) (2 * π)) (Z : ι → Finset ℝ)
    (hZ : ∀ i k, k ∈ Z i ↔ k ∈ Set.Ico 0 (2 * π) ∧ f i k = 0)
    (simple : ∀ i, ∀ k ∈ Z i, deriv (f i) k ≠ 0) :
    2 ^ Fintype.card ι ∣ (Fintype.piFinset Z).card ∧
      ((Fintype.piFinset Z).Nonempty → 2 ^ Fintype.card ι ≤ (Fintype.piFinset Z).card) := by
  have even : ∀ i, 2 ∣ (Z i).card := by
    intro i
    have h := slope_signs_cancel Real.two_pi_pos (cont i) (per i) 0 (Z i) (by simpa using hZ i)
      (simple i)
    rw [sum_sign_eq] at h
    have e : (Z i).filter (fun k => ¬ 0 < deriv (f i) k) =
        (Z i).filter fun k => deriv (f i) k < 0 :=
      Finset.filter_congr fun k hk =>
        ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (simple i k hk), fun h => h.not_gt⟩
    have := Finset.card_filter_add_card_filter_not (s := Z i) fun k => 0 < deriv (f i) k
    rw [e] at this
    omega
  have d : 2 ^ Fintype.card ι ∣ (Fintype.piFinset Z).card := by
    rw [Fintype.card_piFinset, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => even i
  exact ⟨d, fun h => Nat.le_of_dvd (Finset.card_pos.mpr h) d⟩

end Axes

section ThreeAxes

open MeasureTheory

/-- The unit step along axis i. -/
def unitStep (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

theorem sum_steps (y : Fin 3 → ℝ) :
    y = y 0 • unitStep 0 + y 1 • unitStep 1 + y 2 • unitStep 2 := by
  ext i
  fin_cases i <;> simp [unitStep]

theorem det_steps (A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    A.det = A (unitStep 0) 0 * A (unitStep 1) 1 * A (unitStep 2) 2
      - A (unitStep 0) 0 * A (unitStep 2) 1 * A (unitStep 1) 2
      - A (unitStep 1) 0 * A (unitStep 0) 1 * A (unitStep 2) 2
      + A (unitStep 1) 0 * A (unitStep 2) 1 * A (unitStep 0) 2
      + A (unitStep 2) 0 * A (unitStep 0) 1 * A (unitStep 1) 2
      - A (unitStep 2) 0 * A (unitStep 1) 1 * A (unitStep 0) 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, unitStep]

/-- A flow on the space of phases, built from the rule f and a test function Φ. -/
noncomputable def testFlow (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (Φ : (Fin 3 → ℝ) → ℝ) (i : Fin 3)
    (x : Fin 3 → ℝ) : ℝ :=
  Φ (f x) * (fderiv ℝ f x (unitStep (i + 1)) 1 * fderiv ℝ f x (unitStep (i + 2)) 2 -
    fderiv ℝ f x (unitStep (i + 2)) 1 * fderiv ℝ f x (unitStep (i + 1)) 2)

theorem testFlow_differentiable {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f)
    {Φ : (Fin 3 → ℝ) → ℝ} (hΦ : ContDiff ℝ 1 Φ) (i : Fin 3) :
    Differentiable ℝ (testFlow f Φ i) := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h3 : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have h4 : ∀ a j, Differentiable ℝ fun x => fderiv ℝ f x (unitStep a) j := fun a j =>
    differentiable_pi.mp (h2.clm_apply (differentiable_const _)) j
  exact (h3.comp h1).mul (((h4 _ _).mul (h4 _ _)).sub ((h4 _ _).mul (h4 _ _)))

/-- What flows out of a small box is the test density times the determinant of the slopes. -/
theorem testFlow_out {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f)
    {Φ : (Fin 3 → ℝ) → ℝ} (hΦ : ContDiff ℝ 1 Φ) (x : Fin 3 → ℝ) :
    ∑ i, fderiv ℝ (testFlow f Φ i) x (unitStep i) =
      fderiv ℝ Φ (f x) (unitStep 0) * (fderiv ℝ f x).det := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h3 : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  set F := fderiv ℝ f x with hF
  set S := fderiv ℝ (fderiv ℝ f) x with hS
  have sym : ∀ v w, S v w = S w v :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have q : ∀ a j, ∃ L : (Fin 3 → ℝ) →L[ℝ] ℝ, HasFDerivAt
      (fun x => fderiv ℝ f x (unitStep a) j) L x ∧ ∀ v, L v = S v (unitStep a) j := by
    intro a j
    have h := (h2 x).hasFDerivAt.clm_apply (hasFDerivAt_const (unitStep a) x)
    exact ⟨_, hasFDerivAt_pi'.mp h j, fun v => by simp [hS]⟩
  choose L hL hLv using q
  have hc : HasFDerivAt (fun x => Φ (f x)) ((fderiv ℝ Φ (f x)).comp F) x :=
    (h3 (f x)).hasFDerivAt.comp x (h1 x).hasFDerivAt
  have cv : ∀ v, fderiv ℝ Φ (f x) (F v) = F v 0 * fderiv ℝ Φ (f x) (unitStep 0) +
      F v 1 * fderiv ℝ Φ (f x) (unitStep 1) + F v 2 * fderiv ℝ Φ (f x) (unitStep 2) := by
    intro v
    conv_lhs => rw [sum_steps (F v)]
    simp only [map_add, map_smul, smul_eq_mul]
  have hW : ∀ i, fderiv ℝ (testFlow f Φ i) x = _ := fun i =>
    (hc.fun_mul (((hL (i + 1) 1).fun_mul (hL (i + 2) 2)).fun_sub
      ((hL (i + 2) 1).fun_mul (hL (i + 1) 2)))).fderiv
  have i1 : (1 : Fin 3) + 1 = 2 := rfl
  have i2 : (1 : Fin 3) + 2 = 0 := rfl
  have i3 : (2 : Fin 3) + 1 = 0 := rfl
  have i4 : (2 : Fin 3) + 2 = 1 := rfl
  rw [Fin.sum_univ_three, hW, hW, hW, det_steps]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, hLv, cv, zero_add, i1, i2, i3, i4, ← hF]
  rw [sym (unitStep 1) (unitStep 0), sym (unitStep 2) (unitStep 0), sym (unitStep 2) (unitStep 1)]
  ring

/-- The slopes repeat when the rule does. -/
theorem fderiv_repeat {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {v : Fin 3 → ℝ} (per : ∀ x, f (x + v) = f x)
    (x : Fin 3 → ℝ) : fderiv ℝ f (x + v) = fderiv ℝ f x := by
  rw [← fderiv_comp_add_right]
  exact congrArg (fun g => fderiv ℝ g x) (funext per)

/-- Over a full period nothing flows out, so the total is zero. -/
theorem period_total_zero {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ}
    (hT : 0 < T) (per : ∀ x i, f (x + Pi.single i T) = f x)
    {Φ : (Fin 3 → ℝ) → ℝ} (hΦ : ContDiff ℝ 1 Φ) (c : Fin 3 → ℝ) :
    ∫ x in Set.Icc c (fun i => c i + T),
      fderiv ℝ Φ (f x) (unitStep 0) * (fderiv ℝ f x).det = 0 := by
  have h1 := testFlow_differentiable hf hΦ
  have cont : Continuous fun x => fderiv ℝ Φ (f x) (unitStep 0) * (fderiv ℝ f x).det := by
    have a : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by norm_num)
    have b : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
    exact ((a.comp hf.continuous).clm_apply continuous_const).mul
      (ContinuousLinearMap.continuous_det.comp b)
  have e := funext (testFlow_out hf hΦ)
  have hi : IntegrableOn (fun x => ∑ i, fderiv ℝ (testFlow f Φ i) x (Pi.single i 1))
      (Set.Icc c fun i => c i + T) := by
    change IntegrableOn (fun x => ∑ i, fderiv ℝ (testFlow f Φ i) x (unitStep i)) _
    rw [e]
    exact cont.continuousOn.integrableOn_compact isCompact_Icc
  have key := integral_divergence_of_hasFDerivAt_off_countable' c (fun i => c i + T)
    (fun i => by simp [hT.le]) (testFlow f Φ) (fun i => fderiv ℝ (testFlow f Φ i)) ∅
    Set.countable_empty (fun i => (h1 i).continuous.continuousOn)
    (fun x _ i => (h1 i x).hasFDerivAt) hi
  change ∫ x in Set.Icc c (fun i => c i + T),
    (fun x => fderiv ℝ Φ (f x) (unitStep 0) * (fderiv ℝ f x).det) x = 0
  rw [← e]
  refine key.trans (Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hx : (Fin.insertNth i (c i + T) x : Fin 3 → ℝ) =
      (Fin.insertNth i (c i) x : Fin 3 → ℝ) + Pi.single i T := by
    ext j
    refine Fin.succAboveCases i ?_ (fun j => ?_) j
    · simp
    · simp [Fin.succAbove_ne]
  simp only [testFlow]
  rw [hx, fderiv_repeat (fun y => per y i), per]

/-- A smooth test density that lives within distance ε of zero, and a function whose slope along
the first axis it is. -/
theorem exists_test {ε : ℝ} (hε : 0 < ε) : ∃ Φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 1 Φ ∧
    (∀ y, ε ≤ ‖y‖ → fderiv ℝ Φ y (unitStep 0) = 0) ∧
      0 < ∫ y, fderiv ℝ Φ y (unitStep 0) := by
  let β : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have bc : Continuous β := β.continuous
  let B : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, β s
  have hB : ∀ t, HasDerivAt B (β t) t := fun t => bc.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have cB : ContDiff ℝ 1 B := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hB t).differentiableAt, ?_⟩
    rw [funext fun t => (hB t).deriv]
    exact bc
  have cβ : ContDiff ℝ 1 β := β.contDiff
  let Φ : (Fin 3 → ℝ) → ℝ := fun y => B (y 0) * (β (y 1) * β (y 2))
  have pr : ∀ i, ContDiff ℝ 1 fun y : Fin 3 → ℝ => y i := fun i => by fun_prop
  have cΦ : ContDiff ℝ 1 Φ :=
    (cB.comp (pr 0)).mul
      ((cβ.comp (pr 1)).mul (cβ.comp (pr 2)))
  have val : ∀ y, fderiv ℝ Φ y (unitStep 0) = β (y 0) * (β (y 1) * β (y 2)) := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => Φ (y + t • unitStep 0)) (fderiv ℝ Φ y (unitStep 0)) 0 := by
      have h := (cΦ.differentiable (by norm_num) y).hasFDerivAt
      have l : HasDerivAt (fun t : ℝ => y + t • unitStep 0) (unitStep 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitStep 0)).const_add y
      have h' : HasFDerivAt Φ (fderiv ℝ Φ y) (y + (0 : ℝ) • unitStep 0) := by simpa using h
      exact h'.comp_hasDerivAt 0 l
    have h2 : HasDerivAt (fun t : ℝ => Φ (y + t • unitStep 0))
        (β (y 0) * (β (y 1) * β (y 2))) 0 := by
      have l : HasDerivAt (fun t : ℝ => y 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (y 0)
      have b : HasDerivAt B (β (y 0)) (y 0 + 0) := by simpa using hB (y 0)
      have := (b.comp (0 : ℝ) l).mul_const (β (y 1) * β (y 2))
      simpa [Φ, unitStep, Function.comp_def] using this
    exact h1.unique h2
  refine ⟨Φ, cΦ, fun y hy => ?_, ?_⟩
  · rw [val]
    by_contra h
    have n : ∀ i, β (y i) ≠ 0 := by
      intro i
      fin_cases i <;> intro h0 <;> simp_all
    have lt : ∀ i, ‖y i‖ < ε := by
      intro i
      by_contra h0
      exact n i (β.zero_of_le_dist (by simpa [β] using not_lt.mp h0))
    exact absurd ((pi_norm_lt_iff hε).mpr lt) hy.not_gt
  · rw [funext val]
    have cont : Continuous fun y : Fin 3 → ℝ => β (y 0) * (β (y 1) * β (y 2)) := by fun_prop
    refine cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) ?_ ?_ ?_
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) ε) fun y hy => ?_
      have hy' : ε < ‖y‖ := by simpa using hy
      by_contra h
      have n : ∀ i, β (y i) ≠ 0 := by
        intro i
        fin_cases i <;> intro h0 <;> simp_all
      have lt : ∀ i, ‖y i‖ < ε := by
        intro i
        by_contra h0
        exact n i (β.zero_of_le_dist (by simpa [β] using not_lt.mp h0))
      exact absurd ((pi_norm_lt_iff hε).mpr lt) hy'.not_gt
    · exact fun y => mul_nonneg β.nonneg (mul_nonneg β.nonneg β.nonneg)
    · have : β (0 : ℝ) = 1 := β.one_of_mem_closedBall
        (Metric.mem_closedBall_self β.rIn_pos.le)
      simp [this]

/-- Around a massless point with nonzero determinant the rule is one to one, keeps its hand, and
reaches every small value. -/
theorem good_patch {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f) {z : Fin 3 → ℝ}
    (h0 : f z = 0) (hd : (fderiv ℝ f z).det ≠ 0) {O : Set (Fin 3 → ℝ)} (hO : IsOpen O)
    (hz : z ∈ O) : ∃ U ⊆ O, IsOpen U ∧ z ∈ U ∧ Set.InjOn f U ∧ f '' U ∈ 𝓝 0 ∧
      ∀ x ∈ U, SignType.sign (fderiv ℝ f x).det = SignType.sign (fderiv ℝ f z).det := by
  have st : HasStrictFDerivAt f
      ((fderiv ℝ f z).toContinuousLinearEquivOfDetNeZero hd : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    have s : ContDiffAt ℝ 2 f z := hf.contDiffAt
    exact s.hasStrictFDerivAt_fderiv two_ne_zero
  have cd : Continuous fun x => (fderiv ℝ f x).det :=
    ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by norm_num))
  have hs : {x | SignType.sign (fderiv ℝ f x).det = SignType.sign (fderiv ℝ f z).det} ∈ 𝓝 z := by
    rcases lt_or_gt_of_ne hd with h | h
    · filter_upwards [cd.continuousAt.eventually (gt_mem_nhds h)] with x hx
      exact (sign_neg hx).trans (sign_neg h).symm
    · filter_upwards [cd.continuousAt.eventually (lt_mem_nhds h)] with x hx
      exact (sign_pos hx).trans (sign_pos h).symm
  obtain ⟨V, hV, oV, zV⟩ := mem_nhds_iff.mp hs
  let P := st.toOpenPartialHomeomorph f
  have zP : z ∈ P.source := st.mem_toOpenPartialHomeomorph_source
  have oU : IsOpen (P.source ∩ V ∩ O) := (P.open_source.inter oV).inter hO
  have zU : z ∈ P.source ∩ V ∩ O := ⟨⟨zP, zV⟩, hz⟩
  refine ⟨P.source ∩ V ∩ O, fun x hx => hx.2, oU, zU,
    P.injOn.mono fun x hx => hx.1.1, ?_, fun x hx => hV hx.1.2⟩
  have := st.map_nhds_eq_of_equiv
  rw [h0] at this
  rw [← this]
  exact image_mem_map (oU.mem_nhds zU)

/-- If all massless points of a box lie inside it, their hands add up to zero. -/
theorem box_hands_cancel {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ}
    (hT : 0 < T) (per : ∀ x i, f (x + Pi.single i T) = f x) (c : Fin 3 → ℝ)
    (Z : Finset (Fin 3 → ℝ))
    (inside : ∀ k ∈ Z, k ∈ Set.pi Set.univ fun i => Set.Ioo (c i) (c i + T))
    (zero : ∀ k ∈ Z, f k = 0)
    (all : ∀ k ∈ Set.Icc c (fun i => c i + T), f k = 0 → k ∈ Z)
    (simple : ∀ k ∈ Z, (fderiv ℝ f k).det ≠ 0) :
    ∑ k ∈ Z, (SignType.sign (fderiv ℝ f k).det : ℝ) = 0 := by
  classical
  obtain ⟨V, hV, dV⟩ := Z.finite_toSet.t2_separation
  have oB : IsOpen (Set.pi Set.univ fun i => Set.Ioo (c i) (c i + T)) :=
    isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo
  have patch : ∀ k : Fin 3 → ℝ, ∃ U : Set (Fin 3 → ℝ), k ∈ Z →
      U ⊆ (Set.pi Set.univ fun i => Set.Ioo (c i) (c i + T)) ∩ V k ∧
      IsOpen U ∧ k ∈ U ∧ Set.InjOn f U ∧ f '' U ∈ 𝓝 0 ∧
      ∀ x ∈ U, SignType.sign (fderiv ℝ f x).det = SignType.sign (fderiv ℝ f k).det := by
    intro k
    by_cases hk : k ∈ Z
    · obtain ⟨U, h⟩ := good_patch hf (zero k hk) (simple k hk) (oB.inter (hV k).2)
        ⟨inside k hk, (hV k).1⟩
      exact ⟨U, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hk⟩
  choose U hU using patch
  have oW : IsOpen (⋃ k ∈ Z, U k) := isOpen_biUnion fun k hk => (hU k hk).2.1
  have sub : (⋃ k ∈ Z, U k) ⊆ Set.Icc c (fun i => c i + T) := by
    intro x hx
    obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.mp hx
    have := ((hU k hk).1 hx).1
    exact ⟨fun i => (this i trivial).1.le, fun i => (this i trivial).2.le⟩
  have cK : IsCompact (Set.Icc c (fun i => c i + T) \ ⋃ k ∈ Z, U k) := isCompact_Icc.diff oW
  have up : ∀ x ∈ Set.Icc c (fun i => c i + T) \ ⋃ k ∈ Z, U k, 0 < ‖f x‖ := fun x hx =>
    norm_pos_iff.mpr fun h => hx.2 (Set.mem_iUnion₂.mpr ⟨x, all x hx.1 h, (hU x (all x hx.1 h)).2.2.1⟩)
  obtain ⟨δ, δ0, hδ⟩ := stays_above cK hf.continuous.norm.continuousOn up
  have im : (⋂ k ∈ Z, f '' U k) ∈ 𝓝 (0 : Fin 3 → ℝ) :=
    (Filter.biInter_finset_mem Z).mpr fun k hk => (hU k hk).2.2.2.2.1
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhds_iff.mp im
  obtain ⟨Φ, cΦ, far, pos⟩ := exists_test (lt_min δ0 ρ0)
  have total := period_total_zero hf hT per cΦ c
  set φ : (Fin 3 → ℝ) → ℝ := fun y => fderiv ℝ Φ y (unitStep 0) with hφ
  have cont : Continuous fun x => φ (f x) * (fderiv ℝ f x).det :=
    (((cΦ.continuous_fderiv (by norm_num)).comp hf.continuous).clm_apply continuous_const).mul
      (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by norm_num)))
  have int : IntegrableOn (fun x => φ (f x) * (fderiv ℝ f x).det)
      (Set.Icc c fun i => c i + T) := cont.continuousOn.integrableOn_compact isCompact_Icc
  have step1 : ∫ x in Set.Icc c (fun i => c i + T), φ (f x) * (fderiv ℝ f x).det =
      ∫ x in ⋃ k ∈ Z, U k, φ (f x) * (fderiv ℝ f x).det := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc sub fun x hx => ?_
    rw [hφ]
    simp only
    rw [far _ ((min_le_left _ _).trans (hδ x hx)), zero_mul]
  have step2 : ∀ k ∈ Z, ∫ x in U k, φ (f x) * (fderiv ℝ f x).det =
      (SignType.sign (fderiv ℝ f k).det : ℝ) * ∫ y, φ y := by
    intro k hk
    obtain ⟨-, oU, -, inj, -, sg⟩ := hU k hk
    have e1 : ∫ y, φ y = ∫ y in f '' U k, φ y := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      refine far y ?_
      by_contra h
      have : y ∈ ⋂ k ∈ Z, f '' U k :=
        hρ (by simpa using (not_le.mp h).trans_le (min_le_right _ _))
      exact hy (Set.mem_iInter₂.mp this k hk)
    rw [e1, integral_image_eq_integral_abs_det_fderiv_smul volume oU.measurableSet
      (fun x _ => ((hf.differentiable (by norm_num)) x).hasFDerivAt.hasFDerivWithinAt) inj,
      ← integral_const_mul]
    refine setIntegral_congr_fun oU.measurableSet fun x hx => ?_
    simp only [smul_eq_mul]
    rw [← sg x hx]
    conv_lhs => rw [← sign_mul_abs (fderiv ℝ f x).det]
    ring
  rw [step1, integral_biUnion_finset Z (fun k hk => (hU k hk).2.1.measurableSet)
    (fun a ha b hb hab => (dV ha hb hab).mono (fun x hx => ((hU a ha).1 hx).2)
      fun x hx => ((hU b hb).1 hx).2)
    fun k hk => int.mono_set ((Set.subset_biUnion_of_mem (u := U) hk).trans sub),
    Finset.sum_congr rfl step2, ← Finset.sum_mul] at total
  exact (mul_eq_zero.mp total).resolve_right pos.ne'

/-- Steps of a full period along any choice of axes change nothing. -/
theorem repeat_all {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {T : ℝ}
    (per : ∀ x i, f (x + Pi.single i T) = f x) (x s : Fin 3 → ℝ)
    (hs : ∀ i, s i = 0 ∨ s i = T) : f (x + s) = f x := by
  have one : ∀ y i, f (y + Pi.single i (s i)) = f y := by
    intro y i
    rcases hs i with h | h
    · rw [h, Pi.single_zero, add_zero]
    · rw [h, per]
  have e : x + s = x + Pi.single 0 (s 0) + Pi.single 1 (s 1) + Pi.single 2 (s 2) := by
    ext i
    fin_cases i <;> simp
  rw [e, one, one, one]

/-- In three dimensions, crossings with nonzero determinant are finite in number in any box. -/
theorem finitely_many_points {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f)
    (simple : ∀ k, f k = 0 → (fderiv ℝ f k).det ≠ 0) (a b : Fin 3 → ℝ) :
    {k | (∀ i, k i ∈ Set.Ico (a i) (b i)) ∧ f k = 0}.Finite := by
  by_contra inf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact inf
    (isCompact_Icc (a := a) (b := b)) fun k hk =>
      ⟨fun i => (hk.1 i).1, fun i => (hk.1 i).2.le⟩
  have fr := accPt_iff_frequently_nhdsNE.mp hx
  have h0 : f x = 0 := by
    by_contra h
    have : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 :=
      (hf.continuous.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds
    obtain ⟨y, hy, hy'⟩ := (fr.and_eventually this).exists
    exact hy' hy.2
  obtain ⟨U, -, oU, xU, inj, -, -⟩ := good_patch hf h0 (simple x h0) isOpen_univ (Set.mem_univ x)
  have ev : ∀ᶠ y in 𝓝[≠] x, y ∈ U ∧ y ≠ x :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (oU.eventually_mem xU)).and
      self_mem_nhdsWithin
  obtain ⟨y, hy, hyU, hyx⟩ := (fr.and_eventually ev).exists
  exact hyx (inj hyU xU (hy.2.trans h0.symm))

/-- **Hands cancel in three dimensions.** Take any smooth rule f of the three phases that repeats
along each axis. It may mix the axes in any way. At each massless point the hand is the sign of the
determinant of the slopes. If no determinant is zero, the hands in one period add up to zero. -/
theorem hands_cancel {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ}
    (hT : 0 < T) (per : ∀ x i, f (x + Pi.single i T) = f x) (a : Fin 3 → ℝ)
    (Z : Finset (Fin 3 → ℝ))
    (hZ : ∀ k, k ∈ Z ↔ (∀ i, k i ∈ Set.Ico (a i) (a i + T)) ∧ f k = 0)
    (simple : ∀ k ∈ Z, (fderiv ℝ f k).det ≠ 0) :
    ∑ k ∈ Z, (SignType.sign (fderiv ℝ f k).det : ℤ) = 0 := by
  have ev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k ∈ Z, ∀ i, η < a i + T - k i := by
    refine (Finset.eventually_all Z).mpr fun k hk => eventually_all.mpr fun i => ?_
    have := (((hZ k).mp hk).1 i).2
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
  have evT : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < T :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hT)
  obtain ⟨η, hη, hηT, hη0⟩ := (ev.and (evT.and self_mem_nhdsWithin)).exists
  have η0 : 0 < η := hη0
  have h := box_hands_cancel hf hT per (fun i => a i - η) Z
    (fun k hk i _ => ⟨by linarith [(((hZ k).mp hk).1 i).1], by linarith [hη k hk i]⟩)
    (fun k hk => ((hZ k).mp hk).2) (fun k hk h0 => by
      let s : Fin 3 → ℝ := fun i => if k i < a i then T else 0
      have hs : f (k + s) = 0 := by
        rw [repeat_all per k s fun i => by by_cases h : k i < a i <;> simp [s, h], h0]
      have mem : k + s ∈ Z := by
        refine (hZ _).mpr ⟨fun i => ?_, hs⟩
        have h1 : a i - η ≤ k i := hk.1 i
        have h2 : k i ≤ a i - η + T := hk.2 i
        by_cases h : k i < a i
        · simp only [Pi.add_apply, s, h, ite_true]
          exact ⟨by linarith, by linarith⟩
        · simp only [Pi.add_apply, s, h, ite_false, add_zero]
          exact ⟨not_lt.mp h, by linarith⟩
      have z : s = 0 := by
        ext i
        by_cases h : k i < a i
        · have h1 : a i - η ≤ k i := hk.1 i
          have h2 := hη _ mem i
          simp only [Pi.add_apply, s, h, ite_true] at h2
          linarith
        · simp [s, h]
      rwa [z, add_zero] at mem) simple
  have c : ∀ s : SignType, ((s : ℤ) : ℝ) = (s : ℝ) := by
    intro s
    cases s <;> simp
  have h' : ((∑ k ∈ Z, (SignType.sign (fderiv ℝ f k).det : ℤ) : ℤ) : ℝ) = 0 := by
    rw [Int.cast_sum, Finset.sum_congr rfl fun k _ => c _, h]
  exact_mod_cast h'

/-- **The no-go theorem in three dimensions.** In every period there are as many right-handed
massless points (determinant above zero) as left-handed ones (below zero). -/
theorem right_handed_eq_left_handed {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ}
    (hT : 0 < T) (per : ∀ x i, f (x + Pi.single i T) = f x)
    (simple : ∀ k, f k = 0 → (fderiv ℝ f k).det ≠ 0) (a : Fin 3 → ℝ) :
    {k | (∀ i, k i ∈ Set.Ico (a i) (a i + T)) ∧ f k = 0 ∧ 0 < (fderiv ℝ f k).det}.ncard =
      {k | (∀ i, k i ∈ Set.Ico (a i) (a i + T)) ∧ f k = 0 ∧ (fderiv ℝ f k).det < 0}.ncard := by
  classical
  have fin := finitely_many_points hf simple a fun i => a i + T
  have h := hands_cancel hf hT per a fin.toFinset (fun k => by simp)
    fun k hk => simple k (fin.mem_toFinset.mp hk).2
  rw [sum_sign_eq] at h
  have e1 : {k | (∀ i, k i ∈ Set.Ico (a i) (a i + T)) ∧ f k = 0 ∧ 0 < (fderiv ℝ f k).det} =
      ↑(fin.toFinset.filter fun k => 0 < (fderiv ℝ f k).det) := by ext k; simp [and_assoc]
  have e2 : {k | (∀ i, k i ∈ Set.Ico (a i) (a i + T)) ∧ f k = 0 ∧ (fderiv ℝ f k).det < 0} =
      ↑(fin.toFinset.filter fun k => (fderiv ℝ f k).det < 0) := by ext k; simp [and_assoc]
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  omega

/-- One massless point forces another of the opposite hand in the same period. -/
theorem opposite_hand {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ}
    (hT : 0 < T) (per : ∀ x i, f (x + Pi.single i T) = f x)
    (simple : ∀ k, f k = 0 → (fderiv ℝ f k).det ≠ 0) {k₀ : Fin 3 → ℝ} (h0 : f k₀ = 0) :
    ∃ k, (∀ i, k i ∈ Set.Ico (k₀ i) (k₀ i + T)) ∧ f k = 0 ∧
      (fderiv ℝ f k).det * (fderiv ℝ f k₀).det < 0 := by
  have fin := finitely_many_points hf simple k₀ fun i => k₀ i + T
  have e := right_handed_eq_left_handed hf hT per simple k₀
  have mem : ∀ i, k₀ i ∈ Set.Ico (k₀ i) (k₀ i + T) := fun i => ⟨le_rfl, by linarith⟩
  have f1 : {k | (∀ i, k i ∈ Set.Ico (k₀ i) (k₀ i + T)) ∧ f k = 0 ∧
      0 < (fderiv ℝ f k).det}.Finite := fin.subset fun k hk => ⟨hk.1, hk.2.1⟩
  have f2 : {k | (∀ i, k i ∈ Set.Ico (k₀ i) (k₀ i + T)) ∧ f k = 0 ∧
      (fderiv ℝ f k).det < 0}.Finite := fin.subset fun k hk => ⟨hk.1, hk.2.1⟩
  rcases lt_or_gt_of_ne (simple k₀ h0) with h | h
  · have p := (Set.ncard_pos f2).mpr ⟨k₀, mem, h0, h⟩
    rw [← e] at p
    obtain ⟨k, h1, h2, h3⟩ := (Set.ncard_pos f1).mp p
    exact ⟨k, h1, h2, mul_neg_of_pos_of_neg h3 h⟩
  · have p := (Set.ncard_pos f1).mpr ⟨k₀, mem, h0, h⟩
    rw [e] at p
    obtain ⟨k, h1, h2, h3⟩ := (Set.ncard_pos f2).mp p
    exact ⟨k, h1, h2, mul_neg_of_neg_of_pos h3 h⟩

/-- The three numbers that split the two bands of a 2 × 2 rule. -/
noncomputable def splitting (H : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![(H 0 1).re, -(H 0 1).im, ((H 0 0).re - (H 1 1).re) / 2]

/-- The two bands meet exactly when the splitting is zero. -/
theorem bands_meet_iff {H : Matrix (Fin 2) (Fin 2) ℂ} (herm : H.IsHermitian) :
    (∃ c : ℝ, H = (c : ℂ) • 1) ↔ splitting H = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp [splitting]
  · intro h
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    have h3 := congrFun h 2
    simp only [splitting, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.zero_apply] at h1 h2 h3
    have d : ∀ i, (H i i).im = 0 := fun i => by
      have := congrArg Complex.im (herm.apply i i)
      simp at this
      linarith
    have o : H 0 1 = 0 := Complex.ext h1 (by simpa using h2)
    have o' : H 1 0 = 0 := by rw [← herm.apply 1 0, o, star_zero]
    refine ⟨(H 0 0).re, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact Complex.ext (by simp) (by simpa using d 0)
    · simpa using o
    · simpa using o'
    · exact Complex.ext (by simp; linarith) (by simpa using d 1)

/-- **Any two-band rule in three dimensions.** Let H(k) be a Hermitian 2 × 2 rule whose entries are
smooth and repeat along each axis. Count the points in a period where its two bands meet, and call
the sign of the determinant the hand. If no determinant is zero, right and left are equal. -/
theorem two_band_no_go (H : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (herm : ∀ k, (H k).IsHermitian) (smooth : ∀ i j, ContDiff ℝ 2 fun k => H k i j) {T : ℝ}
    (hT : 0 < T) (per : ∀ k i, H (k + Pi.single i T) = H k)
    (simple : ∀ k, (∃ c : ℝ, H k = (c : ℂ) • 1) →
      (fderiv ℝ (fun k => splitting (H k)) k).det ≠ 0) (a : Fin 3 → ℝ) :
    {k | (∀ i, k i ∈ Set.Ico (a i) (a i + T)) ∧ (∃ c : ℝ, H k = (c : ℂ) • 1) ∧
        0 < (fderiv ℝ (fun k => splitting (H k)) k).det}.ncard =
      {k | (∀ i, k i ∈ Set.Ico (a i) (a i + T)) ∧ (∃ c : ℝ, H k = (c : ℂ) • 1) ∧
        (fderiv ℝ (fun k => splitting (H k)) k).det < 0}.ncard := by
  simp only [fun k => bands_meet_iff (herm k)] at simple ⊢
  have re : ∀ i j, ContDiff ℝ 2 fun k => (H k i j).re := fun i j =>
    Complex.reCLM.contDiff.comp (smooth i j)
  have im : ∀ i j, ContDiff ℝ 2 fun k => (H k i j).im := fun i j =>
    Complex.imCLM.contDiff.comp (smooth i j)
  refine right_handed_eq_left_handed (f := fun k => splitting (H k)) ?_ hT
    (fun k i => by rw [per]) simple a
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact re 0 1
  · exact (im 0 1).neg
  · exact ((re 0 0).sub (re 1 1)).div_const 2

/-- A rule of finite reach on a cubic truss: node x receives from node x + n with matrix h n, for
the finitely many steps n in S. This is its value on a wave with phases k. -/
noncomputable def reachRule (S : Finset (Fin 3 → ℤ)) (h : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ n ∈ S, Complex.exp (((∑ j, n j * k j : ℝ) : ℂ) * Complex.I) • h n

/-- **Every rule of finite reach obeys the no-go theorem.** -/
theorem reachRule_no_go (S : Finset (Fin 3 → ℤ)) (h : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ)
    (herm : ∀ k, (reachRule S h k).IsHermitian)
    (simple : ∀ k, (∃ c : ℝ, reachRule S h k = (c : ℂ) • 1) →
      (fderiv ℝ (fun k => splitting (reachRule S h k)) k).det ≠ 0) (a : Fin 3 → ℝ) :
    {k | (∀ i, k i ∈ Set.Ico (a i) (a i + 2 * π)) ∧ (∃ c : ℝ, reachRule S h k = (c : ℂ) • 1) ∧
        0 < (fderiv ℝ (fun k => splitting (reachRule S h k)) k).det}.ncard =
      {k | (∀ i, k i ∈ Set.Ico (a i) (a i + 2 * π)) ∧ (∃ c : ℝ, reachRule S h k = (c : ℂ) • 1) ∧
        (fderiv ℝ (fun k => splitting (reachRule S h k)) k).det < 0}.ncard := by
  refine two_band_no_go (reachRule S h) herm (fun i j => ?_) Real.two_pi_pos (fun k i => ?_)
    simple a
  · simp only [reachRule, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine ContDiff.sum fun n _ => ContDiff.mul (ContDiff.cexp (ContDiff.mul ?_ contDiff_const))
      contDiff_const
    have c : ContDiff ℝ 2 fun k : Fin 3 → ℝ => ∑ j, (n j : ℝ) * k j :=
      ContDiff.sum fun j _ => contDiff_const.mul (by fun_prop)
    exact Complex.ofRealCLM.contDiff.comp c
  · refine Finset.sum_congr rfl fun n _ => ?_
    have e : (∑ j, n j * (k + Pi.single i (2 * π) : Fin 3 → ℝ) j : ℝ) =
        (∑ j, n j * k j) + n i * (2 * π) := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]
    have e' : (((∑ j, n j * k j : ℝ) + n i * (2 * π) : ℝ) : ℂ) * Complex.I =
        ((∑ j, n j * k j : ℝ) : ℂ) * Complex.I + n i * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [e, e', Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- For a rule built axis by axis the determinant is the product of the slopes along the axes, so
the hand here is the one of `axis_hands_cancel`. -/
theorem axis_rule_det (f : Fin 3 → ℝ → ℝ) (k : Fin 3 → ℝ)
    (d : ∀ i, DifferentiableAt ℝ (f i) (k i)) :
    (fderiv ℝ (fun k i => f i (k i) : (Fin 3 → ℝ) → Fin 3 → ℝ) k).det =
      ∏ i, deriv (f i) (k i) := by
  have h : HasFDerivAt (fun k i => f i (k i) : (Fin 3 → ℝ) → Fin 3 → ℝ)
      (ContinuousLinearMap.pi fun i => deriv (f i) (k i) •
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) k :=
    hasFDerivAt_pi.mpr fun i =>
      (d i).hasDerivAt.comp_hasFDerivAt k (hasFDerivAt_apply i k)
  rw [h.fderiv, det_steps, Fin.prod_univ_three]
  simp [unitStep]

/-- The plain rule sin k along each axis meets every condition of the theorem, so the theorem is
not empty. -/
theorem plain_rule_qualifies :
    ContDiff ℝ 2 (fun k i => Real.sin (k i) : (Fin 3 → ℝ) → Fin 3 → ℝ) ∧
    (∀ (k : Fin 3 → ℝ) i, (fun j => Real.sin ((k + Pi.single i (2 * π) : Fin 3 → ℝ) j)) =
      fun j => Real.sin (k j)) ∧
    ∀ k : Fin 3 → ℝ, (fun i => Real.sin (k i)) = 0 →
      (fderiv ℝ (fun k i => Real.sin (k i) : (Fin 3 → ℝ) → Fin 3 → ℝ) k).det ≠ 0 := by
  refine ⟨contDiff_pi.mpr fun i => Real.contDiff_sin.comp (by fun_prop), fun k i => ?_,
    fun k h => ?_⟩
  · ext j
    by_cases e : j = i
    · subst e
      simp
    · simp [e]
  · rw [axis_rule_det (fun _ => Real.sin) k fun i => Real.differentiable_sin _]
    refine Finset.prod_ne_zero_iff.mpr fun i _ h0 => ?_
    have h1 : Real.sin (k i) = 0 := congrFun h i
    have := Real.sin_sq_add_cos_sq (k i)
    rw [Real.deriv_sin] at h0
    rw [h1, h0] at this
    norm_num at this

end ThreeAxes

end HandsCancel

end QTS

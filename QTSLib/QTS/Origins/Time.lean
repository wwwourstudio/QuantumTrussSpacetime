/-
  QTS · Time
  Where time comes from on a truss: what a clock counts, what "before" means, and why time has a direction.
  Section §94 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.PriceOfNegativeEnergy

open Real Filter Topology

namespace QTS

/-! ## §94 Time

Time does several jobs at once. Here they are taken apart, and each one is proved on its own.

**What a clock counts: turns.** Every path on the truss can be built from 45° members, each covering as much
time as distance. A path of such steps with lengths tᵢ and directions nᵢ shows a clock time τ with
τ² = ½ Σᵢⱼ tᵢtⱼ|nᵢ − nⱼ|² (`time_is_turning`). Only pairs of steps in *different* directions count. Light never
turns, so no time passes for it, and nothing else has that property (`no_turn_no_time`). On one line, R steps
right and L steps left give τ = 2√(RL) (`there_and_back`). A clock that ends where it began shows all the time
there is, and any other shows less (`full_time_iff`).

**Moving clocks run slow**, by √(1 − v²) (`moving_clock_slow`), because more of their steps point one way. Two
legs of a journey never show more time than the direct path between the same two events (`twins`), and a
traveller who leaves and comes back is younger (`traveller_younger`).

**Matter is a clock.** The phase of a wave of mass m, followed along with the wave, is m × clock time
(`matter_counts_time`). Ticks set a limit: no wave on the truss beats faster than once in two ticks
(`fastest_beat`).

**What "before" means.** All observers agree that one event comes before another exactly when light steps lead
from the first to the second (`before_iff_light_steps`). For other pairs some observer sees them at the same time
(`same_time_for_someone`). So the order of events is a fact about struts, and "now" is not.

**Gravity slows clocks.** The tick struts are shorter deeper in a well, by the potential. Two clocks at different
heights drift apart by the difference in potential for each tick (`lower_clock_slow`). Near the Earth one
millimetre of height makes about one part in 10¹⁹ (`millimetre_of_time`).

**A beginning.** A finite truss with no loops in time has a first event, with nothing before it, and a last one
(`first_moment`, `last_moment`). An endless past needs infinitely many events.

**The direction of time.** A rule on finitely many states brings every state back, sooner or later, exactly
when it never merges two states into one (`returns_iff_remembers`). So a lasting arrow needs lost information
(`arrow_needs_forgetting`). That is why waves run backwards as well as forwards while heat does not (§62).

**What is assumed.** The interval t² − x² of §11, with distances in units of light travel, and observers
slower than light. The path of 45° steps is a straight-line count in flat spacetime. It does not say that
particles really zigzag. The slowing in a well uses the stretched struts of §86. The tick itself, and the fact
that there is time at all, are put in, not derived. -/

section LightSteps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The time shown by a clock that moves evenly between two events, T apart in time and X in space. -/
noncomputable def clockTime (T : ℝ) (X : E) : ℝ := √(T ^ 2 - ‖X‖ ^ 2)

variable {ι : Type*} [Fintype ι]

/-- **Time is light changing direction.** For a path of 45° steps, the square of the clock time is half the sum,
    over all pairs of steps, of their lengths times the square of the gap between their directions. -/
theorem time_is_turning (t : ι → ℝ) (n : ι → E) (hn : ∀ i, ‖n i‖ = 1) :
    (∑ i, t i) ^ 2 - ‖∑ i, t i • n i‖ ^ 2 = (∑ i, ∑ j, t i * t j * ‖n i - n j‖ ^ 2) / 2 := by
  have h1 : ‖∑ i, t i • n i‖ ^ 2 = ∑ i, ∑ j, t i * t j * inner ℝ (n i) (n j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have h2 : (∑ i, t i) ^ 2 = ∑ i, ∑ j, t i * t j := by rw [sq, Finset.sum_mul_sum]
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_sub_sq_real, hn, hn]; ring

/-- **No turn, no time.** A path of 45° steps takes no clock time exactly when every step points the same way,
    as light does. -/
theorem no_turn_no_time (t : ι → ℝ) (n : ι → E) (ht : ∀ i, 0 < t i) (hn : ∀ i, ‖n i‖ = 1) :
    clockTime (∑ i, t i) (∑ i, t i • n i) = 0 ↔ ∀ i j, n i = n j := by
  have h0 : ∀ i j, 0 ≤ t i * t j * ‖n i - n j‖ ^ 2 := fun i j =>
    mul_nonneg (mul_pos (ht i) (ht j)).le (sq_nonneg _)
  have hs : 0 ≤ ∑ i, ∑ j, t i * t j * ‖n i - n j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 i j
  unfold clockTime
  rw [time_is_turning t n hn, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h i j
    have h' : ∑ i, ∑ j, t i * t j * ‖n i - n j‖ ^ 2 = 0 := by linarith
    have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => h0 i j).mp h' i (Finset.mem_univ _)
    have b := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 i j).mp a j (Finset.mem_univ _)
    have c := (mul_eq_zero.mp b).resolve_left (mul_pos (ht i) (ht j)).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp c))
  · intro h
    have : ∑ i, ∑ j, t i * t j * ‖n i - n j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [h i j]; simp
    rw [this, zero_div]

/-- On one line: R steps right and L steps left show the clock time 2√(RL). -/
theorem there_and_back (R L : ℝ) : clockTime (R + L) (R - L) = 2 * √(R * L) := by
  unfold clockTime
  rw [Real.norm_eq_abs, sq_abs, show (R + L) ^ 2 - (R - L) ^ 2 = 2 ^ 2 * (R * L) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

omit [InnerProductSpace ℝ E] in
/-- A clock shows the whole time T exactly when it ends where it began. -/
theorem full_time_iff (T : ℝ) (X : E) (hT : 0 < T) : clockTime T X = T ↔ X = 0 := by
  unfold clockTime
  constructor
  · intro h
    have h1 : 0 < T ^ 2 - ‖X‖ ^ 2 := Real.sqrt_pos.mp (by rw [h]; exact hT)
    have h2 := Real.sq_sqrt h1.le
    rw [h] at h2
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  · rintro rfl
    simp [Real.sqrt_sq hT.le]

/-- **Moving clocks run slow.** At velocity v a clock shows T√(1 − v²). -/
theorem moving_clock_slow (T : ℝ) (v : E) (hT : 0 ≤ T) :
    clockTime T (T • v) = T * √(1 - ‖v‖ ^ 2) := by
  unfold clockTime
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    show T ^ 2 - T ^ 2 * ‖v‖ ^ 2 = T ^ 2 * (1 - ‖v‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT]

/-- **The straight path is the longest in time.** Two legs never show more time than the direct path, in any
    number of dimensions. -/
theorem twins (T₁ T₂ : ℝ) (X₁ X₂ : E) (h₁ : ‖X₁‖ ≤ T₁) (h₂ : ‖X₂‖ ≤ T₂) :
    clockTime T₁ X₁ + clockTime T₂ X₂ ≤ clockTime (T₁ + T₂) (X₁ + X₂) := by
  have n₁ := norm_nonneg X₁
  have n₂ := norm_nonneg X₂
  have a₁ : 0 ≤ T₁ ^ 2 - ‖X₁‖ ^ 2 := by nlinarith
  have a₂ : 0 ≤ T₂ ^ 2 - ‖X₂‖ ^ 2 := by nlinarith
  have hi := real_inner_le_norm X₁ X₂
  have hp : ‖X₁‖ * ‖X₂‖ ≤ T₁ * T₂ := mul_le_mul h₁ h₂ n₂ (n₁.trans h₁)
  have key : √(T₁ ^ 2 - ‖X₁‖ ^ 2) * √(T₂ ^ 2 - ‖X₂‖ ^ 2) ≤ T₁ * T₂ - ‖X₁‖ * ‖X₂‖ := by
    rw [← Real.sqrt_mul a₁]
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (T₁ * ‖X₂‖ - T₂ * ‖X₁‖)]
  unfold clockTime
  refine Real.le_sqrt_of_sq_le ?_
  rw [add_sq, Real.sq_sqrt a₁, Real.sq_sqrt a₂, norm_add_sq_real]
  nlinarith

omit [InnerProductSpace ℝ E] in
/-- **The traveller comes back younger.** Out along X in time T and back again, a clock shows less than the 2T
    of one that stayed. -/
theorem traveller_younger (T : ℝ) (X : E) (hX : X ≠ 0) (h : ‖X‖ ≤ T) :
    clockTime T X + clockTime T (-X) < clockTime (T + T) (X + -X) := by
  have hn := norm_pos_iff.mpr hX
  have hT : 0 < T := hn.trans_le h
  have : clockTime T X < T := by
    unfold clockTime
    exact (Real.sqrt_lt' hT).mpr (by nlinarith)
  have e : clockTime T (-X) = clockTime T X := by unfold clockTime; rw [norm_neg]
  rw [e, add_neg_cancel, (full_time_iff (T + T) (0 : E) (by linarith)).mpr rfl]
  linarith

/-- **Matter is a clock.** A wave of mass m and momentum p, followed at its own velocity p/ω, turns through a
    phase of m times the clock time. -/
theorem matter_counts_time (m ω T : ℝ) (p : E) (hm : 0 ≤ m) (hω : 0 < ω) (hT : 0 ≤ T)
    (h : ω ^ 2 = m ^ 2 + ‖p‖ ^ 2) :
    ω * T - inner ℝ p ((T / ω) • p) = m * clockTime T ((T / ω) • p) := by
  have e : clockTime T ((T / ω) • p) = T * (m / ω) := by
    unfold clockTime
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show T ^ 2 - (T / ω) ^ 2 * ‖p‖ ^ 2 = (T * (m / ω)) ^ 2 by
        rw [show ‖p‖ ^ 2 = ω ^ 2 - m ^ 2 by linarith]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq, show ‖p‖ ^ 2 = ω ^ 2 - m ^ 2 by linarith]
  field_simp; ring

/-- **"Before" means light can get there.** All observers slower than light agree that an event T later and X
    away comes after this one exactly when two 45° steps, one each way, can lead to it. -/
theorem before_iff_light_steps [Nontrivial E] (T : ℝ) (X : E) :
    (∀ v : E, ‖v‖ < 1 → 0 < T - inner ℝ v X) ↔
      0 < T ∧ ∃ (a b : ℝ) (n : E), 0 ≤ a ∧ 0 ≤ b ∧ ‖n‖ = 1 ∧ T = a + b ∧ X = a • n + b • (-n) := by
  constructor
  · intro h
    have hT : 0 < T := by simpa using h 0 (by simp)
    have hX : ‖X‖ ≤ T := by
      by_contra hlt
      push Not at hlt
      have hp : 0 < ‖X‖ := hT.trans hlt
      have := h ((T / ‖X‖ ^ 2) • X) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          show T / ‖X‖ ^ 2 * ‖X‖ = T / ‖X‖ by field_simp]
        exact (div_lt_one hp).mpr hlt)
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity)] at this
      linarith
    refine ⟨hT, (T + ‖X‖) / 2, (T - ‖X‖) / 2, ?_⟩
    have e (n : E) : ((T + ‖X‖) / 2) • n + ((T - ‖X‖) / 2) • (-n) = ‖X‖ • n := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1; ring
    have hn := norm_nonneg X
    by_cases hX0 : X = 0
    · obtain ⟨n, hn1⟩ := exists_norm_eq E zero_le_one
      exact ⟨n, by linarith, by linarith, hn1, by ring, by rw [e, hX0]; simp⟩
    · have hp := norm_pos_iff.mpr hX0
      refine ⟨‖X‖⁻¹ • X, by linarith, by linarith, ?_, by ring, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
      · rw [e, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  · rintro ⟨hT, a, b, n, ha, hb, hn, rfl, rfl⟩ v hv
    have h1 := abs_le.mp (abs_real_inner_le_norm v n)
    rw [hn, mul_one] at h1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right]
    rcases ha.eq_or_lt with rfl | ha'
    · nlinarith
    · nlinarith [mul_pos ha' (show 0 < 1 - inner ℝ v n by linarith),
        mul_nonneg hb (show 0 ≤ 1 + inner ℝ v n by linarith)]

/-- **"Now" is not shared.** Two events too far apart for light have some observer, slower than light, who sees
    them at the same time. -/
theorem same_time_for_someone (T : ℝ) (X : E) (h : |T| < ‖X‖) :
    ∃ v : E, ‖v‖ < 1 ∧ T - inner ℝ v X = 0 := by
  have hp : 0 < ‖X‖ := (abs_nonneg T).trans_lt h
  refine ⟨(T / ‖X‖ ^ 2) • X, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < ‖X‖ ^ 2 by positivity),
      show |T| / ‖X‖ ^ 2 * ‖X‖ = |T| / ‖X‖ by field_simp]
    exact (div_lt_one hp).mpr h
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity), sub_self]

end LightSteps

/-- **The fastest beat.** No wave on a truss turns by more than half a cycle in a tick, so a full cycle takes at
    least two ticks. -/
theorem fastest_beat {ι : Type*} [Fintype ι] (lam mu : ℝ) (θ : ι → ℝ) (h : 0 < tickPhase lam mu θ) :
    2 ≤ 2 * π / tickPhase lam mu θ := by
  rw [le_div_iff₀ h]
  have : tickPhase lam mu θ ≤ π := Real.arccos_le_pi _
  linarith

section Wells

/-- Time shown after N ticks by a clock at rest where the potential is φ (in units of c²): each tick strut there
    has length 1 + φ, to first order in φ (§86). -/
def restingClock (φ N : ℝ) : ℝ := N * (1 + φ)

/-- **Lower clocks run slow.** After the same N ticks two resting clocks differ by N times the difference in
    potential, so the one deeper in the well is behind. -/
theorem lower_clock_slow (φ₁ φ₂ N : ℝ) (hN : 0 < N) (h : φ₁ < φ₂) :
    restingClock φ₂ N - restingClock φ₁ N = N * (φ₂ - φ₁) ∧ restingClock φ₁ N < restingClock φ₂ N := by
  unfold restingClock
  constructor
  · ring
  · nlinarith

/-- Near the ground, one millimetre of height changes a clock's rate, g·h/c², by about 1.09 parts in 10¹⁹. -/
theorem millimetre_of_time :
    1.09e-19 < 9.80665 * 0.001 / SI.c ^ 2 ∧ 9.80665 * 0.001 / SI.c ^ 2 < 1.10e-19 := by
  constructor <;> norm_num [SI]

end Wells

section Beginnings
variable {V : Type*} [Fintype V] [Nonempty V]

/-- **A finite past has a beginning.** On a finite truss with no loops in time some event has nothing before it. -/
theorem first_moment (step : V → V → Prop) (h : ∀ x, ¬ Relation.TransGen step x x) :
    ∃ x, ∀ y, ¬ step y x := by
  obtain ⟨t, ht⟩ := time_of_acyclic step h
  obtain ⟨x, hx⟩ := Finite.exists_min t
  exact ⟨x, fun y hy => (ht y x hy).not_ge (hx y)⟩

/-- …and some event has nothing after it. -/
theorem last_moment (step : V → V → Prop) (h : ∀ x, ¬ Relation.TransGen step x x) :
    ∃ x, ∀ y, ¬ step x y := by
  obtain ⟨t, ht⟩ := time_of_acyclic step h
  obtain ⟨x, hx⟩ := Finite.exists_max t
  exact ⟨x, fun y hy => (ht x y hy).not_ge (hx y)⟩

end Beginnings

section Arrow
variable {S : Type*}

/-- **Time comes round again exactly when nothing is forgotten.** On finitely many states, a rule brings every
    state back after some number of ticks if and only if it never merges two states into one. -/
theorem returns_iff_remembers [Finite S] (F : S → S) :
    (∀ s, ∃ n, 0 < n ∧ F^[n] s = s) ↔ Function.Injective F := by
  constructor
  · intro h s s' hs
    obtain ⟨n, hn, e⟩ := h s
    obtain ⟨m, hm, e'⟩ := h s'
    have a : F^[m * n] s = s := by
      rw [mul_comm, Function.iterate_mul]; exact Function.iterate_fixed e m
    have b : F^[m * n] s' = s' := by
      rw [Function.iterate_mul]; exact Function.iterate_fixed e' n
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hm hn).ne'
    rw [hk, Function.iterate_succ_apply] at a b
    rw [← a, ← b, hs]
  · intro h s
    obtain ⟨n, hn, e⟩ := h.mem_periodicPts s
    exact ⟨n, hn, e⟩

/-- **A lasting arrow needs forgetting.** If some state of a finite truss never comes back, its rule sends two
    different states to the same one, so the past cannot be worked out from the present. -/
theorem arrow_needs_forgetting [Finite S] (F : S → S) (s : S) (h : ∀ n, 0 < n → F^[n] s ≠ s) :
    ∃ a b, a ≠ b ∧ F a = F b := by
  by_contra hc
  push Not at hc
  obtain ⟨n, hn, e⟩ := (returns_iff_remembers F).mpr (fun a b hab => by
    by_contra hne; exact hc a b hne hab) s
  exact h n hn e

end Arrow

end QTS

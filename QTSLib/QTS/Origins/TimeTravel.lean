/-
  QTS · Time travel
  Travel to the future, what a loop in time would demand, and what forbids one on a truss.
  Section §95 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.Time

open Real Filter Topology

namespace QTS

/-! ## §95 Time travel

**To the future: yes.** Any factor is allowed. For every k ≥ 1 there is a speed below light at which a
traveller ages k times less than those at home (`future_is_open`). Only energy stands in the way.

**To the past: first, a way to send a message there.** If anything can outrun light *for every observer alike*,
then two friends moving apart can pass a note so that the answer comes before the question. The reply is early
exactly when v > 2w/(1 + w²), with w the speed of the signal (`reply_before_question`), and some v below light
always does it (`any_faster_than_light_breaks_time`). On a truss whose ticks all observers must obey, no signal,
however fast, can do this (`one_tick_count_no_loop`). So the hidden frame of the truss, which is the strongest
objection to QTS, is also what would make faster-than-light signals safe.

**What a loop in time demands.** Follow the world once round the loop: the rule F must bring it back as it was.
A history is a state s with F s = s.

* The grandfather paradox is a rule with no such state (`grandfather`).
* Every rule can be lived with exactly when there is at most one state to be in (`free_choice_needs_no_loop`).
  A loop in time and a real choice do not go together.
* Of the nⁿ rules on n states, (n − 1)ⁿ are paradoxes (`count_paradoxes`). For many states the share tends to
  1/e, about 37% (`share_of_paradoxes`).
* Added over all rules, the histories number exactly nⁿ (`one_history_on_average`). So a loop in time has
  **exactly one history on average**, whatever the number of states.
* If chances are allowed in place of certain states, every rule has a consistent history (`chance_heals_loops`).
  This is David Deutsch's way out (1991), in its classical form.

**What a loop forbids.** A quantity that never falls along time cannot change on a loop (`nothing_grows_on_a_loop`),
so a traveller whose memory only grows can never meet their own past (`memory_breaks_loops`).

**What others found first.** Lorenzo Gavassino (2024) showed, for a spaceship as a whole, that entropy must come
back on a closed path in time, that memories are wiped, and that energy levels become discrete. The truss gives
short proofs of the same facts for its own ticks. The count of histories and the theorem on two clocks are
simple once seen. We found no earlier source that reads them this way.

**Matter does not fit.** A wave on a loop of N ticks must come back in step, so N times its phase per tick is a
whole number of turns (`loop_keeps_whole_beats`). Two kinds of matter at rest whose beats have an irrational
ratio can therefore never share a loop, of any length (`two_clocks_close_the_door`).

**Heavy clocks gain.** On a truss a particle at rest beats at 2·arcsin(M/2) per tick, with M = mc²h/ħ, and not at M
(`rest_beat`). So it beats a little fast (`clock_runs_fast`), and one clock of mass a + b beats faster than the
beats of a and b added together (`heavy_clock_gains`). In smooth time the two are equal. This is a prediction of
the truss, by about M³/24 per tick. For atoms and a Planck-sized tick that is far too small to see.

**What is assumed.** Special relativity for the messages and for the traveller. For loops: a finite number of
states and one rule for the trip round. For the beats: the rule of matter of §66. Nothing here shows that loops in
time exist, and §16 shows that a truss with a clock has none. -/

/-- **Travel to the future is open.** For every k ≥ 1 some speed below light makes a traveller age k times less. -/
theorem future_is_open (T k : ℝ) (hT : 0 ≤ T) (hk : 1 ≤ k) :
    ∃ v : ℝ, 0 ≤ v ∧ v < 1 ∧ clockTime T (T • v) = T / k := by
  have h0 : 0 < k := by linarith
  have h1 : 0 ≤ 1 - (1 / k) ^ 2 := by
    have : 1 / k ≤ 1 := (div_le_one h0).mpr hk
    nlinarith [show 0 < 1 / k by positivity]
  refine ⟨√(1 - (1 / k) ^ 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos]
    nlinarith [show 0 < (1 / k) ^ 2 by positivity]
  · rw [moving_clock_slow T _ hT, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1, sub_sub_cancel,
      Real.sqrt_sq (by positivity)]
    ring

section Messages

/-- When the answer arrives. A signal goes out at speed w to a friend L away who recedes at v, and the friend
    answers at once with the same speed w *as the friend measures it*. -/
noncomputable def replyTime (L w v : ℝ) : ℝ := L / w + L * (1 - w * v) / (w - v)

/-- **The answer comes before the question** exactly when v > 2w/(1 + w²). -/
theorem reply_before_question (L w v : ℝ) (hL : 0 < L) (hw : 0 < w) (hv : v < w) :
    replyTime L w v < 0 ↔ 2 * w / (1 + w ^ 2) < v := by
  have h1 : 0 < w - v := by linarith
  have h2 : (0 : ℝ) < 1 + w ^ 2 := by positivity
  have e : replyTime L w v = L * (2 * w - v * (1 + w ^ 2)) / (w * (w - v)) := by
    unfold replyTime; field_simp; ring
  rw [e, div_lt_iff₀ (by positivity), zero_mul, div_lt_iff₀ h2]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hL.le (show 0 ≤ 2 * w - v * (1 + w ^ 2) by linarith)]
  · intro h
    exact mul_neg_of_pos_of_neg hL (by linarith)

/-- **Anything faster than light for every observer breaks time.** Some friend slower than light then answers
    before the question is sent. -/
theorem any_faster_than_light_breaks_time (L w : ℝ) (hL : 0 < L) (hw : 1 < w) :
    ∃ v, 0 < v ∧ v < 1 ∧ replyTime L w v < 0 := by
  have h2 : (0 : ℝ) < 1 + w ^ 2 := by positivity
  have h3 : 2 * w / (1 + w ^ 2) < 1 := by rw [div_lt_one h2]; nlinarith [sq_pos_of_pos (sub_pos.mpr hw)]
  have h4 : 0 < 2 * w / (1 + w ^ 2) := by positivity
  obtain ⟨v, hv, hv1⟩ := exists_between h3
  exact ⟨v, h4.trans hv, hv1, (reply_before_question L w v hL (by linarith) (by linarith)).mpr hv⟩

/-- Light itself never does. -/
theorem light_keeps_order (L v : ℝ) (hL : 0 < L) (hv : v < 1) : 0 < replyTime L 1 v := by
  have : replyTime L 1 v = 2 * L := by
    unfold replyTime
    rw [one_mul, mul_div_assoc, div_self (by linarith : (1 : ℝ) - v ≠ 0)]; ring
  linarith

/-- **One count of ticks, no time machine.** If every signal, however fast, arrives later by a count of ticks that
    all share, no chain of signals gets back to where and when it began. -/
theorem one_tick_count_no_loop {V : Type*} (signal : V → V → Prop) (tick : V → ℝ)
    (h : ∀ x y, signal x y → tick x < tick y) (x : V) : ¬ Relation.TransGen signal x x := by
  intro hx
  have : ∀ y, Relation.TransGen signal x y → tick x < tick y := by
    intro y hy
    induction hy with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact ih.trans (h _ _ h2)
  exact lt_irrefl _ (this x hx)

end Messages

section Loops
variable {S : Type*}

/-- **The grandfather paradox.** A loop that undoes its own cause has no history. -/
theorem grandfather : ¬ ∃ alive : Bool, (!alive) = alive := by
  rintro ⟨b, h⟩; cases b <;> simp at h

/-- **A loop in time leaves no room for choice.** Every rule round the loop has a consistent history exactly when
    there is only one state to be in. -/
theorem free_choice_needs_no_loop [Nonempty S] :
    (∀ F : S → S, ∃ s, F s = s) ↔ Subsingleton S := by
  classical
  constructor
  · intro h
    by_contra hs
    rw [not_subsingleton_iff_nontrivial] at hs
    choose F hF using fun s : S => exists_ne s
    obtain ⟨s, hs⟩ := h F
    exact hF s hs
  · intro _ F
    obtain ⟨s⟩ := ‹Nonempty S›
    exact ⟨s, Subsingleton.elim _ _⟩

variable [Fintype S] [DecidableEq S]

/-- Of the rules on n states, (n − 1)ⁿ have no consistent history. -/
theorem count_paradoxes :
    Fintype.card {F : S → S // ∀ s, F s ≠ s} = (Fintype.card S - 1) ^ Fintype.card S := by
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun s y => y ≠ s)), Fintype.card_pi]
  simp [Fintype.card_subtype_compl]

/-- **A loop in time has one history on average.** Added over all rules, the consistent histories are exactly as
    many as the rules. -/
theorem one_history_on_average [Nonempty S] :
    ∑ F : S → S, Fintype.card {s // F s = s} = Fintype.card (S → S) := by
  have h1 : ∀ F : S → S, Fintype.card {s // F s = s} = ∑ s, if F s = s then 1 else 0 := fun F => by
    rw [Fintype.card_subtype, Finset.card_filter]
  have h2 : ∀ s : S, (∑ F : S → S, if F s = s then 1 else 0)
      = Fintype.card S ^ (Fintype.card S - 1) := fun s => by
    have hp : (Finset.univ.filter fun F : S → S => F s = s)
        = Fintype.piFinset fun x => if x = s then {s} else Finset.univ := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h x
        by_cases hx : x = s
        · subst hx; simp [h]
        · simp [hx]
      · intro h; simpa using h s
    rw [← Finset.card_filter, hp, Fintype.card_piFinset,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    rw [Finset.prod_congr rfl fun x hx => by rw [ite_eq_right (Finset.ne_of_mem_erase hx)]]
    simp
  rw [Finset.sum_congr rfl fun F _ => h1 F, Finset.sum_comm, Finset.sum_congr rfl fun s _ => h2 s]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun]
  exact mul_pow_sub_one Fintype.card_ne_zero _

omit [DecidableEq S] in
/-- **Chance heals every loop.** If the traveller may meet a mixture of states in place of one certain state, every
    rule has a mixture that comes back unchanged. -/
theorem chance_heals_loops [Nonempty S] (F : S → S) :
    ∃ p : S → ℝ, (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧ ∀ A : S → ℝ, ∑ s, p s * A (F s) = ∑ s, p s * A s := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => F^[n] s₀
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  set a := F^[i] s₀
  set n := j - i
  have hn : 0 < n := Nat.sub_pos_of_lt hlt
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : F^[n] a = a := by
    change F^[j - i] (F^[i] s₀) = F^[i] s₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact e.symm
  have key : ∀ B : S → ℝ, ∑ s, (∑ k ∈ Finset.range n, if F^[k] a = s then (1 : ℝ) / n else 0) * B s
      = (∑ k ∈ Finset.range n, B (F^[k] a)) / n := fun B => by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [ite_mul, div_eq_inv_mul]
  refine ⟨fun s => ∑ k ∈ Finset.range n, if F^[k] a = s then (1 : ℝ) / n else 0, ?_, ?_, ?_⟩
  · exact fun s => Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
  · have := key fun _ => 1
    simpa [hn'] using this
  · intro A
    rw [key fun s => A (F s), key A]
    congr 1
    have h1 := Finset.sum_range_succ (fun k => A (F^[k] a)) n
    have h2 := Finset.sum_range_succ' (fun k => A (F^[k] a)) n
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id] at h1 h2
    rw [ha] at h1
    linarith

end Loops

/-- **More than a third of all loops are paradoxes.** With many states the share without a history tends to 1/e. -/
theorem share_of_paradoxes :
    Tendsto (fun n : ℕ => ((n : ℝ) - 1) ^ n / (n : ℝ) ^ n) atTop (𝓝 (exp (-1))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-1)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← div_pow]; congr 1; field_simp; ring

section Growth
variable {V : Type*}

/-- **Nothing grows on a loop.** A quantity that never falls along time is the same all the way round. -/
theorem nothing_grows_on_a_loop (step : V → V → Prop) (m : V → ℝ) (h : ∀ x y, step x y → m x ≤ m y)
    {x y : V} (hxy : Relation.TransGen step x y) (hyx : Relation.TransGen step y x) : m x = m y := by
  have : ∀ a b, Relation.TransGen step a b → m a ≤ m b := by
    intro a b hab
    induction hab with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact ih.trans (h _ _ h2)
  exact le_antisymm (this x y hxy) (this y x hyx)

/-- **Memory breaks loops.** If memory never fades along time and something new is learned on the way from x to y,
    there is no way back from y to x. -/
theorem memory_breaks_loops {M : Type*} (step : V → V → Prop) (knows : V → Set M)
    (h : ∀ x y, step x y → knows x ⊆ knows y) {x y : V} (_ : Relation.TransGen step x y)
    (new : ∃ f, f ∈ knows y ∧ f ∉ knows x) : ¬ Relation.TransGen step y x := by
  intro hyx
  obtain ⟨f, hf, hf'⟩ := new
  have : ∀ a b, Relation.TransGen step a b → knows a ⊆ knows b := by
    intro a b hab
    induction hab with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact ih.trans (h _ _ h2)
  exact hf' (this y x hyx hf)

end Growth

section Beats

/-- **A loop keeps only whole beats.** A wave that turns by Ω each tick fits a loop of N ticks exactly when N·Ω is a
    whole number of turns. -/
theorem loop_keeps_whole_beats (N : ℕ) (Ω : ℝ) :
    Complex.exp (Ω * Complex.I) ^ N = 1 ↔ ∃ k : ℤ, N * Ω = 2 * π * k := by
  rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  constructor
  · intro h
    have := congrArg Complex.im h
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  · intro h
    have h' : ((N : ℂ) * (Ω : ℂ)) = 2 * π * k := by exact_mod_cast h
    rw [← mul_assoc, h']; ring

/-- **Two clocks close the door.** If the beats of two kinds of matter have an irrational ratio, no loop in time, of
    any length, can hold both at rest. -/
theorem two_clocks_close_the_door (Ω₁ Ω₂ : ℝ) (h : Irrational (Ω₁ / Ω₂)) (N : ℕ) (hN : N ≠ 0) :
    ¬ (Complex.exp (Ω₁ * Complex.I) ^ N = 1 ∧ Complex.exp (Ω₂ * Complex.I) ^ N = 1) := by
  rw [loop_keeps_whole_beats, loop_keeps_whole_beats]
  rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  refine h ⟨(k : ℚ) / l, ?_⟩
  have : Ω₁ / Ω₂ = (N * Ω₁) / (N * Ω₂) := by rw [mul_div_mul_left _ _ hN']
  rw [this, hk, hl, mul_div_mul_left _ _ (by positivity : (2 * π : ℝ) ≠ 0)]
  push_cast; rfl

/-- The beat, per tick, of a particle at rest, with M = mc²h/ħ. -/
noncomputable def restBeat (M : ℝ) : ℝ := 2 * arcsin (M / 2)

/-- That is the beat the rule of matter of §66 gives at rest. -/
theorem rest_beat {ι : Type*} [Fintype ι] (lam M : ℝ) (h0 : 0 ≤ M) (h2 : M ≤ 2) :
    tickPhase lam (M ^ 2 / 2) (fun _ : ι => 0) = restBeat M := by
  have a0 := Real.arcsin_nonneg.mpr (show 0 ≤ M / 2 by linarith)
  have a1 := Real.arcsin_le_pi_div_two (M / 2)
  have hs := Real.sin_arcsin (show -1 ≤ M / 2 by linarith) (by linarith)
  have hc : 1 - M ^ 2 / 2 = cos (restBeat M) := by
    unfold restBeat
    rw [Real.cos_two_mul, Real.cos_sq', hs]; ring
  unfold tickPhase
  simp only [Real.cos_zero, sub_self, Finset.sum_const_zero, mul_zero, sub_zero]
  rw [hc, Real.arccos_cos] <;> unfold restBeat <;> linarith

/-- **Every clock on a truss runs a little fast**: a particle at rest beats faster than its mass alone would say. -/
theorem clock_runs_fast (M : ℝ) (h0 : 0 < M) (h2 : M ≤ 2) : M < restBeat M := by
  have a0 := Real.arcsin_pos.mpr (show 0 < M / 2 by linarith)
  have hs := Real.sin_arcsin (show -1 ≤ M / 2 by linarith) (by linarith)
  have := Real.sin_lt a0
  unfold restBeat; linarith

/-- **Heavy clocks gain.** One clock of mass a + b beats faster than the beats of a and b added together. In smooth
    time the two would be equal. -/
theorem heavy_clock_gains (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ 2) :
    restBeat a + restBeat b < restBeat (a + b) := by
  have hu := Real.arcsin_pos.mpr (show 0 < a / 2 by linarith)
  have hv := Real.arcsin_pos.mpr (show 0 < b / 2 by linarith)
  have hu2 : arcsin (a / 2) < π / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  have hv2 : arcsin (b / 2) < π / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  have su := Real.sin_arcsin (show -1 ≤ a / 2 by linarith) (by linarith)
  have sv := Real.sin_arcsin (show -1 ≤ b / 2 by linarith) (by linarith)
  set u := arcsin (a / 2)
  set v := arcsin (b / 2)
  have cu : cos u < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hu
    simpa using this
  have cv : cos v < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hv
    simpa using this
  have cv0 : 0 < cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, hv2⟩
  have hle : u + v ≤ π / 2 := by
    by_contra hc
    push Not at hc
    have h1 : sin (π / 2 - v) < sin u :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hu2.le (by linarith)
    rw [Real.sin_pi_div_two_sub] at h1
    nlinarith [Real.sin_sq_add_cos_sq v, show 0 < sin v by rw [sv]; linarith]
  have hsin : sin (u + v) < (a + b) / 2 := by
    rw [Real.sin_add, su, sv]
    nlinarith
  have : u + v < arcsin ((a + b) / 2) := by
    rw [← Real.arcsin_sin (by linarith : -(π / 2) ≤ u + v) hle]
    refine Real.arcsin_lt_arcsin ?_ hsin (by linarith)
    exact Real.neg_one_le_sin _
  unfold restBeat; linarith

end Beats

end QTS

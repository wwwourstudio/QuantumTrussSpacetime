/-
  QTS · AreWeAlone
  What can and cannot be said about life elsewhere from one example and a quiet sky.
  Sections §55 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.Stars

open Real Filter Topology

namespace QTS

/-! ## §55 Are we alone?

Let n be the number of other suitable planets and p the chance that one of them hosts what we are
looking for, independently. We are alone with probability (1 − p)^n. Nobody knows p, so no theorem
answers the question. What can be proved is how the answer depends on what we do not know.

* Everything turns on the product np: alone is likely when np ≪ 1, unlikely when np ≫ 1
  (`alone_lower`, `alone_upper`).
* Averaging hides loneliness: being unsure of p always makes "alone" at least as likely as the
  average estimate suggests (`uncertainty_favours_alone`), and an average of a million neighbours
  is compatible with a 99% chance of none (`crowded_average_empty_sky`). This is the core of
  Sandberg, Drexler and Ord, "Dissolving the Fermi Paradox" (2018).
* If observers are bound to find life at home, our own existence is no evidence that life is common
  (`own_existence_neutral`); that reading is debated, and the "self-indication" view disagrees. A
  second, independent case nearby would be strong evidence (`second_case_unlikely`).
* Silence from n planets limits p to 3/n at 95% confidence (`silence_bound`).
* Conversation needs long-lived neighbours: 4R² ≤ c²BL³ (`conversation_iff`).

This section does not use the truss. -/

/-- Chance that none of n independent planets hosts life, each doing so with probability p. -/
noncomputable def probAlone (p : ℝ) (n : ℕ) : ℝ := (1 - p) ^ n

/-- Drake's equation as a balance: if civilisations appear at rate B and each lasts a time L, the
    number N is steady exactly when N = B·L. -/
theorem drake_steady (B L N : ℝ) (hL : 0 < L) : B - N / L = 0 ↔ N = B * L := by
  rw [sub_eq_zero, eq_div_iff hL.ne']; exact eq_comm

/-- If np is small we are probably alone: P(alone) ≥ 1 − np. -/
theorem alone_lower (p : ℝ) (n : ℕ) (hp : p ≤ 1) : 1 - n * p ≤ probAlone p n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) n
  unfold probAlone
  calc 1 - n * p = 1 + n * (-p) := by ring
    _ ≤ (1 + -p) ^ n := h
    _ = (1 - p) ^ n := by rw [← sub_eq_add_neg]

/-- If np is large we are almost surely not alone: P(alone) ≤ e^(−np). -/
theorem alone_upper (p : ℝ) (n : ℕ) (hp : p ≤ 1) : probAlone p n ≤ Real.exp (-(n * p)) := by
  unfold probAlone
  calc (1 - p) ^ n ≤ (Real.exp (-p)) ^ n :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) n
    _ = Real.exp (-(n * p)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- Uncertainty favours loneliness (Jensen). If the expected number of neighbours is lam i with
    credence c i, the overall chance of none, Σ c·e^(−lam), is at least e^(−average). -/
theorem uncertainty_favours_alone {ι : Type*} [Fintype ι] (c lam : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h1 : ∑ i, c i = 1) : Real.exp (-∑ i, c i * lam i) ≤ ∑ i, c i * Real.exp (-lam i) := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := c) (p := fun i => -lam i)
    (fun i _ => hc i) h1 (fun i _ => Set.mem_univ _)
  simpa only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib] using h

/-- A crowded average with an empty sky: for any average m there are beliefs with that average
    number of neighbours and still at least a 99% chance of none. -/
theorem crowded_average_empty_sky (m : ℝ) :
    ∃ c lam : Fin 2 → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ ∑ i, c i * lam i = m ∧
      0.99 ≤ ∑ i, c i * Real.exp (-lam i) := by
  refine ⟨![0.99, 0.01], ![0, 100 * m], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]; ring
  · have := Real.exp_pos (-(100 * m))
    simp [Fin.sum_univ_two]; positivity

/-- If every observer is bound to find life at home, whether life is common or rare, both hypotheses
    give that observation probability 1 and the odds do not move. -/
theorem own_existence_neutral (common rare : ℝ) :
    common * 1 / (common * 1 + rare * 1) = common / (common + rare) := by simp

/-- If life is rare, a second independent case among k nearby worlds has probability at most kp.
    Finding one would therefore all but rule out small p. -/
theorem second_case_unlikely (p : ℝ) (k : ℕ) (hp : p ≤ 1) : 1 - probAlone p k ≤ k * p := by
  linarith [alone_lower p k hp]

/-- What silence says: if a perfect search of n planets finding nothing is to be no worse than a
    1-in-20 surprise, then p ≤ 3/n. -/
theorem silence_bound (p : ℝ) (n : ℕ) (hn : 0 < n) (hp : p ≤ 1) (h : 1 / 20 ≤ probAlone p n) :
    p ≤ 3 / n := by
  have h1 : 1 / 20 ≤ Real.exp (-(n * p)) := h.trans (alone_upper p n hp)
  have e3 : (20 : ℝ) < Real.exp 3 := by
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (three_ne_zero)
    rw [e]; refine lt_trans ?_ this; norm_num
  have h2 : Real.exp (-3) < Real.exp (-(n * p)) := by
    refine lt_of_lt_of_le ?_ h1
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) e3
  have h3 := Real.exp_lt_exp.mp h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn']; linarith

/-- Conversation: with N = BL civilisations spread over a disc of radius R, neighbours are about
    R/√N apart. A question and its answer fit in a lifetime L iff 4R² ≤ c²BL³. -/
theorem conversation_iff (R c B L : ℝ) (hR : 0 < R) (hc : 0 < c) (hB : 0 < B) (hL : 0 < L) :
    2 * (R / Real.sqrt (B * L)) / c ≤ L ↔ 4 * R ^ 2 ≤ c ^ 2 * B * L ^ 3 := by
  have hs : 0 < Real.sqrt (B * L) := Real.sqrt_pos.mpr (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ B * L by positivity)
  have e : 2 * (R / Real.sqrt (B * L)) / c = 2 * R / (Real.sqrt (B * L) * c) := by field_simp
  rw [e, div_le_iff₀ (by positivity), ← sq_le_sq₀ (by positivity) (by positivity)]
  have e2 : (L * (Real.sqrt (B * L) * c)) ^ 2 = c ^ 2 * B * L ^ 3 := by
    rw [mul_pow, mul_pow, hsq]; ring
  rw [e2, mul_pow]; norm_num

/-- For a galaxy of radius 50 000 light-years where one civilisation appears per century, they must
    last at least 10 000 years to exchange messages with a neighbour. -/
theorem galaxy_conversation (L : ℝ) (hL : 0 < L) :
    2 * (50000 / Real.sqrt (0.01 * L)) / 1 ≤ L ↔ 10000 ≤ L := by
  rw [conversation_iff 50000 1 0.01 L (by norm_num) one_pos (by norm_num) hL]
  have h : (10000 : ℝ) ^ 3 ≤ L ^ 3 ↔ 10000 ≤ L :=
    pow_le_pow_iff_left₀ (by norm_num) hL.le three_ne_zero
  rw [← h]; constructor <;> intro h <;> linarith

/-- Fermi's point: hopping between stars d apart at speed v, pausing time s at each, crosses a
    distance D in (D/d)(d/v + s). At 1% of light speed, 10 light-years a hop and 1000-year pauses,
    the whole 100 000 light-year galaxy takes 20 million years, a small part of its age. -/
theorem galaxy_crossing : (100000 / 10 : ℝ) * (10 / 0.01 + 1000) = 20000000 := by norm_num

end QTS

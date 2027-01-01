/-
  QTS · HiddenSymmetry
  The nodes share Einstein's symmetry; finitely many struts cannot.
  Section §91 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.Stars

open Real Filter Topology

namespace QTS

/-! ## §91 The hidden symmetry

The most serious objection to QTS (§76) is that a lattice picks out a frame of rest, and nature shows none.
This section finds exactly where that frame comes from.

Take the nodes of §84, with time and distance in matching units: every point of spacetime with whole-number
coordinates. There is a boost, a change to a moving observer, that carries nodes to nodes and leaves none
out (`boost_bijective`). It keeps every spacetime interval exactly (`boost_interval`). Repeated, it reaches
speeds as near to light as you like (`no_fastest_boost`). So **the nodes have no frame of rest** among all
these observers: each of them sees the very same nodes.

The struts are another matter. If each node has finitely many struts, and at least one has any extent in
time, the pattern cannot look the same to all of these observers (`struts_pick_a_frame`). The same holds
for the weights of any rule with finitely many terms (`finite_rule_picks_a_frame`).

So the preferred frame of §76 comes from the struts, not from the nodes, and the choice is sharp. Either
struts are few and there is a preferred frame, or there is none and each node has infinitely many struts. §92
shows that those struts cannot even fade with distance.
This does not answer §76. It proves what an answer must look like: with these nodes, infinitely many struts
at each, or some reason why the frame does not show.

The theorems are for one tick per strut length of light travel. The wave rule on a cubic truss needs ticks
shorter than that (§61), a case that is not covered here.

**What is known.** Whole-number Lorentz transformations go back to Schild (1949). That a discrete spacetime
with the full symmetry needs links without limit is a known theme of causal set theory. -/

/-- The spacetime interval between the origin and a node, in units where light has speed 1. -/
def interval (v : Node) : ℤ := -v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

/-- A boost between the first two directions, with a mirror in it, in whole numbers. -/
def boost (v : Node) : Node :=
  ![3 * v 0 + 2 * v 1 + 2 * v 2, 2 * v 0 + v 1 + 2 * v 2, 2 * v 0 + 2 * v 1 + v 2, v 3]

/-- The way back. -/
def unboost (v : Node) : Node :=
  ![3 * v 0 - 2 * v 1 - 2 * v 2, -2 * v 0 + v 1 + 2 * v 2, -2 * v 0 + 2 * v 1 + v 2, v 3]

/-- **Every interval is kept exactly**, so light still moves at the speed of light. -/
theorem boost_interval (u v : Node) : interval (boost u - boost v) = interval (u - v) := by
  simp [interval, boost]; ring

theorem unboost_boost (v : Node) : unboost (boost v) = v := by
  funext i; fin_cases i <;> simp [boost, unboost] <;> ring

theorem boost_unboost (v : Node) : boost (unboost v) = v := by
  funext i; fin_cases i <;> simp [boost, unboost] <;> ring

/-- **Nodes go to nodes, and none is left out.** -/
theorem boost_bijective : Function.Bijective boost :=
  ⟨Function.LeftInverse.injective unboost_boost, Function.RightInverse.surjective boost_unboost⟩

/-- One tick at rest, seen after n boosts. -/
def seen (n : ℕ) : Node := boost^[n] ![1, 0, 0, 0]

theorem seen_interval (n : ℕ) : interval (seen n) = -1 := by
  induction n with
  | zero => simp [seen, interval]
  | succ n ih =>
    have z : boost 0 = 0 := by funext i; fin_cases i <;> simp [boost]
    have h := boost_interval (seen n) 0
    rw [z, sub_zero, sub_zero] at h
    rw [seen, Function.iterate_succ_apply', ← seen, h, ih]

theorem seen_grows (n : ℕ) : (3 : ℤ) ^ n ≤ seen n 0 ∧ 0 ≤ seen n 1 ∧ 0 ≤ seen n 2 := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    have p : (0 : ℤ) < 3 ^ n := by positivity
    rw [seen, Function.iterate_succ_apply', ← seen]
    simp only [boost, pow_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **No fastest boost.** After n boosts the squared speed of something that was at rest is at least
    1 − 1/9ⁿ, in units of light speed, and still below 1. -/
theorem no_fastest_boost (n : ℕ) :
    1 - 1 / 9 ^ n ≤ ((seen n 1 : ℝ) ^ 2 + (seen n 2 : ℝ) ^ 2 + (seen n 3 : ℝ) ^ 2) / (seen n 0 : ℝ) ^ 2 ∧
      ((seen n 1 : ℝ) ^ 2 + (seen n 2 : ℝ) ^ 2 + (seen n 3 : ℝ) ^ 2) / (seen n 0 : ℝ) ^ 2 < 1 := by
  have i : -(seen n 0 : ℝ) ^ 2 + (seen n 1 : ℝ) ^ 2 + (seen n 2 : ℝ) ^ 2 + (seen n 3 : ℝ) ^ 2 = -1 := by
    exact_mod_cast seen_interval n
  have g : (3 : ℝ) ^ n ≤ seen n 0 := by exact_mod_cast (seen_grows n).1
  have p : (0 : ℝ) < 3 ^ n := by positivity
  have t : 0 < (seen n 0 : ℝ) := p.trans_le g
  have sq : (9 : ℝ) ^ n ≤ (seen n 0 : ℝ) ^ 2 := by
    rw [show (9 : ℝ) ^ n = (3 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact pow_le_pow_left₀ p.le g 2
  have e : ((seen n 1 : ℝ) ^ 2 + (seen n 2 : ℝ) ^ 2 + (seen n 3 : ℝ) ^ 2) / (seen n 0 : ℝ) ^ 2
      = 1 - 1 / (seen n 0 : ℝ) ^ 2 := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity)]; linarith
  rw [e]
  refine ⟨sub_le_sub_left (one_div_le_one_div_of_le (by positivity) sq) 1, ?_⟩
  have : 0 < 1 / (seen n 0 : ℝ) ^ 2 := by positivity
  linarith

/-- **Finitely many struts pick a frame.** If a finite set of struts looks the same after the boost, none
    of them has any extent in time. -/
theorem struts_pick_a_frame (S : Finset Node) (same : ∀ v ∈ S, boost v ∈ S) :
    ∀ v ∈ S, v 0 = 0 ∧ v 1 + v 2 = 0 := by
  have back : ∀ v ∈ S, unboost v ∈ S := fun v hv => by
    have im : S.image boost = S := Finset.eq_of_subset_of_card_le
      (fun u hu => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu; exact same x hx)
      (Finset.card_image_of_injective S boost_bijective.1).ge
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (im.symm ▸ hv)
    rwa [unboost_boost]
  have still : ∀ v ∈ S, v 0 = 0 := by
    intro v hv
    obtain ⟨m, hm, top⟩ := S.exists_max_image (fun u => |u 0|) ⟨v, hv⟩
    have a := top _ (same m hm)
    have b := top _ (back m hm)
    have s : boost m 0 + unboost m 0 = 6 * m 0 := by simp [boost, unboost]; ring
    have six : |6 * m 0| ≤ |m 0| + |m 0| := by rw [← s]; exact (abs_add_le _ _).trans (add_le_add a b)
    rw [abs_mul, show |(6 : ℤ)| = 6 by norm_num] at six
    have := top v hv
    have := abs_nonneg (v 0)
    exact abs_eq_zero.mp (by omega)
  intro v hv
  have h := still _ (same v hv)
  have := still v hv
  simp [boost] at h
  exact ⟨this, by omega⟩

/-- **So does every rule with finitely many terms.** Weights w on the struts, zero on all but finitely
    many, that are the same for both observers vanish on every strut with any extent in time. -/
theorem finite_rule_picks_a_frame (w : Node → ℝ) (few : (Function.support w).Finite)
    (same : ∀ v, w (boost v) = w v) (v : Node) (hv : v 0 ≠ 0) : w v = 0 := by
  by_contra h
  refine hv (struts_pick_a_frame few.toFinset (fun u hu => ?_) v (by simpa using h)).1
  simp only [Set.Finite.mem_toFinset, Function.mem_support] at hu ⊢
  rwa [same]

end QTS

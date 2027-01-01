/-
  QTS · ArrowOfTime
  Heat flow on a truss: the second law, and why it never runs backwards.
  Sections §62 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.SpeedLimit

open Real Filter Topology

namespace QTS

/-! ## §62 The arrow of time

The wave rule of §61 runs equally well in both directions. Heat does not. Let a quantity u (energy,
or probability) leak along struts: each tick, x gains w x y (u y − u x) from every neighbour y, with
w symmetric and at most all of a node's content leaving per tick.

* The total never changes (`heat_total`) and no node leaves the range of values already present
  (`heat_le`, `le_heat`).
* Σ f(u) never rises for any convex f (`heat_convex`). With f = u log u this is the second law:
  entropy never falls (`second_law`).
* If any strut joins unequal nodes, entropy strictly rises (`second_law_strict`), and the truss
  never returns to that state (`no_return`).

**What is assumed.** The leak rule is an input. It is not derived from the wave rule, and it could
not be derived without a further assumption, since that rule has no direction of time. What is shown
is that equal exchange along struts is enough; the truss's shape does not matter. -/

section Heat
variable {V : Type*} [Fintype V]

/-- One tick of heat flow. -/
def heat {R : Type*} [CommRing R] (w : V → V → R) (u : V → R) (x : V) : R :=
  u x + ∑ y, w x y * (u y - u x)

theorem heat_local {R : Type*} [CommRing R] (w : V → V → R) :
    IsLocal (fun x y => w x y ≠ 0) (heat w) := by
  intro p q x hx hy
  unfold heat
  rw [hx]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : w x y = 0
  · rw [h, zero_mul, zero_mul]
  · rw [hy y h]

/-- Nothing is lost. -/
theorem heat_total (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (u : V → ℝ) :
    ∑ x, heat w u x = ∑ x, u x := by
  unfold heat
  rw [Finset.sum_add_distrib]
  have h : ∑ x, ∑ y, w x y * (u y - u x) = -∑ x, ∑ y, w x y * (u y - u x) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hs y x]; ring
  linarith

variable [DecidableEq V]

/-- The share of y's content found at x after one tick. -/
def share (w : V → V → ℝ) (x y : V) : ℝ := w x y + if y = x then 1 - ∑ z, w x z else 0

theorem share_sum (w : V → V → ℝ) (x : V) : ∑ y, share w x y = 1 := by
  simp [share, Finset.sum_add_distrib]

theorem share_nonneg (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (h1 : ∀ x, ∑ y, w x y ≤ 1)
    (x y : V) : 0 ≤ share w x y := by
  unfold share
  have := hw x y; have := h1 x
  split_ifs <;> linarith

theorem share_symm (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (x y : V) :
    share w x y = share w y x := by
  unfold share
  by_cases h : y = x
  · rw [h]
  · rw [hs x y, ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- A tick replaces each value by an average of the old ones. -/
theorem heat_eq (w : V → V → ℝ) (u : V → ℝ) (x : V) : heat w u x = ∑ y, share w x y * u y := by
  simp only [heat, share, add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
  ring

theorem heat_le (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (h1 : ∀ x, ∑ y, w x y ≤ 1)
    (u : V → ℝ) (M : ℝ) (hu : ∀ y, u y ≤ M) (x : V) : heat w u x ≤ M := by
  rw [heat_eq]
  calc ∑ y, share w x y * u y ≤ ∑ y, share w x y * M :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (share_nonneg w hw h1 x y)
    _ = M := by rw [← Finset.sum_mul, share_sum, one_mul]

theorem le_heat (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (h1 : ∀ x, ∑ y, w x y ≤ 1)
    (u : V → ℝ) (M : ℝ) (hu : ∀ y, M ≤ u y) (x : V) : M ≤ heat w u x := by
  rw [heat_eq]
  calc M = ∑ y, share w x y * M := by rw [← Finset.sum_mul, share_sum, one_mul]
    _ ≤ ∑ y, share w x y * u y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (share_nonneg w hw h1 x y)

/-- Averaging over columns as well as rows. -/
theorem share_swap (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (g : V → ℝ) :
    ∑ x, ∑ y, share w x y * g y = ∑ y, g y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, Finset.sum_congr rfl fun x _ => share_symm w hs x y, share_sum, one_mul]

/-- The general second law: Σ f(u) never rises, for every convex f. -/
theorem heat_convex (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (h1 : ∀ x, ∑ y, w x y ≤ 1) (s : Set ℝ) (f : ℝ → ℝ) (hf : ConvexOn ℝ s f) (u : V → ℝ)
    (hu : ∀ x, u x ∈ s) : ∑ x, f (heat w u x) ≤ ∑ x, f (u x) := by
  rw [← share_swap w hs fun y => f (u y)]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [heat_eq]
  simpa only [smul_eq_mul] using
    hf.map_sum_le (fun y _ => share_nonneg w hw h1 x y) (share_sum w x) fun y _ => hu y

/-- Entropy −Σ u log u. -/
noncomputable def entropy (u : V → ℝ) : ℝ := ∑ x, Real.negMulLog (u x)

/-- The second law on any truss: entropy never falls. -/
theorem second_law (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (h1 : ∀ x, ∑ y, w x y ≤ 1) (u : V → ℝ) (hu : ∀ x, 0 ≤ u x) :
    entropy u ≤ entropy (heat w u) := by
  have h := heat_convex w hs hw h1 (Set.Ici 0) _ Real.strictConvexOn_mul_log.convexOn u hu
  simp only [entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- It strictly rises while any strut joins unequal nodes, if no node empties in one tick. -/
theorem second_law_strict (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (h1 : ∀ x, ∑ y, w x y < 1) (u : V → ℝ) (hu : ∀ x, 0 ≤ u x) (a b : V) (hab : 0 < w a b)
    (hne : u a ≠ u b) : entropy u < entropy (heat w u) := by
  have hP := share_nonneg w hw fun x => (h1 x).le
  have hJ : ∀ x, heat w u x * Real.log (heat w u x) ≤
      ∑ y, share w x y * (u y * Real.log (u y)) := fun x => by
    rw [heat_eq]
    simpa only [smul_eq_mul] using Real.strictConvexOn_mul_log.convexOn.map_sum_le
      (fun y _ => hP x y) (share_sum w x) fun y _ => hu y
  have hlt : heat w u a * Real.log (heat w u a) <
      ∑ y, share w a y * (u y * Real.log (u y)) := by
    refine lt_of_le_of_ne (hJ a) fun he => hne ?_
    rw [heat_eq] at he
    have := (Real.strictConvexOn_mul_log.map_sum_eq_iff' (fun y _ => hP a y) (share_sum w a)
      (fun y _ => hu y)).mp (by simpa only [smul_eq_mul] using he)
    have ha := this a (Finset.mem_univ _) (by
      have := hw a a; have := h1 a; simp only [share, ite_true]; linarith)
    have hb := this b (Finset.mem_univ _) (by
      have := hP a b
      have hba : b ≠ a := fun h => hne (by rw [h])
      simp only [share, ite_eq_right hba]; linarith)
    rw [ha, hb]
  have hsum := Finset.sum_lt_sum (fun x _ => hJ x) ⟨a, Finset.mem_univ _, hlt⟩
  rw [share_swap w hs fun y => u y * Real.log (u y)] at hsum
  simp only [entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- The arrow of time: a truss with any unequal strut never comes back to its present state. -/
theorem no_return (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (h1 : ∀ x, ∑ y, w x y < 1) (u : V → ℝ) (hu : ∀ x, 0 ≤ u x) (a b : V) (hab : 0 < w a b)
    (hne : u a ≠ u b) (n : ℕ) : (heat w)^[n + 1] u ≠ u := by
  have key : ∀ n, (∀ x, 0 ≤ (heat w)^[n + 1] u x) ∧ entropy u < entropy ((heat w)^[n + 1] u) := by
    intro n
    induction n with
    | zero => exact ⟨le_heat w hw (fun x => (h1 x).le) u 0 hu,
        second_law_strict w hs hw h1 u hu a b hab hne⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨le_heat w hw (fun x => (h1 x).le) _ 0 ih.1,
        ih.2.trans_le (second_law w hs hw (fun x => (h1 x).le) _ ih.1)⟩
  intro h
  have := (key n).2
  rw [h] at this
  exact lt_irrefl _ this

end Heat

/-! **Runs.** One unit of heat on a ring of 4 nodes, a quarter leaking along each strut. -/

/-- Heat on a ring after n ticks, starting with 1 at node 0. -/
def heatedRing (N : ℕ) (k : ℚ) (n : ℕ) : List ℚ :=
  (runArr (heat (ringStruts N k)) n (Vector.ofFn fun i => if i.val = 0 then 1 else 0)).toList

#guard heatedRing 4 (1 / 4) 1 = [1 / 2, 1 / 4, 0, 1 / 4]
#guard heatedRing 4 (1 / 4) 2 = [3 / 8, 1 / 4, 1 / 8, 1 / 4]
#guard (heatedRing 12 (1 / 4) 30).sum = 1

end QTS

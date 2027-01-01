/-
  QTS · CausalityChecker
  A program that decides whether a network has time loops, and dates its events.
  Sections §64 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.ShortRange

open Real Filter Topology

namespace QTS

/-! ## §64 A program that checks for time loops

§16 showed that a finite network has a time function exactly when it has no loops, without saying
how to tell. Here is how. Strike out every event that nothing remaining leads to, and repeat. After
as many rounds as there are events, nothing is left exactly when there were no loops
(`loopFree_iff`). The round in which an event goes is then its date, and every step runs from an
earlier date to a later one (`age_lt`).

So on a finite truss the order of time can be computed from the links alone. Whether the truss's
dynamics keeps it loop-free remains open (§16). -/

section Checker
variable {V : Type*} [Fintype V] [DecidableEq V] (step : V → V → Prop) [DecidableRel step]

/-- Keep only the events that some remaining event leads to. -/
def peel (S : Finset V) : Finset V := S.filter fun y => ∃ x ∈ S, step x y

/-- The checker. -/
def loopFree : Bool := decide ((peel step)^[Fintype.card V] Finset.univ = ∅)

/-- The number of rounds an event survives: its date. -/
def age (x : V) : ℕ :=
  ((Finset.range (Fintype.card V)).filter fun k => x ∈ (peel step)^[k] Finset.univ).card

omit [DecidableEq V] in
theorem loop_survives (n : ℕ) (x : V) (hx : Relation.TransGen step x x) :
    x ∈ (peel step)^[n] Finset.univ := by
  induction n generalizing x with
  | zero => exact Finset.mem_univ x
  | succ n ih =>
    rw [Function.iterate_succ_apply', peel, Finset.mem_filter]
    refine ⟨ih x hx, ?_⟩
    obtain ⟨y, hxy, hyx⟩ := Relation.TransGen.tail'_iff.mp hx
    exact ⟨y, ih y (Relation.TransGen.head' hyx hxy), hyx⟩

omit [DecidableEq V] in
theorem peel_card_lt (h : ∀ x, ¬ Relation.TransGen step x x) (S : Finset V) (hS : S.Nonempty) :
    (peel step S).card < S.card := by
  obtain ⟨t, ht⟩ := time_of_acyclic step h
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image t hS
  refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x, hx, ?_⟩)
  rintro ⟨y, hy, hyx⟩
  exact absurd (ht y x hyx) (not_lt.mpr (hmin y hy))

omit [DecidableEq V] in
theorem peel_card_le (h : ∀ x, ¬ Relation.TransGen step x x) (n : ℕ) :
    ((peel step)^[n] Finset.univ).card ≤ Fintype.card V - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ((peel step)^[n] Finset.univ).eq_empty_or_nonempty with he | hne
    · rw [he]; simp [peel]
    · have := peel_card_lt step h _ hne
      omega

/-- The checker is right: it answers true exactly when no chain of steps returns to its start. -/
theorem loopFree_iff : loopFree step = true ↔ ∀ x, ¬ Relation.TransGen step x x := by
  unfold loopFree
  rw [decide_eq_true_iff]
  constructor
  · intro h x hx
    have := loop_survives step (Fintype.card V) x hx
    rw [h] at this
    exact absurd this (Finset.notMem_empty x)
  · intro h
    have := peel_card_le step h (Fintype.card V)
    rw [Nat.sub_self] at this
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp this)

/-- The dates are right: when the checker passes, every step goes to a strictly later date. -/
theorem age_lt (h : loopFree step = true) (x y : V) (hxy : step x y) : age step x < age step y := by
  unfold loopFree at h
  rw [decide_eq_true_iff] at h
  set L : V → Finset ℕ := fun z =>
    (Finset.range (Fintype.card V)).filter fun k => z ∈ (peel step)^[k] Finset.univ with hL
  have next : ∀ k, x ∈ (peel step)^[k] Finset.univ → y ∈ (peel step)^[k] Finset.univ →
      y ∈ (peel step)^[k + 1] Finset.univ := fun k hx hy => by
    rw [Function.iterate_succ_apply', peel, Finset.mem_filter]
    exact ⟨hy, x, hx, hxy⟩
  have down : ∀ k z, z ∈ (peel step)^[k + 1] Finset.univ → z ∈ (peel step)^[k] Finset.univ :=
    fun k z hz => by
      rw [Function.iterate_succ_apply', peel, Finset.mem_filter] at hz
      exact hz.1
  have both : ∀ k, x ∈ (peel step)^[k] Finset.univ → y ∈ (peel step)^[k + 1] Finset.univ := by
    intro k
    induction k with
    | zero => exact fun hx => next 0 hx (Finset.mem_univ y)
    | succ k ih => exact fun hx => next (k + 1) hx (ih (down k x hx))
  have hsub : insert 0 ((L x).image Nat.succ) ⊆ L y := by
    intro k hk
    rw [Finset.mem_insert, Finset.mem_image] at hk
    rcases hk with rfl | ⟨j, hj, rfl⟩
    · simp only [hL, Finset.mem_filter, Finset.mem_range]
      exact ⟨Fintype.card_pos_iff.mpr ⟨y⟩, Finset.mem_univ y⟩
    · simp only [hL, Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hy := both j hj.2
      refine ⟨lt_of_le_of_ne hj.1 fun he => ?_, hy⟩
      rw [Nat.succ_eq_add_one] at he
      rw [he, h] at hy
      exact Finset.notMem_empty y hy
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Nat.succ_injective]
    at hc
  exact hc

end Checker

/-! **Runs.** -/

/-- Steps of a network of N events given as a list of pairs. -/
def steps (N : ℕ) (l : List (ℕ × ℕ)) (x y : Fin N) : Prop := (x.val, y.val) ∈ l

instance (N : ℕ) (l : List (ℕ × ℕ)) : DecidableRel (steps N l) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∈ l))

-- Two routes from event 0 to event 4, then the same network with a step back from 4 to 1.
#guard loopFree (steps 5 [(0, 1), (1, 2), (2, 4), (0, 3), (3, 4)])
#guard List.ofFn (age (steps 5 [(0, 1), (1, 2), (2, 4), (0, 3), (3, 4)])) = [1, 2, 3, 2, 4]
#guard !loopFree (steps 5 [(0, 1), (1, 2), (2, 4), (0, 3), (3, 4), (4, 1)])

end QTS

/-
  QTS · Causality
  Time function ⇔ no loops on a finite truss.
  Sections §16 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Gauge.U1Gauge

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §16 Causality: no closed timelike loops

A causal link carries a signal at speed ≤ c_L. If a global time function rises strictly along
every causal link, no chain of links returns to its start. On a finite truss the converse also
holds: having no loops is enough to build a time function (`time_iff_acyclic`). Whether the
truss's dynamics always keeps it loop-free (CJ-1, "lock-up") is an open conjecture. -/

theorem time_increases {V : Type*} (step : V → V → Prop) (t : V → ℝ)
    (ht : ∀ x y, step x y → t x < t y) {x y : V} (h : Relation.TransGen step x y) :
    t x < t y := by
  induction h with
  | single hxy => exact ht _ _ hxy
  | tail _ hyz ih => exact ih.trans (ht _ _ hyz)

theorem no_closed_causal_loop {V : Type*} (step : V → V → Prop) (t : V → ℝ)
    (ht : ∀ x y, step x y → t x < t y) (x : V) : ¬ Relation.TransGen step x x :=
  fun h => lt_irrefl _ (time_increases step t ht h)

/-- Signal speed bounds causality. A link of length ℓ crossed at speed c_L takes ℓ/c_L > 0,
    so arrival time beats departure time. -/
theorem link_delay_pos (ℓ cL : ℝ) (hℓ : 0 < ℓ) (hc : 0 < cL) (t₀ : ℝ) : t₀ < t₀ + ℓ / cL := by
  have : 0 < ℓ / cL := div_pos hℓ hc
  linarith

/-- On a finite network with no loops, counting each node's causal predecessors is a time
    function: every step goes strictly forward. -/
theorem time_of_acyclic {V : Type*} [Fintype V] (step : V → V → Prop)
    (hacyc : ∀ x, ¬ Relation.TransGen step x x) :
    ∃ t : V → ℝ, ∀ x y, step x y → t x < t y := by
  classical
  refine ⟨fun x => ((Finset.univ.filter fun z => Relation.TransGen step z x).card : ℝ), ?_⟩
  intro x y hxy
  have hsub : (Finset.univ.filter fun z => Relation.TransGen step z x) ⊂
      (Finset.univ.filter fun z => Relation.TransGen step z y) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simp [Relation.TransGen.single hxy], by simp [hacyc x]⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.tail hxy
  dsimp only
  exact_mod_cast Finset.card_lt_card hsub

/-- A finite network has a time function iff it has no loops. -/
theorem time_iff_acyclic {V : Type*} [Fintype V] (step : V → V → Prop) :
    (∃ t : V → ℝ, ∀ x y, step x y → t x < t y) ↔ ∀ x, ¬ Relation.TransGen step x x := by
  constructor
  · rintro ⟨t, ht⟩ x h
    have key : ∀ {a b}, Relation.TransGen step a b → t a < t b := by
      intro a b h
      induction h with
      | single hab => exact ht _ _ hab
      | tail _ hbc ih => exact ih.trans (ht _ _ hbc)
    exact lt_irrefl _ (key h)
  · exact time_of_acyclic step

end QTS

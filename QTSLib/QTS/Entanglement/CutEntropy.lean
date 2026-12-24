/-
  QTS · CutEntropy
  Cut weights: complement symmetry, subadditivity.
  Sections §9 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Throats.ThroatsAndStability

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §9 Strut entanglement (min-cut / Ryu–Takayanagi form)

Struts carry entanglement weights w. The entropy of a joint set A is the total weight of
struts crossing ∂A. -/

section Cut
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cutEntropy (w : V → V → ℝ) (A : Finset V) : ℝ :=
  ∑ x, ∑ y, if x ∈ A ∧ y ∉ A then w x y else 0

/-- Pure global state: S(A) = S(Aᶜ). -/
theorem cut_compl (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (A : Finset V) :
    cutEntropy w Aᶜ = cutEntropy w A := by
  unfold cutEntropy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hw y x]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

/-- Subadditivity: S(A ∪ B) ≤ S(A) + S(B). -/
theorem cut_subadditive (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (A B : Finset V) :
    cutEntropy w (A ∪ B) ≤ cutEntropy w A + cutEntropy w B := by
  unfold cutEntropy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have := hw x y
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hyA : y ∈ A <;>
    by_cases hyB : y ∈ B <;> simp [hxA, hxB, hyA, hyB] <;> linarith

theorem cut_nonneg (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (A : Finset V) :
    0 ≤ cutEntropy w A := by
  unfold cutEntropy
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs <;> simp [hw x y]

end Cut

end QTS

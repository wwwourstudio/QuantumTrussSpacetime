/-
  QTS · LengthsToTensor
  Strut lengths of a braced cell are a symmetric tensor.
  Section §77 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Targets.LinearGravity

open Real Filter Topology

namespace QTS

/-! ## §77 Why a tensor?

§69 assumed that small changes of strut lengths form a symmetric tensor field. Here that is derived
for a **braced** truss. Take a cell with a corner, struts along n directions from it, and a brace
between the ends of every two: a triangle, a tetrahedron, or in spacetime a 4-simplex with ten
struts. Any small changes of the squared lengths are given by exactly one symmetric tensor h, as
h(v, v) for the strut v (`lengths_fix_tensor`). Lengths and tensor are the same information.

Braces are needed. With axis struts alone a cell can shear without any strut changing length
(`unbraced_shears`), so a plain cubic truss cannot carry gravity as a tensor. QTS needs diagonals, as
in the even pattern of §73.

**What is assumed instead.** The truss is braced, and each cell is flat inside, as in Regge's
geometry (§2). -/

section LengthsToTensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Change of squared length of strut v under the tensor h. -/
def stretch (h : ι → ι → ℝ) (v : ι → ℝ) : ℝ := ∑ i, ∑ j, h i j * v i * v j

/-- Strut from the corner along direction i. -/
def axisStrut (i : ι) : ι → ℝ := Pi.single i 1

theorem stretch_axis (h : ι → ι → ℝ) (i : ι) : stretch h (axisStrut i) = h i i := by
  simp [stretch, axisStrut, Pi.single_apply]

theorem stretch_brace (h : ι → ι → ℝ) (i j : ι) :
    stretch h (axisStrut i - axisStrut j) = h i i + h j j - h i j - h j i := by
  simp [stretch, axisStrut, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Any changes s of the corner struts and d of the braces come from exactly one symmetric tensor. -/
theorem lengths_fix_tensor (s : ι → ℝ) (d : ι → ι → ℝ) (hd : ∀ i j, d i j = d j i) :
    ∃! h : ι → ι → ℝ, (∀ i j, h i j = h j i) ∧ (∀ i, stretch h (axisStrut i) = s i) ∧
      ∀ i j, i ≠ j → stretch h (axisStrut i - axisStrut j) = d i j := by
  refine ⟨fun i j => if i = j then s i else (s i + s j - d i j) / 2, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    by_cases h : i = j
    · simp [h]
    · simp only [h, Ne.symm h, ite_false, hd j i]; ring
  · intro i; simp [stretch_axis]
  · intro i j h
    rw [stretch_brace]
    simp only [h, Ne.symm h, ite_false, ite_true, hd j i]; ring
  · rintro h ⟨sym, ax, br⟩
    funext i j
    by_cases e : i = j
    · subst e; simpa [stretch_axis] using ax i
    · have := br i j e
      rw [stretch_brace, ← stretch_axis h i, ← stretch_axis h j, ax, ax, sym j i] at this
      simp only [e, ite_false]; linarith

/-- Without braces a cell can shear while every strut keeps its length. -/
theorem unbraced_shears (i j : ι) (hij : i ≠ j) :
    ∃ h : ι → ι → ℝ, (∀ a b, h a b = h b a) ∧ h ≠ 0 ∧ ∀ a, stretch h (axisStrut a) = 0 := by
  refine ⟨fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0, ?_, ?_, ?_⟩
  · intro a b; simp only [and_comm, or_comm]
  · intro h; have := congrFun (congrFun h i) j; simp at this
  · intro a
    rw [stretch_axis, ite_eq_right]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hij (h1.symm.trans h2)
    · exact hij (h2.symm.trans h1)

end LengthsToTensor

end QTS

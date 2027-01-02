/-
  QTS · Light keeps its direction of swing
  The light of the truss is never twisted on its way.
  Section §112 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.Electromagnetism

open Real

namespace QTS

/-! ## §112 Light keeps its direction of swing

Some measurements hint that the oldest light in the sky has been turned by about a quarter of a degree on its way to us. What
does the light of §84 do?

It is never turned: `light_is_not_twisted`. Each part of the field obeys the same wave rule, so a wave that swings in one
direction goes on doing so, for every colour and any distance.

So if the hint is confirmed, the rule of §84 is incomplete: a new field would have to act on light. The hint is not settled. Its
error is set by how well the telescopes' own angles are known.

What is assumed. Empty space, the rule of §84, and a truss whose rule is the same everywhere. -/

namespace StraightLight

/-- A wave that is zero during the first two ticks is zero for ever after. -/
theorem nothing_from_nothing (w : Fin 4 → ℝ) (w0 : w 0 ≠ 0) (q : Node → ℝ)
    (wave : ∀ x, ∑ i, w i * back i (ahead i q) x = 0) (start : ∀ x : Node, x 0 = 0 ∨ x 0 = 1 → q x = 0) (n : ℕ) :
    ∀ x : Node, x 0 = n ∨ x 0 = n + 1 → q x = 0 := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    have next : ∀ x : Node, x 0 = n + 1 + 1 → q x = 0 := by
      intro x hx
      have h := wave (x - Pi.single 0 1)
      have side : ∀ i : Fin 3, back i.succ (ahead i.succ q) (x - Pi.single 0 1) = 0 := by
        intro i
        have z : ∀ y : Node, y 0 = n + 1 → q y = 0 := fun y hy => ih y (Or.inr hy)
        simp only [back, ahead]
        rw [z _ (by simp [hx]), z _ (by simp [hx]), z _ (by simp [hx]), z _ (by simp [hx])]; simp
      rw [Fin.sum_univ_succ] at h
      simp only [side, mul_zero, Finset.sum_const_zero, add_zero, mul_eq_zero, w0, false_or] at h
      simp only [back, ahead, sub_add_cancel] at h
      rw [ih (x - Pi.single 0 1) (Or.inr (by simp [hx])), ih (x - Pi.single 0 1 - Pi.single 0 1) (Or.inl (by simp [hx]))] at h
      linarith
    intro x hx
    rcases hx with hx | hx
    · exact ih x (Or.inr (by push_cast at hx; exact hx))
    · exact next x (by push_cast at hx; exact hx)

/-- **Light keeps its direction of swing.** Let light in empty space swing along a fixed direction e during two ticks: its
    parts are A j = e j · q. Then it swings along e at every later tick, whatever its colour and however far it runs. So
    the light of §84 is never twisted on its way. -/
theorem light_is_not_twisted (w : Fin 4 → ℝ) (w0 : w 0 ≠ 0) (A : Fin 4 → Node → ℝ) (q : Node → ℝ) (e : Fin 4 → ℝ)
    (choice : ∀ x, ∑ i, w i * back i (A i) x = 0) (empty : ∀ j x, current w A j x = 0)
    (wave : ∀ x, ∑ i, w i * back i (ahead i q) x = 0) (start : ∀ j (x : Node), x 0 = 0 ∨ x 0 = 1 → A j x = e j * q x)
    (j : Fin 4) (x : Node) (later : 0 ≤ x 0) : A j x = e j * q x := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le later
  refine sub_eq_zero.mp (nothing_from_nothing w w0 (fun y => A j y - e j * q y) (fun y => ?_)
    (fun y hy => sub_eq_zero.mpr (start j y hy)) n x (Or.inl (by simpa using hn)))
  have a := light_is_maxwell w A choice j y
  rw [empty] at a
  have b := wave y
  have : ∑ i, w i * back i (ahead i fun y => A j y - e j * q y) y
      = ∑ i, w i * back i (ahead i (A j)) y - e j * ∑ i, w i * back i (ahead i q) y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [back, ahead]; ring
  rw [this, ← a, b]; ring

end StraightLight

end QTS

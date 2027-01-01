/-
  QTS · Electromagnetism
  Electric and magnetic fields on the truss.
  Section §84 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.EveryGeometry

open Real Filter Topology

namespace QTS

/-! ## §84 Electric and magnetic fields

Earlier sections treat light as a wave of one number. Real light is made of electric and magnetic
fields. Here every strut of a cubic truss in spacetime carries a number A, and the field F of a face
is what is left over on going round it. This is lattice gauge theory, worked out in Lean.

* Half of Maxwell's equations need no physics: going round all faces of a cube gives zero
  (`no_monopoles`). That is Faraday's law and the absence of magnetic charge.
* Changing A by a difference changes no field (`gauge_invisible`), like relabelling in §78.
* The other half says that the flow of F out of a node is the current there. Then charge is conserved
  (`charge_conserved`).
* With the usual choice of A, each part of it obeys the wave rule of light (`light_is_maxwell`), so
  the lag of §68 holds for real light too.

**What is assumed.** Each strut carries one number, and the field equation is the simplest one that
gauge changes leave alone. The strength of electric charge is not predicted. Photons need the quantum
version (§15). -/

section Electromagnetism

/-- A node of the spacetime truss: a tick and three coordinates. -/
abbrev Node := Fin 4 → ℤ

/-- Difference along a strut, looking ahead. -/
def ahead (i : Fin 4) (f : Node → ℝ) (x : Node) : ℝ := f (x + Pi.single i 1) - f x

/-- Difference along a strut, looking back. -/
def back (i : Fin 4) (f : Node → ℝ) (x : Node) : ℝ := f x - f (x - Pi.single i 1)

theorem ahead_comm (i j : Fin 4) (f : Node → ℝ) (x : Node) :
    ahead i (ahead j f) x = ahead j (ahead i f) x := by
  simp only [ahead, add_right_comm x (Pi.single i 1) (Pi.single j 1)]; ring

theorem back_comm (i j : Fin 4) (f : Node → ℝ) (x : Node) :
    back i (back j f) x = back j (back i f) x := by
  simp only [back, sub_right_comm x (Pi.single i 1) (Pi.single j 1)]; ring

theorem back_ahead (i j : Fin 4) (f : Node → ℝ) (x : Node) :
    back i (ahead j f) x = ahead j (back i f) x := by
  simp only [back, ahead, add_sub_right_comm x (Pi.single j 1) (Pi.single i 1)]; ring

/-- The field of the face spanned by directions i and j. -/
def field (A : Fin 4 → Node → ℝ) (i j : Fin 4) (x : Node) : ℝ := ahead i (A j) x - ahead j (A i) x

/-- Going round all faces of a cube gives zero: Faraday's law, and no magnetic charge. -/
theorem no_monopoles (A : Fin 4 → Node → ℝ) (i j k : Fin 4) (x : Node) :
    ahead i (field A j k) x + ahead j (field A k i) x + ahead k (field A i j) x = 0 := by
  have h1 := ahead_comm i j (A k) x
  have h2 := ahead_comm j k (A i) x
  have h3 := ahead_comm k i (A j) x
  simp only [field, ahead] at *
  linarith

/-- Changing A by a difference changes no field. -/
theorem gauge_invisible (A : Fin 4 → Node → ℝ) (c : Node → ℝ) (i j : Fin 4) (x : Node) :
    field (fun k y => A k y + ahead k c y) i j x = field A i j x := by
  have h := ahead_comm i j c x
  simp only [field, ahead] at *
  linarith

/-- Current at a node: the flow of the field out of it, direction i counted with
    weight w i. Light has w = (−1/λ, 1, 1, 1), where λ is the tick number. -/
def current (w : Fin 4 → ℝ) (A : Fin 4 → Node → ℝ) (j : Fin 4) (x : Node) : ℝ :=
  ∑ i, w i * back i (field A i j) x

/-- Charge is conserved. -/
theorem charge_conserved (w : Fin 4 → ℝ) (A : Fin 4 → Node → ℝ) (x : Node) :
    ∑ j, w j * back j (current w A j) x = 0 := by
  have e : ∀ j, back j (current w A j) x = ∑ i, w i * back j (back i (field A i j)) x := fun j => by
    simp only [current, back, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have anti : ∀ i j, back j (back i (field A i j)) x = -back i (back j (field A j i)) x :=
    fun i j => by
      rw [back_comm j i]; simp only [back, field]; ring
  have h : ∑ j, w j * back j (current w A j) x = -∑ j, w j * back j (current w A j) x := by
    simp only [e, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [anti i j]; ring
  linarith

/-- With the usual choice of A, every part of it obeys the wave rule of light: in empty space the
    double difference in time equals the sum of the double differences in space. -/
theorem light_is_maxwell (w : Fin 4 → ℝ) (A : Fin 4 → Node → ℝ)
    (choice : ∀ x, ∑ i, w i * back i (A i) x = 0) (j : Fin 4) (x : Node) :
    current w A j x = ∑ i, w i * back i (ahead i (A j)) x := by
  have h : ∑ i, w i * back i (ahead j (A i)) x = 0 := by
    have e : ∑ i, w i * back i (ahead j (A i)) x
        = (∑ i, w i * back i (A i) (x + Pi.single j 1)) - ∑ i, w i * back i (A i) x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [back_ahead, ahead]; ring
    rw [e, choice, choice, sub_zero]
  rw [← sub_zero (∑ i, w i * back i (ahead i (A j)) x), ← h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [back, field]; ring

end Electromagnetism

end QTS

/-
  QTS · LightStruts
  The 45° members that carry light fix the geometry, and the speed, of gravity.
  Section §82 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.OneGeometry

open Real Filter Topology

namespace QTS

/-! ## §82 The 45° members

A member that covers as much time as distance stands at 45° in spacetime and has zero length. It
carries light. In a braced cell of spacetime the diagonals between the time strut and the space
struts are of this kind (`diagonal_is_light`).

These members settle what §80 left open. Gravity has one geometry (`one_geometry`). If the 45°
members have zero length in it too, then up to its strength it is the geometry of light
(`light_fixes_geometry`), and the rule is Einstein's, with gravity moving at the speed of light
(`light_fixes_gravity`). Cube symmetry is not needed, nor is a measured speed.

So on a truss where gravity and light share the same 45° members, their equal speed is a prediction.
GW170817 agrees with it to about 10⁻¹⁵.

**45° members make the light rule.** Along one line of struts, suppose each difference across a 45°
member is handed on unchanged to the next. That is exactly the massless wave rule
(`light_from_diagonals`), and the pattern then runs for ever at one strut per tick without changing
shape (`light_keeps_shape`). Light is made where a source pushes on the struts, and adds up along the
45° lines (`light_made_by_source`, `light_is_sum_of_sources`). A mass spoils it
(`mass_breaks_light`). This is proved for one line; in
three dimensions the cubic pattern lags a little (§68).

Triangulated gravity with light struts was studied by Kheyfets, LaFave, Miller and Wheeler
("null-strut calculus", 1988–1990).

**What is assumed instead.** One truss for both: 45° members in every direction, with zero length for
gravity as for light. -/

section LightStruts

/-- A member that covers as much time as distance (c = 1). -/
def IsLightStrut (n : Fin 4 → ℝ) : Prop := n 0 ^ 2 = n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2

/-- The diagonal between the time strut and a space strut of a cell is a light strut. -/
theorem diagonal_is_light (i : Fin 4) (hi : i ≠ 0) :
    IsLightStrut (axisStrut i - axisStrut (0 : Fin 4)) := by
  fin_cases i <;> simp_all [IsLightStrut, axisStrut]

/-- A light strut has zero length, and only light struts have. -/
theorem light_strut_iff (n : Fin 4 → ℝ) : IsLightStrut n ↔ mdot n n = 0 := by
  simp only [IsLightStrut, mdot, sgn, Fin.sum_univ_four]
  simp
  constructor <;> intro h <;> linarith

/-- A geometry in which every light strut has zero length is that of light, up to one factor. -/
theorem light_fixes_geometry (g : Fin 4 → Fin 4 → ℝ) (sym : ∀ i j, g i j = g j i)
    (light : ∀ n, IsLightStrut n → ∑ i, ∑ j, g i j * n i * n j = 0) (i j : Fin 4) :
    g i j = -g 0 0 * eta i j := by
  have a1 := light ![1, 1, 0, 0] (by simp [IsLightStrut])
  have b1 := light ![1, -1, 0, 0] (by simp [IsLightStrut])
  have a2 := light ![1, 0, 1, 0] (by simp [IsLightStrut])
  have b2 := light ![1, 0, -1, 0] (by simp [IsLightStrut])
  have a3 := light ![1, 0, 0, 1] (by simp [IsLightStrut])
  have b3 := light ![1, 0, 0, -1] (by simp [IsLightStrut])
  have d12 := light ![5, 3, 4, 0] (by simp [IsLightStrut]; norm_num)
  have d13 := light ![5, 3, 0, 4] (by simp [IsLightStrut]; norm_num)
  have d23 := light ![5, 0, 3, 4] (by simp [IsLightStrut]; norm_num)
  simp [Fin.sum_univ_four, sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2]
    at a1 b1 a2 b2 a3 b3 d12 d13 d23
  fin_cases i <;> fin_cases j <;>
    simp [eta, sgn, sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2] <;> linarith

/-- Gravity from the truss. A rule with two differences that comes from an energy, ignores
    relabelling, and gives the 45° members zero length is Einstein's linear rule at the speed of
    light. Only its strength K is free. -/
theorem light_fixes_gravity (R : TrussRule)
    (light : ∀ u p v, IsLightStrut (vol u p v) → R.Q u u p p v v = 0) :
    ∃ K : ℝ, ∀ u p v, R.Q u u p p v v
      = K * pair (fun i j => u i * u j) (einstein.op p fun i j => v i * v j) := by
  obtain ⟨g, sym, h⟩ := one_geometry R
  have a1 := light ![1, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] (by simp [IsLightStrut, vol])
  have b1 := light ![1, -1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] (by simp [IsLightStrut, vol])
  have a2 := light ![1, 0, 1, 0] ![0, 1, 0, 0] ![0, 0, 0, 1] (by simp [IsLightStrut, vol])
  have b2 := light ![1, 0, -1, 0] ![0, 1, 0, 0] ![0, 0, 0, 1] (by simp [IsLightStrut, vol])
  have a3 := light ![1, 0, 0, 1] ![0, 1, 0, 0] ![0, 0, 1, 0] (by simp [IsLightStrut, vol])
  have b3 := light ![1, 0, 0, -1] ![0, 1, 0, 0] ![0, 0, 1, 0] (by simp [IsLightStrut, vol])
  have d12 := light ![0, -4, -3, 0] ![1, 3, 1, 0] ![0, 0, 0, 1]
    (by simp [IsLightStrut, vol]; norm_num)
  have d13 := light ![0, -4, 0, 3] ![1, 3, 0, -1] ![0, 0, 1, 0]
    (by simp [IsLightStrut, vol]; norm_num)
  have d23 := light ![0, 0, 4, 3] ![1, 0, 1, 2] ![0, 1, 0, 0]
    (by simp [IsLightStrut, vol]; norm_num)
  simp [h, Fin.sum_univ_four, vol, sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2]
    at a1 b1 a2 b2 a3 b3 d12 d13 d23
  have z01 : g 0 1 = 0 := by linarith
  have z02 : g 0 2 = 0 := by linarith
  have z03 : g 0 3 = 0 := by linarith
  have e1 : g 1 1 = -g 0 0 := by linarith
  have e2 : g 2 2 = -g 0 0 := by linarith
  have e3 : g 3 3 = -g 0 0 := by linarith
  have z12 : g 1 2 = 0 := by linarith
  have z13 : g 1 3 = 0 := by linarith
  have z23 : g 2 3 = 0 := by linarith
  refine ⟨-2 * g 0 0, fun u p v => ?_⟩
  rw [h, einstein_volumes]
  simp only [Fin.sum_univ_four, sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2, z01, z02, z03,
    z12, z13, z23, e1, e2, e3]
  ring

/-- Difference across the 45° member that runs from (t, x − 1) to (t + 1, x). -/
def acrossDiagonal (q : ℤ → ℤ → ℝ) (t x : ℤ) : ℝ := q (t + 1) x - q t (x - 1)

/-- Passing differences along 45° members unchanged is the same as the massless wave rule. -/
theorem light_from_diagonals (q : ℤ → ℤ → ℝ) :
    (∀ t x, acrossDiagonal q t x = acrossDiagonal q (t - 1) (x + 1)) ↔
      ∀ t x, q (t + 1) x = q t (x + 1) + q t (x - 1) - q (t - 1) x := by
  refine forall_congr' fun t => forall_congr' fun x => ?_
  unfold acrossDiagonal
  rw [sub_add_cancel, add_sub_cancel_right]
  constructor <;> intro h <;> linarith

/-- Such a pattern keeps its shape for ever, moving one strut per tick. -/
theorem light_keeps_shape (q : ℤ → ℤ → ℝ)
    (rule : ∀ t x, q (t + 1) x = q t (x + 1) + q t (x - 1) - q (t - 1) x) (n : ℕ) (t x : ℤ) :
    acrossDiagonal q (t + n) x = acrossDiagonal q t (x + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [(light_from_diagonals q).mpr rule, show t + ((n + 1 : ℕ) : ℤ) - 1 = t + n by push_cast; ring,
      ih]
    congr 1; push_cast; ring

/-- With a mass the pattern is not handed on unchanged, wherever the field is not zero. -/
theorem mass_breaks_light (q : ℤ → ℤ → ℝ) (m : ℝ) (hm : m ≠ 0)
    (rule : ∀ t x, q (t + 1) x = q t (x + 1) + q t (x - 1) - q (t - 1) x - m * q t x) (t x : ℤ)
    (hq : q t x ≠ 0) : acrossDiagonal q t x ≠ acrossDiagonal q (t - 1) (x + 1) := by
  unfold acrossDiagonal
  rw [sub_add_cancel, add_sub_cancel_right, rule]
  intro h
  exact mul_ne_zero hm hq (by linarith)

/-- How light is made. Where a source s pushes on the struts, the difference across the 45° member
    there changes by exactly s. Nowhere else does it change. -/
theorem light_made_by_source (q s : ℤ → ℤ → ℝ)
    (rule : ∀ t x, q (t + 1) x = q t (x + 1) + q t (x - 1) - q (t - 1) x + s t x) (t x : ℤ) :
    acrossDiagonal q t x = acrossDiagonal q (t - 1) (x + 1) + s t x := by
  unfold acrossDiagonal
  rw [sub_add_cancel, add_sub_cancel_right, rule]
  ring

/-- Light on a 45° line is what came in along that line plus what sources on it added. -/
theorem light_is_sum_of_sources (q s : ℤ → ℤ → ℝ)
    (rule : ∀ t x, q (t + 1) x = q t (x + 1) + q t (x - 1) - q (t - 1) x + s t x) (n : ℕ)
    (t x : ℤ) : acrossDiagonal q (t + n) x
      = acrossDiagonal q t (x + n) + ∑ k ∈ Finset.range n, s (t + n - k) (x + k) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have h := ih (t + 1)
    have e : t + 1 + (n : ℤ) = t + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, light_made_by_source q s rule (t + 1) (x + n), add_sub_cancel_right] at h
    rw [h, Finset.sum_range_succ]
    have e1 : t + ((n + 1 : ℕ) : ℤ) - n = t + 1 := by push_cast; ring
    have e2 : x + (n : ℤ) + 1 = x + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2]
    ring

end LightStruts

end QTS

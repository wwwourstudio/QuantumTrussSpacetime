/-
  QTS · OneGeometry
  Any energy rule that ignores relabelling carries one geometry, and so one gravity speed.
  Section §80 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.WhyEnergy

open Real Filter Topology

namespace QTS

/-! ## §80 Why one speed?

§69 assumed that space and time directions share one speed c, and that all directions are alike. Drop
both. Take **any** rule for a symmetric tensor with two differences, with every direction free to
behave in its own way (`TrussRule`). Ask only that it comes from an energy and ignores relabelling.

* Of its many possible numbers, ten survive, and they form one symmetric 4×4 grid g
  (`one_geometry`): a single geometry, shared by everything gravity does.
* Within space only one number survives, however the diagonals run (`space_is_even`).
* On a truss with the symmetry of a cube and no preferred direction of time, two survive
  (`cube_geometry`). So gravity has the same speed in every direction, though the truss does not
  look the same in every direction.
* If the two have opposite signs, as they must for waves to travel, the rule is Einstein's, with time
  measured in units of gravity's own speed (`einstein_from_any_rule`).

What remains is one number: is gravity's speed that of light? If gravity waves run on the truss with
the same ticks, they obey exactly the wave rule of light, with the same lag (`gravity_wave_rule`).
Their tick numbers agree exactly when their waves do (`same_waves_same_tick`). Observation says that
they agree to about 10⁻¹⁵ (GW170817).

**What is assumed instead.** Two differences only, which is the leading behaviour of long waves; cube
symmetry; no preferred direction of time; and the one measured fact that gravity and light keep
pace. -/

section OneGeometry

abbrev V4 := Fin 4 → ℝ

/-- Any rule with two differences. `Q u u' p p' v v'` is the push along the tensor u⊗u' made by the
    strain v⊗v' of a wave with momentum p = p'. Nothing is assumed about directions. -/
structure TrussRule where
  Q : V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ
  s1 : ∀ u u' p p' v v', Q u u' p p' v v' = Q u' u p p' v v'
  s2 : ∀ p p' u u' v v', Q u u' p p' v v' = Q u u' p' p v v'
  s3 : ∀ v v' u u' p p', Q u u' p p' v v' = Q u u' p p' v' v
  /-- it comes from an energy -/
  energy : ∀ u u' p p' v v', Q u u' p p' v v' = Q v v' p p' u u'
  /-- it ignores relabelling, v⊗v' = p⊗ξ + ξ⊗p -/
  blind : ∀ u u' p ξ, Q u u' p p p ξ = 0

namespace TrussRule
variable (R : TrussRule)

theorem blind3 (u u' a b c l : V4) :
    R.Q u u' a b c l + R.Q u u' b c a l + R.Q u u' c a b l = 0 := by
  have h1 := R.blind u u' (a + b + c) l
  have h2 := R.blind u u' (a + b) l
  have h3 := R.blind u u' (b + c) l
  have h4 := R.blind u u' (a + c) l
  have a1 := R.blind u u' a l
  have a2 := R.blind u u' b l
  have a3 := R.blind u u' c l
  simp only [map_add, LinearMap.add_apply, R.s2 b a, R.s2 c a, R.s2 c b] at h1 h2 h3 h4
  rw [R.s2 c a]
  linarith

/-- The rule made alternating in each triple of vectors. -/
noncomputable def alt (x1 x2 x3 y1 y2 y3 : V4) : ℝ :=
    R.Q x1 y1 x2 y2 x3 y3 - R.Q x1 y1 x2 y3 x3 y2 - R.Q x1 y2 x2 y1 x3 y3
    + R.Q x1 y2 x2 y3 x3 y1 + R.Q x1 y3 x2 y1 x3 y2 - R.Q x1 y3 x2 y2 x3 y1
    - R.Q x1 y1 x3 y2 x2 y3 + R.Q x1 y1 x3 y3 x2 y2 + R.Q x1 y2 x3 y1 x2 y3
    - R.Q x1 y2 x3 y3 x2 y1 - R.Q x1 y3 x3 y1 x2 y2 + R.Q x1 y3 x3 y2 x2 y1
    - R.Q x2 y1 x1 y2 x3 y3 + R.Q x2 y1 x1 y3 x3 y2 + R.Q x2 y2 x1 y1 x3 y3
    - R.Q x2 y2 x1 y3 x3 y1 - R.Q x2 y3 x1 y1 x3 y2 + R.Q x2 y3 x1 y2 x3 y1
    + R.Q x2 y1 x3 y2 x1 y3 - R.Q x2 y1 x3 y3 x1 y2 - R.Q x2 y2 x3 y1 x1 y3
    + R.Q x2 y2 x3 y3 x1 y1 + R.Q x2 y3 x3 y1 x1 y2 - R.Q x2 y3 x3 y2 x1 y1
    + R.Q x3 y1 x1 y2 x2 y3 - R.Q x3 y1 x1 y3 x2 y2 - R.Q x3 y2 x1 y1 x2 y3
    + R.Q x3 y2 x1 y3 x2 y1 + R.Q x3 y3 x1 y1 x2 y2 - R.Q x3 y3 x1 y2 x2 y1
    - R.Q x3 y1 x2 y2 x1 y3 + R.Q x3 y1 x2 y3 x1 y2 + R.Q x3 y2 x2 y1 x1 y3
    - R.Q x3 y2 x2 y3 x1 y1 - R.Q x3 y3 x2 y1 x1 y2 + R.Q x3 y3 x2 y2 x1 y1

/-- Energy and relabelling make the rule alternating: it sees only the volume spanned by
    u, p and v. -/
theorem push_eq_alt (u p v : V4) : R.Q u u p p v v = R.alt u p v u p v / 18 := by
  have h0 := R.blind3 p p u u v v
  have h1 := R.energy p p u u v v
  have h2 := R.energy p p u v u v
  have h3 := R.blind3 p p u v v u
  have h4 := R.energy p p v v u u
  have h5 := R.blind3 p u p u v v
  have h6 := R.energy p u p u v v
  have h7 := R.energy p u p v u v
  have h8 := R.blind3 p u p v v u
  have h9 := R.energy p u u v p v
  have h10 := R.blind3 p u u v v p
  have h11 := R.blind3 p v p u u v
  have h12 := R.energy p v p u u v
  have h13 := R.blind3 p v p u v u
  have h14 := R.energy p v p v u u
  have h15 := R.blind3 p v u u v p
  have h16 := R.blind3 u u p p v v
  have h17 := R.energy u u p p v v
  have h18 := R.blind3 u u p v v p
  have h19 := R.blind3 u v p p u v
  simp only [R.s1 p u, R.s2 p u, R.s2 v u, R.s2 v p,
    R.s3 p u, R.s3 v u, R.s3 v p] at *
  unfold alt
  simp only [R.s1 p u, R.s1 v u, R.s1 v p, R.s2 p u, R.s2 v u, R.s2 v p,
    R.s3 p u, R.s3 v u, R.s3 v p]
  linarith

end TrussRule

/-- Volumes of the boxes spanned by u, p, v, with one direction left out. -/
def vol (u p v : V4) : Fin 4 → ℝ :=
  ![u 1 * (p 2 * v 3 - p 3 * v 2) - u 2 * (p 1 * v 3 - p 3 * v 1) + u 3 * (p 1 * v 2 - p 2 * v 1),
    u 0 * (p 2 * v 3 - p 3 * v 2) - u 2 * (p 0 * v 3 - p 3 * v 0) + u 3 * (p 0 * v 2 - p 2 * v 0),
    u 0 * (p 1 * v 3 - p 3 * v 1) - u 1 * (p 0 * v 3 - p 3 * v 0) + u 3 * (p 0 * v 1 - p 1 * v 0),
    u 0 * (p 1 * v 2 - p 2 * v 1) - u 1 * (p 0 * v 2 - p 2 * v 0) + u 2 * (p 0 * v 1 - p 1 * v 0)]

/-- A value on the box that leaves out direction e. -/
def onBox (T : V4 → V4 → V4 → ℝ) : Fin 4 → ℝ :=
  let b : Fin 4 → V4 := fun i => Pi.single i 1
  ![T (b 1) (b 2) (b 3), T (b 0) (b 2) (b 3), T (b 0) (b 1) (b 3), T (b 0) (b 1) (b 2)]

/-- A quantity linear in each of three vectors and zero when two agree depends on them only through
    the volumes. -/
theorem volumes_suffice (T : V4 → V4 → V4 → ℝ)
    (a1 : ∀ x y z w, T (x + y) z w = T x z w + T y z w)
    (c1 : ∀ (c : ℝ) x z w, T (c • x) z w = c * T x z w)
    (a2 : ∀ x y z w, T z (x + y) w = T z x w + T z y w)
    (c2 : ∀ (c : ℝ) x z w, T z (c • x) w = c * T z x w)
    (a3 : ∀ x y z w, T z w (x + y) = T z w x + T z w y)
    (c3 : ∀ (c : ℝ) x z w, T z w (c • x) = c * T z w x)
    (z1 : ∀ x z, T x x z = 0) (z2 : ∀ x z, T z x x = 0) (z3 : ∀ x z, T x z x = 0) (u p v : V4) :
    T u p v = ∑ e, vol u p v e * onBox T e := by
  have r1 : ∀ x y z, T y x z = -T x y z := fun x y z => by
    have := z1 (x + y) z
    rw [a1, a2, a2, z1, z1] at this; linarith
  have r2 : ∀ x y z, T x z y = -T x y z := fun x y z => by
    have := z2 (y + z) x
    rw [a2, a3, a3, z2, z2] at this; linarith
  have r3 : ∀ x y z, T z y x = -T x y z := fun x y z => by
    have := z3 (x + z) y
    rw [a1, a3, a3, z3, z3] at this; linarith
  have r4 : ∀ x y z, T y z x = T x y z := fun x y z => by rw [r2, r1, neg_neg]
  have r5 : ∀ x y z, T z x y = T x y z := fun x y z => by rw [r1, r2, neg_neg]
  have ex : ∀ x : V4, x = x 0 • (Pi.single 0 1 : V4) + x 1 • (Pi.single 1 1 : V4)
      + x 2 • (Pi.single 2 1 : V4) + x 3 • (Pi.single 3 1 : V4) := fun x => by
    funext i; fin_cases i <;> simp
  set b : Fin 4 → V4 := fun i => Pi.single i 1 with hb
  have ex' : ∀ x : V4, x = x 0 • b 0 + x 1 • b 1 + x 2 • b 2 + x 3 • b 3 := ex
  have key : T u p v = T (u 0 • b 0 + u 1 • b 1 + u 2 • b 2 + u 3 • b 3)
      (p 0 • b 0 + p 1 • b 1 + p 2 • b 2 + p 3 • b 3)
      (v 0 • b 0 + v 1 • b 1 + v 2 • b 2 + v 3 • b 3) := by rw [← ex' u, ← ex' p, ← ex' v]
  rw [key]
  simp only [a1, a2, a3, c1, c2, c3, z1, z2, z3,
    r1 (b 0) (b 1) (b 2), r2 (b 0) (b 1) (b 2), r3 (b 0) (b 1) (b 2), r4 (b 0) (b 1) (b 2), r5 (b 0) (b 1) (b 2),
    r1 (b 0) (b 1) (b 3), r2 (b 0) (b 1) (b 3), r3 (b 0) (b 1) (b 3), r4 (b 0) (b 1) (b 3), r5 (b 0) (b 1) (b 3),
    r1 (b 0) (b 2) (b 3), r2 (b 0) (b 2) (b 3), r3 (b 0) (b 2) (b 3), r4 (b 0) (b 2) (b 3), r5 (b 0) (b 2) (b 3),
    r1 (b 1) (b 2) (b 3), r2 (b 1) (b 2) (b 3), r3 (b 1) (b 2) (b 3), r4 (b 1) (b 2) (b 3), r5 (b 1) (b 2) (b 3)]
  simp only [Fin.sum_univ_four, vol, onBox, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

namespace TrussRule
variable (R : TrussRule)

theorem alt_left (u p v y1 y2 y3 : V4) :
    R.alt u p v y1 y2 y3 = ∑ e, vol u p v e * onBox (fun a b c => R.alt a b c y1 y2 y3) e := by
  refine volumes_suffice (fun a b c => R.alt a b c y1 y2 y3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u p v <;>
    intros <;> simp only [alt, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] <;> ring

theorem alt_right (u p v x1 x2 x3 : V4) :
    R.alt x1 x2 x3 u p v = ∑ e, vol u p v e * onBox (fun a b c => R.alt x1 x2 x3 a b c) e := by
  refine volumes_suffice (fun a b c => R.alt x1 x2 x3 a b c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u p v <;>
    intros <;> simp only [alt, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] <;> ring

end TrussRule

/-- One geometry. Whatever the truss looks like, a rule that comes from an energy and ignores
    relabelling is fixed by one 4×4 grid g, which can be taken symmetric. -/
theorem one_geometry (R : TrussRule) : ∃ g : Fin 4 → Fin 4 → ℝ, (∀ e f, g e f = g f e) ∧
    ∀ u p v, R.Q u u p p v v = ∑ e, ∑ f, g e f * vol u p v e * vol u p v f := by
  set G : Fin 4 → Fin 4 → ℝ := fun e f =>
    onBox (fun a b c => onBox (fun a' b' c' => R.alt a b c a' b' c') f) e with hG
  have h : ∀ u p v, R.Q u u p p v v = (∑ e, ∑ f, G e f * vol u p v e * vol u p v f) / 18 := by
    intro u p v
    rw [R.push_eq_alt, R.alt_left]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have : onBox (fun a b c => R.alt a b c u p v) e = ∑ f, vol u p v f * G e f := by
      simp only [R.alt_right u p v, hG]
      fin_cases e <;> simp [onBox]
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  refine ⟨fun e f => (G e f + G f e) / 36, fun e f => by ring, fun u p v => ?_⟩
  have sw : ∑ e, ∑ f, G f e * vol u p v e * vol u p v f
      = ∑ e, ∑ f, G e f * vol u p v e * vol u p v f := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have sp : ∑ e, ∑ f, (G e f + G f e) / 36 * vol u p v e * vol u p v f
      = (∑ e, ∑ f, G e f * vol u p v e * vol u p v f) / 36
        + (∑ e, ∑ f, G f e * vol u p v e * vol u p v f) / 36 := by
    simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  rw [h, sp, sw]; ring

/-- However the diagonals run, gravity's stiffness within space is the same in every direction: for
    vectors in space only the volume u·(p × v) matters, and one number is left. -/
theorem space_is_even (R : TrussRule) : ∃ K : ℝ, ∀ u p v : V4, u 0 = 0 → p 0 = 0 → v 0 = 0 →
    R.Q u u p p v v = K * (u 1 * (p 2 * v 3 - p 3 * v 2) - u 2 * (p 1 * v 3 - p 3 * v 1)
      + u 3 * (p 1 * v 2 - p 2 * v 1)) ^ 2 := by
  obtain ⟨g, -, h⟩ := one_geometry R
  refine ⟨g 0 0, fun u p v hu hp hv => ?_⟩
  rw [h]
  simp [Fin.sum_univ_four, vol, hu, hp, hv]
  ring

/-- Reverse direction m. -/
def flip (m : Fin 4) (x : V4) : V4 := fun i => if i = m then -x i else x i

/-- Exchange directions m and n. -/
def swapAxes (m n : Fin 4) (x : V4) : V4 := fun i => x (Equiv.swap m n i)

/-- On a truss that looks the same when any axis or time is reversed and when space axes are
    exchanged, two numbers are left: one for time, one for all directions of space. -/
theorem cube_geometry (R : TrussRule)
    (mirror : ∀ m u p v, R.Q (flip m u) (flip m u) (flip m p) (flip m p) (flip m v) (flip m v)
      = R.Q u u p p v v)
    (turn : ∀ m n, m ≠ 0 → n ≠ 0 → ∀ u p v, R.Q (swapAxes m n u) (swapAxes m n u) (swapAxes m n p)
      (swapAxes m n p) (swapAxes m n v) (swapAxes m n v) = R.Q u u p p v v) :
    ∃ A B : ℝ, ∀ u p v, R.Q u u p p v v
      = A * vol u p v 0 ^ 2 + B * (vol u p v 1 ^ 2 + vol u p v 2 ^ 2 + vol u p v 3 ^ 2) := by
  obtain ⟨g, sym, h⟩ := one_geometry R
  have m01 := mirror 0 ![1, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1]
  have m02 := mirror 0 ![1, 0, 1, 0] ![0, 1, 0, 0] ![0, 0, 0, 1]
  have m03 := mirror 0 ![1, 0, 0, 1] ![0, 1, 0, 0] ![0, 0, 1, 0]
  have m12 := mirror 1 ![0, 1, 1, 0] ![1, 0, 0, 0] ![0, 0, 0, 1]
  have m13 := mirror 1 ![0, 1, 0, 1] ![1, 0, 0, 0] ![0, 0, 1, 0]
  have m23 := mirror 2 ![0, 0, 1, 1] ![1, 0, 0, 0] ![0, 1, 0, 0]
  have t12 := turn 1 2 (by decide) (by decide) ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1]
  have t23 := turn 2 3 (by decide) (by decide) ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 0, 1]
  have q1 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have q2 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  have q3 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have q4 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  simp [h, Fin.sum_univ_four, vol, flip, swapAxes, q1, q2, q3, q4, sym 1 0, sym 2 0, sym 3 0,
    sym 2 1, sym 3 1, sym 3 2] at m01 m02 m03 m12 m13 m23 t12 t23
  have z01 : g 0 1 = 0 := by linarith
  have z02 : g 0 2 = 0 := by linarith
  have z03 : g 0 3 = 0 := by linarith
  have z12 : g 1 2 = 0 := by linarith
  have z13 : g 1 3 = 0 := by linarith
  have z23 : g 2 3 = 0 := by linarith
  have e12 : g 2 2 = g 1 1 := by linarith
  have e23 : g 3 3 = g 1 1 := by linarith
  refine ⟨g 0 0, g 1 1, fun u p v => ?_⟩
  rw [h]
  simp only [Fin.sum_univ_four, sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2, z01, z02, z03,
    z12, z13, z23, e12, e23]
  ring

/-- Measure time in units of 1/s. -/
def scaleTime (s : ℝ) (x : V4) : V4 := fun i => if i = 0 then s * x 0 else x i

/-- Einstein's linear operator in terms of volumes. -/
theorem einstein_volumes (u p v : V4) :
    pair (fun i j => u i * u j) (einstein.op p fun i j => v i * v j)
      = (vol u p v 1 ^ 2 + vol u p v 2 ^ 2 + vol u p v 3 ^ 2 - vol u p v 0 ^ 2) / 2 := by
  simp [pair, Rule.op, einstein, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four, vol]
  ring

/-- A rule with two numbers of opposite sign is Einstein's linear rule, once time is measured with
    gravity's own speed. -/
theorem einstein_from_any_rule (R : TrussRule) (A B : ℝ) (waves : A * B < 0)
    (h : ∀ u p v, R.Q u u p p v v
      = A * vol u p v 0 ^ 2 + B * (vol u p v 1 ^ 2 + vol u p v 2 ^ 2 + vol u p v 3 ^ 2)) :
    ∃ s : ℝ, 0 < s ∧ s ^ 2 = -B / A ∧ ∀ u p v, R.Q u u p p v v
      = -2 * A * pair (fun i j => scaleTime s u i * scaleTime s u j)
          (einstein.op (scaleTime s p) fun i j => scaleTime s v i * scaleTime s v j) := by
  have A0 : A ≠ 0 := by rintro rfl; simp at waves
  have pos : 0 < -B / A := by
    have : -B / A = -(A * B) / A ^ 2 := by field_simp
    rw [this]; exact div_pos (by linarith) (by positivity)
  refine ⟨Real.sqrt (-B / A), Real.sqrt_pos.mpr pos, Real.sq_sqrt pos.le, fun u p v => ?_⟩
  have s2 := Real.sq_sqrt pos.le
  set s := Real.sqrt (-B / A)
  have v0 : vol (scaleTime s u) (scaleTime s p) (scaleTime s v) 0 = vol u p v 0 := by
    simp [vol, scaleTime]
  have v1 : vol (scaleTime s u) (scaleTime s p) (scaleTime s v) 1 = s * vol u p v 1 := by
    simp [vol, scaleTime]; ring
  have v2 : vol (scaleTime s u) (scaleTime s p) (scaleTime s v) 2 = s * vol u p v 2 := by
    simp [vol, scaleTime]; ring
  have v3 : vol (scaleTime s u) (scaleTime s p) (scaleTime s v) 3 = s * vol u p v 3 := by
    simp [vol, scaleTime]; ring
  have As : A * s ^ 2 = -B := by rw [s2]; field_simp
  rw [h, einstein_volumes, v0, v1, v2, v3]
  linear_combination (vol u p v 1 ^ 2 + vol u p v 2 ^ 2 + vol u p v 3 ^ 2) * As

end OneGeometry

section GravityWaves

/-- In empty space a change that is not mere relabelling must satisfy p·p = 0: gravity waves travel
    at the speed in the geometry. -/
theorem gravity_wave_on_cone (p : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ)
    (empty : ∀ i j, einstein.op p h i j = 0) (real : ∀ ξ, h ≠ relabel p ξ) : mdot p p = 0 := by
  by_contra hp
  have tr : mdot p p * mtrace h = mdot p (mdiv p h) := by
    have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (-1 * ·) (empty 0 0)) (empty 1 1))
      (congrArg₂ (· + ·) (empty 2 2) (empty 3 3))
    have s : -1 * einstein.op p h 0 0 + einstein.op p h 1 1
        + (einstein.op p h 2 2 + einstein.op p h 3 3) = mdot p (mdiv p h) - mdot p p * mtrace h := by
      simp [Rule.op, einstein, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four]; ring
    have e' := s.symm.trans e
    norm_num at e'; linarith
  refine real (fun j => (mdiv p h j - p j * mtrace h / 2) / mdot p p) ?_
  funext i j
  have e := empty i j
  simp only [Rule.op, einstein] at e
  have e2 : mdot p p * h i j = p i * mdiv p h j + p j * mdiv p h i - p i * p j * mtrace h := by
    linear_combination 2 * e + eta i j * tr
  unfold relabel
  field_simp
  linear_combination 2 * e2

/-- Such waves exist: two directions across the path stretch in turn. -/
theorem gravity_wave_exists (k : ℝ) : ∃ h : Fin 4 → Fin 4 → ℝ,
    (∀ i j, einstein.op ![k, 0, 0, k] h i j = 0) ∧ ∀ ξ, h ≠ relabel ![k, 0, 0, k] ξ := by
  refine ⟨fun i j => if i = j then ![0, 1, -1, 0] i else 0, fun i j => ?_, fun ξ hξ => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [Rule.op, einstein, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four]
  · have := congrFun (congrFun hξ 1) 1
    simp [relabel] at this

/-- On the truss, with spacing a, tick h and speed c, a gravity wave has the phase per tick that the
    wave rule gives to light. -/
theorem gravity_wave_rule (a h c Ω : ℝ) (θ : Fin 3 → ℝ) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c)
    (stable : (c * h / a) ^ 2 * 3 ≤ 1) (h0 : 0 ≤ Ω) (h1 : Ω ≤ π)
    (wave : mdot ![2 / (c * h) * Real.sin (Ω / 2), 2 / a * Real.sin (θ 0 / 2),
        2 / a * Real.sin (θ 1 / 2), 2 / a * Real.sin (θ 2 / 2)]
      ![2 / (c * h) * Real.sin (Ω / 2), 2 / a * Real.sin (θ 0 / 2),
        2 / a * Real.sin (θ 1 / 2), 2 / a * Real.sin (θ 2 / 2)] = 0) :
    Ω = tickPhase ((c * h / a) ^ 2) 0 θ := by
  have r := tickPhase_rule ((c * h / a) ^ 2) 0 (by positivity) le_rfl (by simpa using stable) θ
  have e : Real.sin (Ω / 2) ^ 2 = Real.sin (tickPhase ((c * h / a) ^ 2) 0 θ / 2) ^ 2 := by
    rw [r, Fin.sum_univ_three]
    simp [mdot, sgn, Fin.sum_univ_four] at wave
    field_simp at wave ⊢
    linarith
  have b0 : 0 ≤ tickPhase ((c * h / a) ^ 2) 0 θ := Real.arccos_nonneg _
  have b1 : tickPhase ((c * h / a) ^ 2) 0 θ ≤ π := Real.arccos_le_pi _
  have pi0 := Real.pi_pos
  have s := (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))).mp e
  have := Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ s
  linarith

/-- Two kinds of wave agree in every direction exactly when they have the same tick number, so one
    measurement settles whether gravity and light share a speed. -/
theorem same_waves_same_tick (lam₁ lam₂ : ℝ) (h₁ : 0 ≤ lam₁) (s₁ : lam₁ * 3 ≤ 1) (h₂ : 0 ≤ lam₂)
    (s₂ : lam₂ * 3 ≤ 1) :
    (∀ θ : Fin 3 → ℝ, tickPhase lam₁ 0 θ = tickPhase lam₂ 0 θ) ↔ lam₁ = lam₂ := by
  constructor
  · intro h
    have := h ![π, 0, 0]
    simp only [tickPhase] at this
    have e := Real.arccos_injOn ⟨by simp [Fin.sum_univ_three]; linarith,
      by simp [Fin.sum_univ_three]; linarith⟩ ⟨by simp [Fin.sum_univ_three]; linarith,
      by simp [Fin.sum_univ_three]; linarith⟩ this
    simp [Fin.sum_univ_three] at e
    rcases e with e | e
    · exact e
    · norm_num at e
  · rintro rfl θ; rfl

end GravityWaves

end QTS

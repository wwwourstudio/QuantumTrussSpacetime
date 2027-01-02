/-
  QTS · Falling frames exist
  Gravity vanishes at any point for whoever falls with it, and Einstein's law looks the same to all.
  Section §104 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.HeavyPairs

open Real

namespace QTS

/-! ## §104 Falling frames exist

* At every point of a smooth spacetime there are coordinates in which the geometry is flat and has no slope:
  `falling_frame_exists`. §101 assumed this.
* Curvature changes as a tensor: new coordinates only relabel it, `einstein_seen`.
* So at every point Einstein's equations, in any coordinates, say the same as the truss law of §85 in a falling frame:
  `full_einstein_everywhere`.

What is not proved. All of this is at one point at a time. Nothing here says that whole solutions of Regge's equations close
in on Einstein's. -/

namespace SmoothLimit.FallingFrames
open Filter Topology

/-! ### Falling frames exist -/

/-! Rules for slopes. -/

theorem slope_add (i : Fin 4) {f h : Smooth → ℝ} {x : Smooth} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) : slope i (fun y => f y + h y) x = slope i f x + slope i h x := by
  rw [slope, (hf.hasFDerivAt.fun_add hh.hasFDerivAt).fderiv]; rfl
theorem slope_mul (i : Fin 4) {f h : Smooth → ℝ} {x : Smooth} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) :
    slope i (fun y => f y * h y) x = slope i f x * h x + f x * slope i h x := by
  rw [slope, (hf.hasFDerivAt.fun_mul hh.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, slope]; ring
theorem slope_sum {ι : Type*} [Fintype ι] (i : Fin 4) {f : ι → Smooth → ℝ} {x : Smooth}
    (hf : ∀ k, DifferentiableAt ℝ (f k) x) : slope i (fun y => ∑ k, f k y) x = ∑ k, slope i (f k) x := by
  rw [slope, (HasFDerivAt.fun_sum fun k _ => (hf k).hasFDerivAt).fderiv]
  simp only [sum_apply, slope]
theorem slope_const (i : Fin 4) (c : ℝ) (x : Smooth) : slope i (fun _ => c) x = 0 := by simp [slope]
theorem slope_coord (i k : Fin 4) (x : Smooth) : slope i (fun y => y k) x = if k = i then 1 else 0 := by
  rw [slope, (hasFDerivAt_apply k x).fderiv]; simp [Pi.single_apply]
theorem slope_near (i : Fin 4) {f h : Smooth → ℝ} {x : Smooth} (e : f =ᶠ[𝓝 x] h) : slope i f x = slope i h x := by
  rw [slope, slope, e.fderiv_eq]

/-- A slope has one derivative less than the field. -/
theorem slope_smooth (i : Fin 4) {g : Smooth → ℝ} {m n : WithTop ℕ∞} (hg : ContDiff ℝ n g) (h : m + 1 ≤ n) :
    ContDiff ℝ m (slope i g) :=
  (hg.fderiv_right h).clm_apply contDiff_const

/-- Order of slopes does not matter. -/
theorem slope_comm (i j : Fin 4) {g : Smooth → ℝ} (hg : ContDiff ℝ 2 g) (x : Smooth) :
    slope i (slope j g) x = slope j (slope i g) x := by
  have s : ∀ i j, slope i (slope j g) x = d2 i j g x := fun i j => by
    have := ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single j (1 : ℝ) : Smooth) x)
    rw [slope, show slope j g = fun y => fderiv ℝ g y (Pi.single j 1) from rfl, this.fderiv]
    simp [d2]
  rw [s, s, d2_symm g hg]

/-- Slopes of a change of coordinates: how place i moves when coordinate a moves. -/
noncomputable def push (φ : Smooth → Smooth) (i a : Fin 4) (y : Smooth) : ℝ := slope a (fun z => φ z i) y

/-- The same slopes as a matrix. -/
noncomputable def pushM (φ : Smooth → Smooth) (y : Smooth) : Matrix (Fin 4) (Fin 4) ℝ := .of fun i a => push φ i a y

/-- A table of fields at one point, as a matrix. -/
noncomputable def tableM (g : Fin 4 → Fin 4 → Smooth → ℝ) (x : Smooth) : Matrix (Fin 4) (Fin 4) ℝ := .of fun i j => g i j x

/-- **The metric seen in new coordinates**: lengths stay the same, only the labels change. -/
noncomputable def seen (φ : Smooth → Smooth) (g : Fin 4 → Fin 4 → Smooth → ℝ) (a b : Fin 4) (y : Smooth) : ℝ :=
  ∑ i, ∑ j, push φ i a y * push φ j b y * g i j (φ y)

/-- The chain rule. -/
theorem slope_comp (a : Fin 4) {φ : Smooth → Smooth} {f : Smooth → ℝ} {y : Smooth}
    (hφ : ∀ i, DifferentiableAt ℝ (fun z => φ z i) y) (hf : DifferentiableAt ℝ f (φ y)) :
    slope a (fun z => f (φ z)) y = ∑ i, push φ i a y * slope i f (φ y) := by
  have h : HasFDerivAt φ (ContinuousLinearMap.pi fun i => fderiv ℝ (fun z => φ z i) y) y :=
    hasFDerivAt_pi.mpr fun i => (hφ i).hasFDerivAt
  have c := hf.hasFDerivAt.comp y h
  rw [slope, show (fun z => f (φ z)) = f ∘ φ from rfl, c.fderiv, ContinuousLinearMap.comp_apply]
  rw [show (ContinuousLinearMap.pi fun i => fderiv ℝ (fun z => φ z i) y) (Pi.single a 1)
    = ∑ i, push φ i a y • (Pi.single i (1 : ℝ) : Smooth) from ?_, map_sum]
  · simp only [map_smul, smul_eq_mul, slope]
  · funext k; simp [push, slope, Pi.single_apply]

theorem push_smooth {φ : Smooth → Smooth} {m n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ) (h : m + 1 ≤ n) (i a : Fin 4) :
    ContDiff ℝ m (push φ i a) := slope_smooth a (contDiff_pi.mp hφ i) h

/-- The seen metric is as smooth as the old one. -/
theorem seen_smooth {φ : Smooth → Smooth} (hφ : ContDiff ℝ 3 φ) {g : Fin 4 → Fin 4 → Smooth → ℝ}
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (a b : Fin 4) : ContDiff ℝ 2 (seen φ g a b) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((push_smooth hφ (by norm_num) i a).mul (push_smooth hφ (by norm_num) j b)).mul
      ((hg i j).comp (hφ.of_le (by norm_num)))

/-- The seen metric is symmetric when the old one is. -/
theorem seen_symm (φ : Smooth → Smooth) {g : Fin 4 → Fin 4 → Smooth → ℝ} (sym : ∀ i j, g i j = g j i)
    (a b : Fin 4) : seen φ g a b = seen φ g b a := by
  funext y
  rw [seen, seen, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym j i]; ring

/-- Seen fields, written with matrices. -/
theorem seen_matrix (φ : Smooth → Smooth) (g : Fin 4 → Fin 4 → Smooth → ℝ) (y : Smooth) :
    tableM (seen φ g) y = (pushM φ y).transpose * tableM g (φ y) * pushM φ y := by
  ext a b
  simp only [tableM, pushM, seen, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Christoffel's symbols before the index is raised. -/
noncomputable def lowered (g : Fin 4 → Fin 4 → Smooth → ℝ) (l i j : Fin 4) (x : Smooth) : ℝ :=
  (slope i (g l j) x + slope j (g l i) x - slope l (g i j) x) / 2

theorem christoffel_symm {g : Fin 4 → Fin 4 → Smooth → ℝ} (sym : ∀ i j, g i j = g j i) (k i j : Fin 4) :
    christoffel g k i j = christoffel g k j i := by
  funext x; exact Finset.sum_congr rfl fun l _ => by rw [sym i j]; ring

/-- The lowered symbols give back the slopes of the metric. -/
theorem slope_lowered {g : Fin 4 → Fin 4 → Smooth → ℝ} (sym : ∀ i j, g i j = g j i) (c a b : Fin 4) (x : Smooth) :
    slope c (g a b) x = lowered g a c b x + lowered g b c a x := by
  simp only [lowered, sym b a, sym c a, sym c b]; ring

/-- Slopes of the seen metric. -/
theorem slope_seen {φ : Smooth → Smooth} (hφ : ContDiff ℝ 3 φ) {g : Fin 4 → Fin 4 → Smooth → ℝ}
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (c a b : Fin 4) (y : Smooth) :
    slope c (seen φ g a b) y = ∑ i, ∑ j, ((slope c (push φ i a) y * push φ j b y
      + push φ i a y * slope c (push φ j b) y) * g i j (φ y)
      + push φ i a y * push φ j b y * ∑ m, push φ m c y * slope m (g i j) (φ y)) := by
  have dp : ∀ i a, DifferentiableAt ℝ (push φ i a) y := fun i a =>
    (push_smooth (m := 2) hφ (by norm_num) i a).differentiable (by norm_num) y
  have d0 : ∀ i, DifferentiableAt ℝ (fun z => φ z i) y := fun i =>
    (contDiff_pi.mp hφ i).differentiable (by norm_num) y
  have dg : ∀ i j, DifferentiableAt ℝ (fun z => g i j (φ z)) y := fun i j =>
    ((hg i j).comp (hφ.of_le (by norm_num) : ContDiff ℝ 2 φ)).differentiable (by norm_num) y
  have t := fun i j => ((dp i a).fun_mul (dp j b)).fun_mul (dg i j)
  rw [show seen φ g a b = fun y => ∑ i, ∑ j, push φ i a y * push φ j b y * g i j (φ y) from rfl,
    slope_sum c fun i => DifferentiableAt.fun_sum fun j _ => t i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slope_sum c (t i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slope_mul c ((dp i a).fun_mul (dp j b)) (dg i j), slope_mul c (dp i a) (dp j b),
    slope_comp c d0 ((hg i j).differentiable (by norm_num) _)]

/-- Second slopes of a change of coordinates do not care about order. -/
theorem push_comm {φ : Smooth → Smooth} (hφ : ContDiff ℝ 3 φ) (i a b : Fin 4) (y : Smooth) :
    slope a (push φ i b) y = slope b (push φ i a) y :=
  slope_comm a b ((contDiff_pi.mp hφ i).of_le (by norm_num)) y

/-- How the lowered symbols change with the coordinates. -/
theorem lowered_seen {φ : Smooth → Smooth} (hφ : ContDiff ℝ 3 φ) {g : Fin 4 → Fin 4 → Smooth → ℝ}
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) (d a b : Fin 4) (y : Smooth) :
    lowered (seen φ g) d a b y = ∑ l, push φ l d y * (∑ j, g l j (φ y) * slope a (push φ j b) y
      + ∑ i, ∑ j, lowered g l i j (φ y) * push φ i a y * push φ j b y) := by
  let P : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a b => ∑ i, ∑ j, slope c (push φ i a) y * push φ j b y * g i j (φ y)
  let Q : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a b =>
    ∑ i, ∑ j, ∑ m, push φ i a y * push φ j b y * (push φ m c y * slope m (g i j) (φ y))
  have pc : ∀ c a b, P c a b = P a c b := fun c a b => by simp only [P, push_comm hφ _ c a]
  have s : ∀ c a b, slope c (seen φ g a b) y = P c a b + P c b a + Q c a b := fun c a b => by
    have e : P c b a = ∑ i, ∑ j, push φ i a y * slope c (push φ j b) y * g i j (φ y) := by
      simp only [P]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym j i]; ring
    rw [slope_seen hφ hg, e]
    simp only [P, Q, ← Finset.sum_add_distrib, Finset.mul_sum, add_mul]
  have l : lowered (seen φ g) d a b y = P a b d + (Q a d b + Q b d a - Q d a b) / 2 := by
    rw [lowered, s, s, s, pc a d b, pc b d a, pc b a d]; ring
  have p : P a b d = ∑ l, push φ l d y * ∑ j, g l j (φ y) * slope a (push φ j b) y := by
    simp only [P, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym j i]; ring
  have q1 : Q a d b = ∑ l, ∑ i, ∑ j, push φ l d y * (slope i (g l j) (φ y) * push φ i a y * push φ j b y) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have q2 : Q b d a = ∑ l, ∑ i, ∑ j, push φ l d y * (slope j (g l i) (φ y) * push φ i a y * push φ j b y) := by
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have q3 : Q d a b = ∑ l, ∑ i, ∑ j, push φ l d y * (slope l (g i j) (φ y) * push φ i a y * push φ j b y) := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_comm
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.sum_comm
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [l, p, q1, q2, q3]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [lowered]; ring

/-- The inverse of the seen metric. -/
theorem inverse_seen {φ : Smooth → Smooth} {g : Fin 4 → Fin 4 → Smooth → ℝ} {y : Smooth}
    (hJ : (pushM φ y).det ≠ 0) :
    pushM φ y * (tableM (seen φ g) y)⁻¹ * (pushM φ y).transpose = (tableM g (φ y))⁻¹ := by
  have u : IsUnit (pushM φ y).det := hJ.isUnit
  have ut : IsUnit (pushM φ y).transpose.det := by rwa [Matrix.det_transpose]
  rw [seen_matrix, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc, Matrix.mul_nonsing_inv _ u, one_mul,
    mul_assoc, Matrix.nonsing_inv_mul _ ut, mul_one]

/-- Raising an index in new coordinates, in terms of matrices. -/
theorem raise_index {J S A : Matrix (Fin 4) (Fin 4) ℝ} (h : J * S * J.transpose = A⁻¹) (hA : A.det ≠ 0)
    (K L : Fin 4 → ℝ) : J.mulVec (S.mulVec (J.transpose.mulVec (A.mulVec K + L))) = K + A⁻¹.mulVec L := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hA.isUnit, Matrix.one_mulVec]

/-- **How Christoffel's symbols change with the coordinates.** -/
theorem christoffel_seen {φ : Smooth → Smooth} (hφ : ContDiff ℝ 3 φ) {g : Fin 4 → Fin 4 → Smooth → ℝ}
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) {y : Smooth}
    (hJ : (pushM φ y).det ≠ 0) (hd : (tableM g (φ y)).det ≠ 0) (k a b : Fin 4) :
    ∑ c, push φ k c y * christoffel (seen φ g) c a b y
      = slope a (push φ k b) y + ∑ i, ∑ j, christoffel g k i j (φ y) * push φ i a y * push φ j b y := by
  let K : Fin 4 → ℝ := fun j => slope a (push φ j b) y
  let L : Fin 4 → ℝ := fun l => ∑ i, ∑ j, lowered g l i j (φ y) * push φ i a y * push φ j b y
  have low : (fun d => lowered (seen φ g) d a b y)
      = (pushM φ y).transpose.mulVec ((tableM g (φ y)).mulVec K + L) := by
    funext d; rw [lowered_seen hφ hg sym]; rfl
  have l : ∑ c, push φ k c y * christoffel (seen φ g) c a b y
      = ((pushM φ y).mulVec ((tableM (seen φ g) y)⁻¹.mulVec fun d => lowered (seen φ g) d a b y)) k := rfl
  rw [low] at l
  have m := raise_index (inverse_seen (g := g) hJ) hd K L
  refine l.trans ((congrFun m k).trans (congrArg (K k + ·) ?_))
  change ∑ l, inverse g k l (φ y) * L l = _
  simp only [L, christoffel, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [lowered]; ring

/-- The falling observer's coordinates: a straight map E, corrected by the Christoffel symbols at x so that the
    metric has no slope left. -/
noncomputable def fallMap (g : Fin 4 → Fin 4 → Smooth → ℝ) (x : Smooth) (E : Matrix (Fin 4) (Fin 4) ℝ)
    (y : Smooth) : Smooth := fun k =>
  x k + E.mulVec y k - 1 / 2 * ∑ i, ∑ j, christoffel g k i j x * (E.mulVec y i * E.mulVec y j)

theorem fallMap_smooth (g : Fin 4 → Fin 4 → Smooth → ℝ) (x : Smooth) (E : Matrix (Fin 4) (Fin 4) ℝ)
    (n : WithTop ℕ∞) : ContDiff ℝ n (fallMap g x E) := by
  refine contDiff_pi.mpr fun k => ?_
  simp only [fallMap, Matrix.mulVec, dotProduct]
  fun_prop

theorem fallMap_zero (g : Fin 4 → Fin 4 → Smooth → ℝ) (x : Smooth) (E : Matrix (Fin 4) (Fin 4) ℝ) :
    fallMap g x E 0 = x := by
  funext k; simp [fallMap]

/-- First slopes of the falling coordinates, everywhere. -/
theorem push_fallMap {g : Fin 4 → Fin 4 → Smooth → ℝ} (sym : ∀ i j, g i j = g j i) (x : Smooth)
    (E : Matrix (Fin 4) (Fin 4) ℝ) (k a : Fin 4) :
    push (fallMap g x E) k a = fun y => E k a + ∑ j, (-∑ i, christoffel g k i j x * E i a) * E.mulVec y j := by
  funext y
  have m : ∀ i, HasFDerivAt (fun y : Smooth => E.mulVec y i)
      (∑ b, E i b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b) y := fun i => by
    change HasFDerivAt (fun y : Smooth => ∑ b, E i b * y b) _ _
    exact HasFDerivAt.fun_sum fun b _ => (hasFDerivAt_apply b y).const_mul (E i b)
  have h := ((m k).const_add (x k)).fun_sub ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((m i).fun_mul (m j)).const_mul (christoffel g k i j x)).const_mul (1 / 2))
  have v : ∀ i, (∑ b, E i b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b) (Pi.single a 1)
      = E i a := fun i => by simp [Pi.single_apply]
  rw [push, slope, show (fun z => fallMap g x E z k) = fun y => x k + E.mulVec y k - 1 / 2 *
    ∑ i, ∑ j, christoffel g k i j x * (E.mulVec y i * E.mulVec y j) from rfl, h.fderiv]
  simp only [sub_apply, smul_apply, sum_apply, add_apply, smul_eq_mul] at v ⊢
  simp only [v, mul_add, Finset.sum_add_distrib]
  have e : ∑ i, ∑ j, christoffel g k i j x * (E.mulVec y i * E j a)
      = ∑ i, ∑ j, christoffel g k i j x * (E.mulVec y j * E i a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [christoffel_symm sym k j i]
  have f : ∑ j, (-∑ i, christoffel g k i j x * E i a) * E.mulVec y j
      = -∑ i, ∑ j, christoffel g k i j x * (E.mulVec y j * E i a) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_mul, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  rw [e, f]; ring

theorem pushM_fallMap {g : Fin 4 → Fin 4 → Smooth → ℝ} (sym : ∀ i j, g i j = g j i) (x : Smooth)
    (E : Matrix (Fin 4) (Fin 4) ℝ) : pushM (fallMap g x E) 0 = E := by
  ext k a; simp [pushM, push_fallMap sym]

/-- At the observer, the falling coordinates move exactly as E. -/
theorem fallMap_deriv {g : Fin 4 → Fin 4 → Smooth → ℝ} (sym : ∀ i j, g i j = g j i) (x : Smooth)
    (E : Matrix (Fin 4) (Fin 4) ℝ) :
    HasFDerivAt (fallMap g x E) (Matrix.toLin' E).toContinuousLinearMap 0 := by
  have h := ((fallMap_smooth g x E 1).differentiable (by norm_num) 0).hasFDerivAt
  convert h using 1
  refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_)
  funext k
  have p : push (fallMap g x E) k a 0 = E k a := congrFun (congrFun (pushM_fallMap sym x E) k) a
  have c := (hasFDerivAt_pi'.mp h k).fderiv
  rw [push, slope, c] at p
  refine Eq.trans ?_ p.symm
  simp

/-- Second slopes of the falling coordinates at the observer. -/
theorem push2_fallMap {g : Fin 4 → Fin 4 → Smooth → ℝ} (sym : ∀ i j, g i j = g j i) (x : Smooth)
    (E : Matrix (Fin 4) (Fin 4) ℝ) (k a b : Fin 4) :
    slope a (push (fallMap g x E) k b) 0 = -∑ i, ∑ j, christoffel g k i j x * E i a * E j b := by
  have m : ∀ i, HasFDerivAt (fun y : Smooth => E.mulVec y i)
      (∑ b, E i b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b) 0 := fun i => by
    change HasFDerivAt (fun y : Smooth => ∑ b, E i b * y b) _ _
    exact HasFDerivAt.fun_sum fun b _ => (hasFDerivAt_apply b 0).const_mul (E i b)
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (m j).const_mul (-∑ i, christoffel g k i j x * E i b)).const_add (E k b)
  have v : ∀ i, (∑ b, E i b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b) (Pi.single a 1)
      = E i a := fun i => by simp [Pi.single_apply]
  rw [push_fallMap sym, slope, h.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul] at v ⊢
  simp only [v]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_mul, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [christoffel_symm sym k i j]; ring)

/-- **In the falling coordinates, gravity's pull vanishes at the observer.** -/
theorem seen_level {g : Fin 4 → Fin 4 → Smooth → ℝ} (hg : ∀ i j, ContDiff ℝ 2 (g i j))
    (sym : ∀ i j, g i j = g j i) (x : Smooth) (hd : (tableM g x).det ≠ 0) (E : Matrix (Fin 4) (Fin 4) ℝ)
    (hE : E.det ≠ 0) (i j k : Fin 4) : slope k (seen (fallMap g x E) g i j) 0 = 0 := by
  have hφ := fallMap_smooth g x E 3
  have hJ : (pushM (fallMap g x E) 0).det ≠ 0 := by rwa [pushM_fallMap sym]
  have hd' : (tableM g (fallMap g x E 0)).det ≠ 0 := by rwa [fallMap_zero]
  have z : ∀ a b, (fun c => christoffel (seen (fallMap g x E) g) c a b 0) = 0 := fun a b => by
    refine Matrix.eq_zero_of_mulVec_eq_zero hJ (funext fun k => ?_)
    refine (christoffel_seen hφ hg sym hJ hd' k a b).trans ?_
    have p : ∀ i a, push (fallMap g x E) i a 0 = E i a := fun i a =>
      congrFun (congrFun (pushM_fallMap sym x E) i) a
    rw [push2_fallMap sym, fallMap_zero]; simp only [p]; exact neg_add_cancel _
  have dS : (tableM (seen (fallMap g x E) g) 0).det ≠ 0 := by
    rw [seen_matrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJ hd') hJ
  have l : ∀ d a b, lowered (seen (fallMap g x E) g) d a b 0 = 0 := fun d a b => by
    have q : (tableM (seen (fallMap g x E) g) 0)⁻¹.mulVec (fun d => lowered (seen (fallMap g x E) g) d a b 0) = 0 :=
      z a b
    have r := congrArg (tableM (seen (fallMap g x E) g) 0).mulVec q
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ dS.isUnit, Matrix.one_mulVec, Matrix.mulVec_zero] at r
    exact congrFun r d
  rw [slope_lowered (seen_symm _ sym), l, l, add_zero]

/-- **A falling frame exists.** Straighten the metric at x with a matrix E. Then the falling coordinates `fallMap` are
    smooth, start at x, move as E there, and see flat geometry with no slope. -/
theorem falling_frame_exists (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (g : Fin 4 → Fin 4 → Smooth → ℝ)
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) (x : Smooth) (E : Matrix (Fin 4) (Fin 4) ℝ)
    (hE : E.transpose * tableM g x * E = Matrix.diagonal fun i => (w i)⁻¹) :
    ∃ φ : Smooth → Smooth, φ = fallMap g x E ∧ (∀ n, ContDiff ℝ n φ) ∧ φ 0 = x ∧
      HasFDerivAt φ (Matrix.toLin' E).toContinuousLinearMap 0 ∧ E.det ≠ 0 ∧
      (∀ a b, ContDiff ℝ 2 (seen φ g a b)) ∧ (∀ a b, seen φ g a b = seen φ g b a) ∧ Falling w (seen φ g) 0 := by
  have d : E.det * (tableM g x).det * E.det ≠ 0 := by
    have := congrArg Matrix.det hE
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at this
    rw [this]; exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hw i)
  have dE : E.det ≠ 0 := right_ne_zero_of_mul d
  have dg : (tableM g x).det ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul d)
  refine ⟨_, rfl, fallMap_smooth g x E, fallMap_zero g x E, fallMap_deriv sym x E, dE,
    seen_smooth (fallMap_smooth g x E 3) hg, seen_symm _ sym, fun i j => ?_, seen_level hg sym x dg E dE⟩
  have s := seen_matrix (fallMap g x E) g 0
  rw [pushM_fallMap sym, fallMap_zero, hE] at s
  refine (congrFun (congrFun s i) j).trans ?_
  rw [Matrix.diagonal_apply, FullGravity.flat]

/-- **Every metric can be straightened at a point**, to +1 and −1 along four directions. -/
theorem straighten (A : Matrix (Fin 4) (Fin 4) ℝ) (sym : A.transpose = A) (hd : A.det ≠ 0) :
    ∃ (E : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ), E.det ≠ 0 ∧ (∀ i, w i = 1 ∨ w i = -1) ∧
      E.transpose * A * E = Matrix.diagonal fun i => (w i)⁻¹ := by
  have hA : A.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, sym]
  let U : Matrix (Fin 4) (Fin 4) ℝ := hA.eigenvectorUnitary
  have l0 : ∀ i, hA.eigenvalues i ≠ 0 := fun i h => hd (by
    rw [hA.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))
  have UU : U.transpose * U = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have sp : U.transpose * A * U = Matrix.diagonal hA.eigenvalues := by
    have s : A = U * Matrix.diagonal hA.eigenvalues * U.transpose := by
      have := hA.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at this
      exact this
    calc U.transpose * A * U = (U.transpose * U) * Matrix.diagonal hA.eigenvalues * (U.transpose * U) := by
          conv_lhs => rw [s]
          simp only [mul_assoc]
      _ = _ := by rw [UU, one_mul, mul_one]
  let r : Fin 4 → ℝ := fun i => (√|hA.eigenvalues i|)⁻¹
  have r0 : ∀ i, r i ≠ 0 := fun i => inv_ne_zero (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (l0 i)))
  refine ⟨U * Matrix.diagonal r, fun i => hA.eigenvalues i / |hA.eigenvalues i|, ?_, fun i => ?_, ?_⟩
  · have u : U.det ≠ 0 := fun h => by
      have := congrArg Matrix.det UU
      rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this; exact zero_ne_one this
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero u (Finset.prod_ne_zero_iff.mpr fun i _ => r0 i)
  · rcases lt_or_gt_of_ne (l0 i) with h | h
    · right; simp only [abs_of_neg h]; rw [div_neg, div_self (l0 i)]
    · left; simp only [abs_of_pos h]; exact div_self (l0 i)
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc Matrix.diagonal r * U.transpose * A * (U * Matrix.diagonal r)
        = Matrix.diagonal r * (U.transpose * A * U) * Matrix.diagonal r := by simp only [mul_assoc]
      _ = _ := by
        rw [sp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        have q : √|hA.eigenvalues i| * √|hA.eigenvalues i| = |hA.eigenvalues i| := Real.mul_self_sqrt (abs_nonneg _)
        have a0 : |hA.eigenvalues i| ≠ 0 := abs_ne_zero.mpr (l0 i)
        have e : r i * r i = |hA.eigenvalues i|⁻¹ := by rw [← mul_inv, q]
        rw [mul_right_comm, e, inv_div]
        have a2 : |hA.eigenvalues i| * |hA.eigenvalues i| = hA.eigenvalues i * hA.eigenvalues i := abs_mul_abs_self _
        have := l0 i
        rw [inv_mul_eq_div, div_eq_div_iff a0 this, a2]

/-! ### Curvature is the same in all coordinates -/

theorem det_smooth {n : WithTop ℕ∞} {M : Smooth → Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ i j, ContDiff ℝ n fun y => M y i j) : ContDiff ℝ n fun y => (M y).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

/-- Christoffel's symbols have slopes wherever the metric can be inverted. -/
theorem christoffel_diff {g : Fin 4 → Fin 4 → Smooth → ℝ} (hg : ∀ i j, ContDiff ℝ 2 (g i j)) {x : Smooth}
    (hd : (tableM g x).det ≠ 0) (k i j : Fin 4) : DifferentiableAt ℝ (christoffel g k i j) x := by
  have sd : ∀ i j k, DifferentiableAt ℝ (slope k (g i j)) x := fun i j k =>
    (slope_smooth (m := 1) k (hg i j) (by norm_num)).differentiable (by norm_num) x
  have iv : ∀ k l, DifferentiableAt ℝ (inverse g k l) x := fun k l => by
    have e : inverse g k l = fun y => ((tableM g y).det)⁻¹ * (tableM g y).adjugate k l := by
      funext y; rw [inverse, ← tableM, Matrix.inv_def]; simp
    have d : ContDiff ℝ 2 fun y => (tableM g y).det := det_smooth hg
    have a : ContDiff ℝ 2 fun y => (tableM g y).adjugate k l := by
      simp only [Matrix.adjugate_apply]
      refine det_smooth fun i j => ?_
      by_cases h : i = l
      · subst h; simp only [Matrix.updateRow_self]; exact contDiff_const
      · simp only [Matrix.updateRow_ne h]; exact hg i j
    rw [e]
    exact ((d.differentiable (by norm_num) x).fun_inv hd).fun_mul (a.differentiable (by norm_num) x)
  refine DifferentiableAt.fun_sum fun l _ => (iv k l).fun_mul ?_
  have := (((sd l j i).fun_add (sd l i j)).fun_sub (sd i j l)).fun_mul (differentiableAt_const (2⁻¹ : ℝ))
  simpa only [div_eq_mul_inv] using this

/-- Christoffel's symbols for a step along a, as a matrix. -/
noncomputable def turnM (g : Fin 4 → Fin 4 → Smooth → ℝ) (a : Fin 4) (x : Smooth) : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun k b => christoffel g k a b x

/-- Their slopes along e. -/
noncomputable def dturnM (g : Fin 4 → Fin 4 → Smooth → ℝ) (e a : Fin 4) (x : Smooth) : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun k b => slope e (christoffel g k a b) x

/-- Riemann's curvature: how much a direction turns when carried around a small loop in the plane of e and a. -/
noncomputable def loopM (g : Fin 4 → Fin 4 → Smooth → ℝ) (e a : Fin 4) (x : Smooth) : Matrix (Fin 4) (Fin 4) ℝ :=
  dturnM g e a x - dturnM g a e x + turnM g e x * turnM g a x - turnM g a x * turnM g e x

/-- Ricci's curvature adds up the loops. -/
theorem ricci_loop {g : Fin 4 → Fin 4 → Smooth → ℝ} (sym : ∀ i j, g i j = g j i) (i j : Fin 4) (x : Smooth) :
    ricci g i j x = ∑ k, loopM g k j x k i := by
  simp only [ricci, loopM, dturnM, turnM, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [christoffel_symm sym _ i j, christoffel_symm sym _ i _]
  ring

/-- How the directions of new coordinates twist for a step along a. -/
noncomputable def twistM (φ : Smooth → Smooth) (a : Fin 4) (y : Smooth) : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun k b => slope a (push φ k b) y

/-- The slope of the twist along e. -/
noncomputable def twist2M (φ : Smooth → Smooth) (e a : Fin 4) (y : Smooth) : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun k b => slope e (slope a (push φ k b)) y

/-- The old Christoffel symbols, for a step along the new direction a. -/
noncomputable def carryM (φ : Smooth → Smooth) (g : Fin 4 → Fin 4 → Smooth → ℝ) (a : Fin 4) (y : Smooth) :
    Matrix (Fin 4) (Fin 4) ℝ := ∑ i, push φ i a y • turnM g i (φ y)

/-- Their slope along the new direction e. -/
noncomputable def dcarryM (φ : Smooth → Smooth) (g : Fin 4 → Fin 4 → Smooth → ℝ) (e a : Fin 4) (y : Smooth) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i, (slope e (push φ i a) y • turnM g i (φ y) + ∑ m, (push φ m e y * push φ i a y) • dturnM g m i (φ y))

/-- The change of Christoffel's symbols, written with matrices. -/
theorem turn_seen {φ : Smooth → Smooth} (hφ : ContDiff ℝ 3 φ) {g : Fin 4 → Fin 4 → Smooth → ℝ}
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) {y : Smooth}
    (hJ : (pushM φ y).det ≠ 0) (hd : (tableM g (φ y)).det ≠ 0) (a : Fin 4) :
    pushM φ y * turnM (seen φ g) a y = twistM φ a y + carryM φ g a y * pushM φ y := by
  ext k b
  have h := christoffel_seen hφ hg sym hJ hd k a b
  simp only [Matrix.mul_apply, Matrix.add_apply, pushM, turnM, twistM, carryM, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine h.trans (congrArg (_ + ·) ?_)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The change of Christoffel's symbols, after one more slope along e. -/
theorem christoffel_seen_slope {φ : Smooth → Smooth} (hφ : ContDiff ℝ 3 φ) {g : Fin 4 → Fin 4 → Smooth → ℝ}
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) {y : Smooth}
    (hJ : (pushM φ y).det ≠ 0) (hd : (tableM g (φ y)).det ≠ 0) (e k a b : Fin 4) :
    ∑ c, (slope e (push φ k c) y * christoffel (seen φ g) c a b y
      + push φ k c y * slope e (christoffel (seen φ g) c a b) y)
    = slope e (slope a (push φ k b)) y + ∑ i, ∑ j,
      (((∑ m, push φ m e y * slope m (christoffel g k i j) (φ y)) * push φ i a y
        + christoffel g k i j (φ y) * slope e (push φ i a) y) * push φ j b y
        + christoffel g k i j (φ y) * push φ i a y * slope e (push φ j b) y) := by
  have p2 : ∀ i a, ContDiff ℝ 2 (push φ i a) := fun i a => push_smooth hφ (by norm_num) i a
  have c0 : ∀ i, DifferentiableAt ℝ (fun z => φ z i) y := fun i =>
    (contDiff_pi.mp hφ i).differentiable (by norm_num) y
  have dp : ∀ i a, DifferentiableAt ℝ (push φ i a) y := fun i a => (p2 i a).differentiable (by norm_num) y
  have hS := seen_smooth hφ hg
  have dS : (tableM (seen φ g) y).det ≠ 0 := by
    rw [seen_matrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJ hd) hJ
  have near : ∀ᶠ z in 𝓝 y, (pushM φ z).det ≠ 0 ∧ (tableM g (φ z)).det ≠ 0 := by
    have a1 : ContDiff ℝ 2 fun z => (pushM φ z).det := det_smooth p2
    have a2 : ContDiff ℝ 2 fun z => (tableM g (φ z)).det := (det_smooth hg).comp (hφ.of_le (by norm_num))
    exact (a1.continuous.continuousAt.eventually_ne hJ).and (a2.continuous.continuousAt.eventually_ne hd)
  have dG : ∀ i j, DifferentiableAt ℝ (christoffel g k i j) (φ y) := christoffel_diff hg hd k
  have dGc : ∀ i j, DifferentiableAt ℝ (fun z => christoffel g k i j (φ z)) y := fun i j =>
    (dG i j).comp y (hφ.differentiable (by norm_num) y)
  have dS' : ∀ c, DifferentiableAt ℝ (christoffel (seen φ g) c a b) y := fun c => christoffel_diff hS dS c a b
  have ev : (fun z => ∑ c, push φ k c z * christoffel (seen φ g) c a b z) =ᶠ[𝓝 y]
      fun z => slope a (push φ k b) z
        + ∑ i, ∑ j, christoffel g k i j (φ z) * push φ i a z * push φ j b z := by
    filter_upwards [near] with z hz
    exact christoffel_seen hφ hg sym hz.1 hz.2 k a b
  have t := fun i j => ((dGc i j).fun_mul (dp i a)).fun_mul (dp j b)
  have h := slope_near e ev
  rw [slope_sum e fun c => (dp k c).fun_mul (dS' c),
    slope_add e ((slope_smooth (m := 1) a (p2 k b) (by norm_num)).differentiable (by norm_num) y)
      (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => t i j),
    slope_sum e fun i => DifferentiableAt.fun_sum fun j _ => t i j] at h
  simp only [slope_sum e (t _), slope_mul e (dp k _) (dS' _),
    slope_mul e ((dGc _ _).fun_mul (dp _ a)) (dp _ b), slope_mul e (dGc _ _) (dp _ a),
    slope_comp e c0 (dG _ _)] at h
  exact h

theorem dcarryM_apply (φ : Smooth → Smooth) (g : Fin 4 → Fin 4 → Smooth → ℝ) (e a k j : Fin 4) (y : Smooth) :
    dcarryM φ g e a y k j = ∑ i, (slope e (push φ i a) y * christoffel g k i j (φ y)
      + ∑ m, push φ m e y * push φ i a y * slope m (christoffel g k i j) (φ y)) := by
  simp only [dcarryM, turnM, dturnM, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]

theorem carryM_apply (φ : Smooth → Smooth) (g : Fin 4 → Fin 4 → Smooth → ℝ) (a k j : Fin 4) (y : Smooth) :
    carryM φ g a y k j = ∑ i, push φ i a y * christoffel g k i j (φ y) := by
  simp only [carryM, turnM, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- Its slope along e. -/
theorem dturn_seen {φ : Smooth → Smooth} (hφ : ContDiff ℝ 3 φ) {g : Fin 4 → Fin 4 → Smooth → ℝ}
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) {y : Smooth}
    (hJ : (pushM φ y).det ≠ 0) (hd : (tableM g (φ y)).det ≠ 0) (e a : Fin 4) :
    twistM φ e y * turnM (seen φ g) a y + pushM φ y * dturnM (seen φ g) e a y
      = twist2M φ e a y + dcarryM φ g e a y * pushM φ y + carryM φ g a y * twistM φ e y := by
  ext k b
  have h := christoffel_seen_slope hφ hg sym hJ hd e k a b
  rw [Finset.sum_add_distrib] at h
  simp only [Matrix.add_apply, Matrix.mul_apply, dcarryM_apply, carryM_apply]
  simp only [twist2M, twistM, pushM, turnM, dturnM, Matrix.of_apply]
  refine h.trans ?_
  rw [add_assoc]
  refine congrArg (_ + ·) ?_
  refine Finset.sum_comm.trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have q : ∑ m, push φ m e y * push φ i a y * slope m (christoffel g k i j) (φ y)
      = (∑ m, push φ m e y * slope m (christoffel g k i j) (φ y)) * push φ i a y := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [q]; ring

/-- The step from symbols to loops: the twists cancel. -/
theorem loop_algebra {J A A' dA dA' K K' T D D' B B' : Matrix (Fin 4) (Fin 4) ℝ} (o : J * A = K + B * J)
    (o' : J * A' = K' + B' * J) (t : K * A' + J * dA = T + D * J + B' * K)
    (t' : K' * A + J * dA' = T + D' * J + B * K') :
    J * (dA - dA' + A * A' - A' * A) = (D - D' + B * B' - B' * B) * J := by
  have k : K = J * A - B * J := by rw [o]; abel
  have k' : K' = J * A' - B' * J := by rw [o']; abel
  have s : J * dA = T + D * J + B' * K - K * A' := by rw [← t]; abel
  have s' : J * dA' = T + D' * J + B * K' - K' * A := by rw [← t']; abel
  rw [mul_sub, mul_add, mul_sub, s, s', k, k']
  noncomm_ring

/-- **Curvature changes as a tensor**: the loops seen in new coordinates are the old loops, relabelled. -/
theorem loop_seen {φ : Smooth → Smooth} (hφ : ContDiff ℝ 3 φ) {g : Fin 4 → Fin 4 → Smooth → ℝ}
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) {y : Smooth}
    (hJ : (pushM φ y).det ≠ 0) (hd : (tableM g (φ y)).det ≠ 0) (e a : Fin 4) :
    pushM φ y * loopM (seen φ g) e a y
      = (∑ i, ∑ j, (push φ i e y * push φ j a y) • loopM g i j (φ y)) * pushM φ y := by
  have Ts : twist2M φ a e y = twist2M φ e a y := by
    ext k b; exact slope_comm a e (push_smooth hφ (by norm_num) k b) y
  have t' := dturn_seen hφ hg sym hJ hd a e
  rw [Ts] at t'
  refine (loop_algebra (turn_seen hφ hg sym hJ hd e) (turn_seen hφ hg sym hJ hd a)
    (dturn_seen hφ hg sym hJ hd e a) t').trans (congrArg (· * pushM φ y) ?_)
  have d1 : ∑ i, slope e (push φ i a) y • turnM g i (φ y) = ∑ i, slope a (push φ i e) y • turnM g i (φ y) :=
    Finset.sum_congr rfl fun i _ => by rw [push_comm hφ]
  have d2 : ∑ i, ∑ m, (push φ m e y * push φ i a y) • dturnM g m i (φ y)
      = ∑ i, ∑ j, (push φ i e y * push φ j a y) • dturnM g i j (φ y) := Finset.sum_comm
  have d3 : ∑ i, ∑ m, (push φ m a y * push φ i e y) • dturnM g m i (φ y)
      = ∑ i, ∑ j, (push φ i e y * push φ j a y) • dturnM g j i (φ y) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have b1 : carryM φ g e y * carryM φ g a y = ∑ i, ∑ j, (push φ i e y * push φ j a y) • (turnM g i (φ y) * turnM g j (φ y)) := by
    simp only [carryM, Finset.sum_mul_sum, smul_mul_smul_comm]
  have b2 : carryM φ g a y * carryM φ g e y = ∑ i, ∑ j, (push φ i e y * push φ j a y) • (turnM g j (φ y) * turnM g i (φ y)) := by
    simp only [carryM, Finset.sum_mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (push φ j a y)]
  rw [b1, b2]
  simp only [dcarryM, Finset.sum_add_distrib, loopM, smul_sub, smul_add, Finset.sum_sub_distrib]
  rw [d1, d2, d3]
  abel

/-- Ricci's curvature changes as a tensor. -/
theorem ricci_seen {φ : Smooth → Smooth} (hφ : ContDiff ℝ 3 φ) {g : Fin 4 → Fin 4 → Smooth → ℝ}
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) {y : Smooth}
    (hJ : (pushM φ y).det ≠ 0) (hd : (tableM g (φ y)).det ≠ 0) (a b : Fin 4) :
    ricci (seen φ g) a b y = seen φ (ricci g) a b y := by
  have u := hJ.isUnit
  have inv1 : ∀ i k, ∑ c, push φ i c y * (pushM φ y)⁻¹ c k = if i = k then 1 else 0 := fun i k => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv _ u) i) k
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have L : ∀ c, loopM (seen φ g) c b y = (pushM φ y)⁻¹ *
      ((∑ i, ∑ j, (push φ i c y * push φ j b y) • loopM g i j (φ y)) * pushM φ y) := fun c => by
    rw [← loop_seen hφ hg sym hJ hd, ← mul_assoc, Matrix.nonsing_inv_mul _ u, one_mul]
  rw [ricci_loop (seen_symm φ sym)]
  have ex : ∀ c, loopM (seen φ g) c b y c a = ∑ k, ∑ q, ∑ i, ∑ j,
      (push φ i c y * (pushM φ y)⁻¹ c k) * (push φ j b y * loopM g i j (φ y) k q * push φ q a y) := fun c => by
    rw [L, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, pushM, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [ex]
  rw [Finset.sum_comm]
  have st : ∀ k, ∑ c, ∑ q, ∑ i, ∑ j,
      (push φ i c y * (pushM φ y)⁻¹ c k) * (push φ j b y * loopM g i j (φ y) k q * push φ q a y)
      = ∑ q, ∑ j, push φ j b y * loopM g k j (φ y) k q * push φ q a y := fun k => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    have : ∀ i, ∑ c, ∑ j, (push φ i c y * (pushM φ y)⁻¹ c k) *
        (push φ j b y * loopM g i j (φ y) k q * push φ q a y)
        = (if i = k then 1 else 0) * ∑ j, push φ j b y * loopM g i j (φ y) k q * push φ q a y := fun i => by
      rw [← inv1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
    simp only [this]; simp
  simp only [st, seen, ricci_loop sym, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The sum that closes two open indices, as a trace. -/
theorem contract_trace (A B : Matrix (Fin 4) (Fin 4) ℝ) : ∑ k, ∑ l, A k l * B k l = (A * B.transpose).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- **Einstein's curvature changes as a tensor.** Any smooth change of coordinates that can be undone only relabels
    it. The metric may be curved in any way. -/
theorem einstein_seen {φ : Smooth → Smooth} (hφ : ContDiff ℝ 3 φ) {g : Fin 4 → Fin 4 → Smooth → ℝ}
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) {y : Smooth}
    (hJ : (pushM φ y).det ≠ 0) (hd : (tableM g (φ y)).det ≠ 0) (a b : Fin 4) :
    einstein (seen φ g) a b y = ∑ i, ∑ j, push φ i a y * push φ j b y * einstein g i j (φ y) := by
  have R : tableM (ricci (seen φ g)) y = (pushM φ y).transpose * tableM (ricci g) (φ y) * pushM φ y := by
    rw [← seen_matrix]; ext a b; exact ricci_seen hφ hg sym hJ hd a b
  have s : ∑ k, ∑ l, inverse (seen φ g) k l y * ricci (seen φ g) k l y
      = ∑ k, ∑ l, inverse g k l (φ y) * ricci g k l (φ y) := by
    have e1 := contract_trace (tableM (seen φ g) y)⁻¹ (tableM (ricci (seen φ g)) y)
    have e2 := contract_trace (tableM g (φ y))⁻¹ (tableM (ricci g) (φ y))
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [R, ← inverse_seen hJ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm]
    simp only [mul_assoc]
  rw [einstein, s, ricci_seen hφ hg sym hJ hd]
  simp only [einstein]
  generalize ∑ k, ∑ l, inverse g k l (φ y) * ricci g k l (φ y) = S
  simp only [seen, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Any spacetime, any point -/

/-- **Every point of every smooth spacetime has a falling frame**, and there the truss counts Einstein's full
    curvature. The metric may be any symmetric one that can be inverted at x. The frame is a smooth map φ that starts
    at x and moves there as an invertible matrix E. In it the metric is flat (+1 or −1 in each direction) with no
    slope, and the truss rule gives −2 times Einstein's curvature, read along the directions of E. -/
theorem truss_counts_everywhere (g : Fin 4 → Fin 4 → Smooth → ℝ) (hg : ∀ i j, ContDiff ℝ 2 (g i j))
    (sym : ∀ i j, g i j = g j i) (x : Smooth) (hd : (Matrix.of fun i j => g i j x).det ≠ 0) :
    ∃ (φ : Smooth → Smooth) (E : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
      (∀ n, ContDiff ℝ n φ) ∧ φ 0 = x ∧ HasFDerivAt φ (Matrix.toLin' E).toContinuousLinearMap 0 ∧ E.det ≠ 0 ∧
      (∀ i, w i = 1 ∨ w i = -1) ∧ Falling w (seen φ g) 0 ∧
      (∀ a b, einstein (seen φ g) a b 0 = ∑ i, ∑ j, E i a * E j b * einstein g i j x) ∧
      ∀ a b, Settles (fun s => bend w (fun a b => read 0 s (seen φ g a b)) a b)
        (-2 * ∑ i, ∑ j, E i a * E j b * einstein g i j x) := by
  obtain ⟨E, w, hE, hw, st⟩ := straighten (tableM g x) (by ext i j; exact congrFun (sym j i) x) hd
  have w0 : ∀ i, w i ≠ 0 := fun i => by rcases hw i with h | h <;> rw [h] <;> norm_num
  obtain ⟨φ, rfl, cφ, φ0, dφ, _, sm, sy, fall⟩ := falling_frame_exists w w0 g hg sym x E st
  have P := pushM_fallMap sym x E
  have t : ∀ a b, einstein (seen (fallMap g x E) g) a b 0 = ∑ i, ∑ j, E i a * E j b * einstein g i j x :=
    fun a b => by
      rw [einstein_seen (cφ 3) hg sym (by rwa [P]) (by rw [φ0]; exact hd), φ0]
      have p : ∀ i a, push (fallMap g x E) i a 0 = E i a := fun i a => congrFun (congrFun P i) a
      simp only [p]
  refine ⟨_, E, w, cφ, φ0, dφ, hE, hw, fall, t, fun a b => ?_⟩
  rw [← t]; exact truss_counts_einstein w w0 _ sm sy 0 fall a b

/-- A table relabelled by an invertible matrix keeps all its content. -/
theorem relabel_inj {E : Matrix (Fin 4) (Fin 4) ℝ} (hE : E.det ≠ 0) (A B : Fin 4 → Fin 4 → ℝ) :
    (∀ a b, ∑ i, ∑ j, E i a * E j b * A i j = ∑ i, ∑ j, E i a * E j b * B i j) ↔ ∀ i j, A i j = B i j := by
  have m : ∀ (A : Fin 4 → Fin 4 → ℝ) a b,
      ∑ i, ∑ j, E i a * E j b * A i j = (E.transpose * Matrix.of A * E) a b := fun A a b => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun h i j => ?_, fun h a b => by simp only [h]⟩
  have e : E.transpose * Matrix.of A * E = E.transpose * Matrix.of B * E := by
    ext a b; rw [← m, ← m, h]
  have ut : IsUnit E.transpose.det := by rw [Matrix.det_transpose]; exact hE.isUnit
  have back : ∀ C : Matrix (Fin 4) (Fin 4) ℝ, E.transpose⁻¹ * (E.transpose * C * E) * E⁻¹ = C := fun C => by
    rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hE.isUnit, mul_one, ← mul_assoc,
      Matrix.nonsing_inv_mul _ ut, one_mul]
  have q := back (Matrix.of A)
  rw [e, back] at q
  exact (congrFun (congrFun q i) j).symm

/-- **Einstein's equations from any falling frame.** Let φ be any smooth change of coordinates that sees flat
    geometry with no slope at y. The truss law holds there, up to an error that shrinks faster than s², exactly when
    Einstein's equations G = 8πG·T hold at φ y in the coordinates first given. -/
theorem full_einstein_any_frame (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (G : ℝ) (g T : Fin 4 → Fin 4 → Smooth → ℝ)
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) (φ : Smooth → Smooth) (hφ : ContDiff ℝ 3 φ)
    (y : Smooth) (fall : Falling w (seen φ g) y) :
    (∀ a b, Tendsto (fun s => (bend w (fun a b => read y s (seen φ g a b)) a b 0
        - -(16 * π * G) * s ^ 2 * seen φ T a b y) / s ^ 2) (𝓝[>] 0) (𝓝 0))
      ↔ ∀ i j, einstein g i j (φ y) = 8 * π * G * T i j (φ y) := by
  have d : (pushM φ y).det * (tableM g (φ y)).det * (pushM φ y).det ≠ 0 := by
    have f : tableM (seen φ g) y = Matrix.diagonal fun i => (w i)⁻¹ := by
      ext i j; rw [Matrix.diagonal_apply]; exact fall.flat i j
    have := congrArg Matrix.det (seen_matrix φ g y)
    rw [f, Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    rw [← this]; exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hw i)
  have hJ : (pushM φ y).det ≠ 0 := right_ne_zero_of_mul d
  have hd : (tableM g (φ y)).det ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul d)
  rw [← relabel_inj hJ (fun i j => einstein g i j (φ y)) fun i j => 8 * π * G * T i j (φ y)]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [full_einstein w hw G _ (seen φ T) (seen_smooth hφ hg) (seen_symm φ sym) y fall a b,
    einstein_seen hφ hg sym hJ hd]
  have r : 8 * π * G * seen φ T a b y
      = ∑ i, ∑ j, push φ i a y * push φ j b y * (8 * π * G * T i j (φ y)) := by
    simp only [seen, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [r]; rfl

/-- **Einstein's equations, in any coordinates, at any point.** Take any smooth spacetime whose metric can be inverted
    at x, and any matter T. There is a falling frame φ at x, and the truss law holds in it, up to an error that
    shrinks faster than s², exactly when Einstein's equations G = 8πG·T hold at x in the coordinates first given. -/
theorem full_einstein_everywhere (G : ℝ) (g T : Fin 4 → Fin 4 → Smooth → ℝ) (hg : ∀ i j, ContDiff ℝ 2 (g i j))
    (sym : ∀ i j, g i j = g j i) (x : Smooth) (hd : (Matrix.of fun i j => g i j x).det ≠ 0) :
    ∃ (φ : Smooth → Smooth) (w : Fin 4 → ℝ), (∀ n, ContDiff ℝ n φ) ∧ φ 0 = x ∧ (pushM φ 0).det ≠ 0 ∧
      (∀ i, w i = 1 ∨ w i = -1) ∧ Falling w (seen φ g) 0 ∧
      ((∀ a b, Tendsto (fun s => (bend w (fun a b => read 0 s (seen φ g a b)) a b 0
          - -(16 * π * G) * s ^ 2 * seen φ T a b 0) / s ^ 2) (𝓝[>] 0) (𝓝 0))
        ↔ ∀ i j, einstein g i j x = 8 * π * G * T i j x) := by
  obtain ⟨E, w, hE, hw, st⟩ := straighten (tableM g x) (by ext i j; exact congrFun (sym j i) x) hd
  have w0 : ∀ i, w i ≠ 0 := fun i => by rcases hw i with h | h <;> rw [h] <;> norm_num
  obtain ⟨φ, rfl, cφ, φ0, _, _, _, _, fall⟩ := falling_frame_exists w w0 g hg sym x E st
  have e := full_einstein_any_frame w w0 G g T hg sym _ (cφ 3) 0 fall
  rw [φ0] at e
  exact ⟨_, w, cφ, φ0, by rwa [pushM_fallMap sym], hw, fall, e⟩

end SmoothLimit.FallingFrames

end QTS

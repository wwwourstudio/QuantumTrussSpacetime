/-
  QTS · Black holes and the expanding universe
  Friedmann's equations, black holes and orbits, from Einstein's equations.
  Section §107 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.HeavyPairs
import QTS.Gravity.BlackHoles
import QTS.Cosmology.Friedmann
import QTS.Space.OrbitsAndHoles

open Real

namespace QTS

/-! ## §107 Black holes and the expanding universe

Earlier sections borrow formulas from general relativity: the horizon radius (§12), Friedmann's equations (§17), and the
potentials for light and orbits (§47). Here they are derived from Einstein's equations, with the curvature defined in §101.

* A universe that expands evenly obeys Einstein's equations exactly when Friedmann's equations hold:
  `friedmann_iff_einstein`. Energy is then kept (`fluid_thins`), and the growth laws of §17 follow (`growth_exponent`).
* Black holes solve the equations with no matter (`black_hole`), also at the horizon (`black_hole_falling`), and no other
  round solution exists (`birkhoff`).
* The orbit potentials follow from free fall (`orbitV_derived`, `photonV_derived`), and so do Kepler's law and the photon
  sphere (`circle_falls`, `light_circles`).

What is not covered. Angles θ with sin θ = 0 are left out, because these coordinates break down there, and so is the
centre r = 0. Spinning and charged holes are not treated. Orbits are followed outside or inside the horizon, not
across it. -/

namespace SmoothLimit.HolesAndCosmos
open Filter Topology

/-! ### Curvature at a point, by plain arithmetic -/

/-- How straight lines bend at a point, from the inverse metric H and the metric's slopes Q there. -/
noncomputable def bendAt (H : Fin 4 → Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → Fin 4 → ℝ) (k i j : Fin 4) : ℝ :=
  ∑ l, H k l * ((Q l j i + Q l i j - Q i j l) / 2)

/-- The slope along m of that bending; R holds the metric's second slopes. -/
noncomputable def bendSlope (H : Fin 4 → Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (m k i j : Fin 4) : ℝ :=
  ∑ l, H k l * ((R l j m i + R l i m j - R i j m l) / 2 - ∑ b, Q l b m * bendAt H Q b i j)

/-- Ricci's curvature, by plain arithmetic from the metric's first and second slopes at one point. -/
noncomputable def ricciAt (H : Fin 4 → Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ k, (bendSlope H Q R k k i j - bendSlope H Q R j k i k)
    + ∑ k, ∑ l, (bendAt H Q k k l * bendAt H Q l i j - bendAt H Q k j l * bendAt H Q l i k)

/-- A smooth function has a slope everywhere nearby. -/
theorem near_diff {f : Smooth → ℝ} {x : Smooth} (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)

theorem slope_diff {f : Smooth → ℝ} {x : Smooth} (hf : ContDiffAt ℝ 2 f x) (k : Fin 4) :
    DifferentiableAt ℝ (slope k f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

theorem slope_slope {f : Smooth → ℝ} {x : Smooth} (hf : ContDiffAt ℝ 2 f x) (k l : Fin 4) :
    slope l (slope k f) x = d2 l k f x := by
  have := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single k (1 : ℝ) : Smooth) x)
  rw [slope, show slope k f = fun y => fderiv ℝ f y (Pi.single k 1) from rfl, this.fderiv]
  simp [d2]

theorem slope_congr {f h : Smooth → ℝ} {x : Smooth} (e : f =ᶠ[𝓝 x] h) (k : Fin 4) : slope k f x = slope k h x := by
  rw [slope, slope, e.fderiv_eq]

section general
variable {g : Fin 4 → Fin 4 → Smooth → ℝ} {x : Smooth} {H : Fin 4 → Fin 4 → ℝ}

/-- The inverse metric, known from one check at the point. -/
theorem inverse_at (hH : Matrix.of H * (Matrix.of fun i j => g i j x) = 1) (k l : Fin 4) : inverse g k l x = H k l := by
  rw [inverse, Matrix.inv_eq_left_inv hH]; rfl

theorem det_ne (hH : Matrix.of H * (Matrix.of fun i j => g i j x) = 1) : (Matrix.of fun i j => g i j x).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det hH
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

/-- How the inverse metric changes from point to point. -/
theorem inverse_slope (hg : ∀ i j, ContDiffAt ℝ 2 (g i j) x)
    (hH : Matrix.of H * (Matrix.of fun i j => g i j x) = 1) (k l : Fin 4) :
    DifferentiableAt ℝ (inverse g k l) x ∧
      ∀ m, slope m (inverse g k l) x = -∑ a, ∑ b, H k a * slope m (g a b) x * H b l := by
  have det0 := det_ne hH
  have cm : ContinuousAt (fun y => Matrix.of fun i j => g i j y) x :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hg i j).continuousAt
  have cd : ContinuousAt (fun y => (Matrix.of fun i j => g i j y).det) x :=
    (Continuous.matrix_det continuous_id).continuousAt.comp cm
  have cont : ∀ k l, ContinuousAt (inverse g k l) x := fun k l => by
    have e : inverse g k l = fun y => ((Matrix.of fun i j => g i j y).det)⁻¹ *
        (Matrix.of fun i j => g i j y).adjugate k l := by
      funext y; rw [inverse, Matrix.inv_def]; simp
    rw [e]
    exact (cd.inv₀ det0).mul
      (((Continuous.matrix_adjugate continuous_id).matrix_elem k l).continuousAt.comp cm)
  have hH' : (Matrix.of fun i j => g i j x) * Matrix.of H = 1 := mul_eq_one_comm.mp hH
  have key : inverse g k l =ᶠ[𝓝 x] fun y => H k l -
      ∑ a, ∑ b, inverse g k a y * ((g a b y - g a b x) * H b l) := by
    filter_upwards [cd.eventually_ne det0] with y hy
    have u : (Matrix.of fun i j => g i j y)⁻¹ * (Matrix.of fun i j => g i j y) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy)
    have v : (Matrix.of fun i j => g i j y)⁻¹ = Matrix.of H - (Matrix.of fun i j => g i j y)⁻¹ *
        (((Matrix.of fun i j => g i j y) - Matrix.of fun i j => g i j x) * Matrix.of H) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hH', ← Matrix.mul_assoc, u, one_mul, mul_one]; abel
    have w := congrFun (congrFun v k) l
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum] at w
    exact w
  have d := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    slope_mul_zero (inverse g k a) (fun y => (g a b y - g a b x) * H b l) x (cont k a) (by simp)
      ((((hg a b).differentiableAt (by norm_num)).sub_const _).mul_const _)
  have d' := (d.const_sub (H k l)).congr_of_eventuallyEq key
  refine ⟨d'.differentiableAt, fun m => ?_⟩
  rw [slope, d'.fderiv]
  simp only [neg_apply, sum_apply, smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [fderiv_mul_const (((hg a b).differentiableAt (by norm_num)).sub_const _), fderiv_sub_const, inverse_at hH]
  simp only [smul_apply, smul_eq_mul, slope]; ring

/-- **Curvature by plain arithmetic.** At any point of any smooth spacetime, Ricci's curvature is a finite sum built from
    the metric's inverse, its slopes and its second slopes at that point. -/
theorem ricci_at (hg : ∀ i j, ContDiffAt ℝ 2 (g i j) x) (hH : Matrix.of H * (Matrix.of fun i j => g i j x) = 1)
    (i j : Fin 4) :
    ricci g i j x = ricciAt H (fun i j k => slope k (g i j) x) (fun i j k l => d2 k l (g i j) x) i j := by
  have gam : ∀ k i j, christoffel g k i j x = bendAt H (fun i j k => slope k (g i j) x) k i j := fun k i j => by
    simp only [christoffel, bendAt, inverse_at hH]
  have dgam : ∀ m k i j, slope m (christoffel g k i j) x
      = bendSlope H (fun i j k => slope k (g i j) x) (fun i j k l => d2 k l (g i j) x) m k i j := fun m k i j => by
    have inner : ∀ l, HasFDerivAt (fun y => (slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2)
        ((1 / 2 : ℝ) • (fderiv ℝ (slope i (g l j)) x + fderiv ℝ (slope j (g l i)) x - fderiv ℝ (slope l (g i j)) x)) x :=
      fun l => by
        have := (((slope_diff (hg l j) i).hasFDerivAt.fun_add (slope_diff (hg l i) j).hasFDerivAt).fun_sub
          (slope_diff (hg i j) l).hasFDerivAt).const_mul (1 / 2 : ℝ)
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        simp only; ring
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (inverse_slope hg hH k l).1.hasFDerivAt.fun_mul (inner l)
    have s : ∀ l, fderiv ℝ (inverse g k l) x (Pi.single m 1) = -∑ a, ∑ b, H k a * slope m (g a b) x * H b l :=
      fun l => (inverse_slope hg hH k l).2 m
    have t : ∀ (f : Smooth → ℝ) n, ContDiffAt ℝ 2 f x → fderiv ℝ (slope n f) x (Pi.single m 1) = d2 m n f x :=
      fun f n hf => slope_slope hf n m
    rw [slope, show christoffel g k i j = fun y => ∑ l, inverse g k l y *
      ((slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2) from rfl, h.fderiv]
    simp only [sum_apply, add_apply, sub_apply, smul_apply, smul_eq_mul, s, t _ _ (hg _ _), inverse_at hH]
    simp only [bendSlope, bendAt, Fin.sum_univ_four]
    ring
  simp only [ricci, gam, dgam, ricciAt]

theorem einstein_at (hH : Matrix.of H * (Matrix.of fun i j => g i j x) = 1) (i j : Fin 4) :
    einstein g i j x = ricci g i j x - g i j x / 2 * ∑ k, ∑ l, H k l * ricci g k l x := by
  simp only [einstein, inverse_at hH]
end general

/-! ### Slopes of simple functions -/

/-- Slopes of a function of one coordinate. -/
theorem slope_one {u : ℝ → ℝ} {c : Fin 4} {x : Smooth} (hu : DifferentiableAt ℝ u (x c)) (k : Fin 4) :
    slope k (fun y => u (y c)) x = if k = c then deriv u (x c) else 0 := by
  have p := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).hasFDerivAt (x := x)
  have := hu.hasDerivAt.comp_hasFDerivAt x p
  rw [slope, show (fun y : Smooth => u (y c)) = u ∘ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c) from rfl,
    this.fderiv]
  simp [Pi.single_apply, eq_comm]

theorem contDiff_one {u : ℝ → ℝ} {c : Fin 4} {x : Smooth} (hu : ContDiffAt ℝ 2 u (x c)) :
    ContDiffAt ℝ 2 (fun y : Smooth => u (y c)) x :=
  hu.comp x (show ContDiffAt ℝ 2 (fun y : Smooth => y c) x by fun_prop)

theorem d2_one {u : ℝ → ℝ} {c : Fin 4} {x : Smooth} (hu : ContDiffAt ℝ 2 u (x c)) (k l : Fin 4) :
    d2 k l (fun y => u (y c)) x = if k = c ∧ l = c then deriv (deriv u) (x c) else 0 := by
  have near : ∀ᶠ y : Smooth in 𝓝 x, DifferentiableAt ℝ u (y c) :=
    (continuous_apply c).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num))
  rw [← slope_slope (contDiff_one hu)]
  by_cases e : l = c
  · have q : slope l (fun y => u (y c)) =ᶠ[𝓝 x] fun y => deriv u (y c) := by
      filter_upwards [near] with y hy; rw [slope_one hy, ite_eq_left e]
    have du : DifferentiableAt ℝ (deriv u) (x c) := by
      have := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const (1 : ℝ))
      simpa only [fderiv_apply_one_eq_deriv] using this
    rw [slope_congr q, slope_one du]; simp [e]
  · have q : slope l (fun y => u (y c)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [near] with y hy; rw [slope_one hy, ite_eq_right e]
    rw [slope_congr q]; simp [slope, e]

theorem slope_mul {f h : Smooth → ℝ} {x : Smooth} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (k : Fin 4) :
    slope k (fun y => f y * h y) x = f x * slope k h x + slope k f x * h x := by
  rw [slope, fderiv_fun_mul hf hh]; simp [slope, mul_comm]

theorem d2_mul {f h : Smooth → ℝ} {x : Smooth} (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x) (k l : Fin 4) :
    d2 k l (fun y => f y * h y) x
      = f x * d2 k l h x + slope k f x * slope l h x + slope l f x * slope k h x + d2 k l f x * h x := by
  have q : slope l (fun y => f y * h y) =ᶠ[𝓝 x] fun y => f y * slope l h y + slope l f y * h y := by
    filter_upwards [near_diff hf, near_diff hh] with y a b; exact slope_mul a b l
  have a := hf.differentiableAt (by norm_num)
  have b := hh.differentiableAt (by norm_num)
  have add : ∀ p q : Smooth → ℝ, DifferentiableAt ℝ p x → DifferentiableAt ℝ q x →
      slope k (fun y => p y + q y) x = slope k p x + slope k q x := fun p q hp hq => by
    rw [slope, fderiv_fun_add hp hq]; rfl
  rw [← slope_slope (hf.mul hh), slope_congr q, add _ _ (a.fun_mul (slope_diff hh l)) ((slope_diff hf l).fun_mul b),
    slope_mul a (slope_diff hh l), slope_mul (slope_diff hf l) b, slope_slope hf, slope_slope hh]
  ring

theorem d2_comm {f : Smooth → ℝ} {x : Smooth} (hf : ContDiffAt ℝ 2 f x) (k l : Fin 4) : d2 k l f x = d2 l k f x :=
  (hf.isSymmSndFDerivAt (by simp)) _ _

theorem slope_neg (f : Smooth → ℝ) (x : Smooth) (k : Fin 4) : slope k (fun y => -f y) x = -slope k f x := by
  rw [slope, fderiv_fun_neg]; rfl

theorem d2_neg (f : Smooth → ℝ) (x : Smooth) (k l : Fin 4) : d2 k l (fun y => -f y) x = -d2 k l f x := by
  rw [d2, show fderiv ℝ (fun y => -f y) = fun y => -fderiv ℝ f y from funext fun y => fderiv_fun_neg, fderiv_fun_neg]; rfl

theorem slope_const (c : ℝ) (x : Smooth) (k : Fin 4) : slope k (fun _ => c) x = 0 := by simp [slope]

theorem d2_const (c : ℝ) (x : Smooth) (k l : Fin 4) : d2 k l (fun _ => c) x = 0 := by
  rw [d2, show fderiv ℝ (fun _ : Smooth => c) = fun _ => 0 from funext fun y => by simp]; simp

/-- A metric with no cross terms: q i is the squared length of one step along i. -/
def diagonal (q : Fin 4 → Smooth → ℝ) (i j : Fin 4) (y : Smooth) : ℝ := if i = j then q i y else 0

section diag
variable {q : Fin 4 → Smooth → ℝ} {x : Smooth}

theorem diagonal_slope (i j k : Fin 4) : slope k (diagonal q i j) x = if i = j then slope k (q i) x else 0 := by
  by_cases e : i = j
  · rw [show diagonal q i j = q i from funext fun y => ite_eq_left e, ite_eq_left e]
  · rw [show diagonal q i j = fun _ => 0 from funext fun y => ite_eq_right e, ite_eq_right e, slope_const]

theorem diagonal_d2 (i j k l : Fin 4) : d2 k l (diagonal q i j) x = if i = j then d2 k l (q i) x else 0 := by
  by_cases e : i = j
  · rw [show diagonal q i j = q i from funext fun y => ite_eq_left e, ite_eq_left e]
  · rw [show diagonal q i j = fun _ => 0 from funext fun y => ite_eq_right e, ite_eq_right e, d2_const]

theorem diagonal_smooth (hq : ∀ i, ContDiffAt ℝ 2 (q i) x) (i j : Fin 4) : ContDiffAt ℝ 2 (diagonal q i j) x := by
  by_cases e : i = j
  · rw [show diagonal q i j = q i from funext fun y => ite_eq_left e]; exact hq i
  · rw [show diagonal q i j = fun _ => 0 from funext fun y => ite_eq_right e]; exact contDiffAt_const

theorem diagonal_inverse (h0 : ∀ i, q i x ≠ 0) :
    (Matrix.of fun i j => if i = j then (q i x)⁻¹ else 0) * (Matrix.of fun i j => diagonal q i j x) = 1 := by
  have a : (Matrix.of fun i j => if i = j then (q i x)⁻¹ else 0) = Matrix.diagonal fun i => (q i x)⁻¹ := by
    ext i j; simp [Matrix.diagonal_apply]
  have b : (Matrix.of fun i j => diagonal q i j x) = Matrix.diagonal fun i => q i x := by
    ext i j; simp [Matrix.diagonal_apply, diagonal]
  rw [a, b, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun i => inv_mul_cancel₀ (h0 i))

/-- The bending, for a metric with no cross terms. -/
noncomputable def diagBend (v : Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → ℝ) (k i j : Fin 4) : ℝ :=
  ((if k = j then Q k i else 0) + (if k = i then Q k j else 0) - if i = j then Q i k else 0) / (2 * v k)

/-- Its slope along m. -/
noncomputable def diagBendSlope (v : Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → ℝ) (R : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (m k i j : Fin 4) : ℝ :=
  ((if k = j then R k m i else 0) + (if k = i then R k m j else 0) - if i = j then R i m k else 0) / (2 * v k)
    - Q k m * diagBend v Q k i j / v k

/-- Ricci's curvature for a metric with no cross terms. -/
theorem ricci_diagonal (hq : ∀ i, ContDiffAt ℝ 2 (q i) x) (h0 : ∀ i, q i x ≠ 0) {v : Fin 4 → ℝ}
    {Q : Fin 4 → Fin 4 → ℝ} {R : Fin 4 → Fin 4 → Fin 4 → ℝ} (hv : ∀ i, q i x = v i)
    (hQ : ∀ i k, slope k (q i) x = Q i k) (hR : ∀ i k l, d2 k l (q i) x = R i k l) (i j : Fin 4) :
    ricci (diagonal q) i j x = ∑ k, (diagBendSlope v Q R k k i j - diagBendSlope v Q R j k i k)
      + ∑ k, ∑ l, (diagBend v Q k k l * diagBend v Q l i j - diagBend v Q k j l * diagBend v Q l i k) := by
  have b : ∀ k i j, bendAt (fun i j => if i = j then (q i x)⁻¹ else 0)
      (fun i j k => slope k (diagonal q i j) x) k i j = diagBend v Q k i j := fun k i j => by
    simp only [bendAt, diagonal_slope, hQ, hv, diagBend, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_comm (2 : ℝ), ← div_div, div_right_comm, inv_mul_eq_div]
  have c : ∀ m k i j, bendSlope (fun i j => if i = j then (q i x)⁻¹ else 0)
      (fun i j k => slope k (diagonal q i j) x) (fun i j k l => d2 k l (diagonal q i j) x) m k i j
      = diagBendSlope v Q R m k i j := fun m k i j => by
    simp only [bendSlope, b]
    simp only [diagonal_slope, diagonal_d2, hQ, hR, hv, diagBendSlope, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_sub, inv_mul_eq_div, inv_mul_eq_div, div_div]
  rw [ricci_at (diagonal_smooth hq) (diagonal_inverse h0)]
  simp only [ricciAt, b, c]

theorem einstein_diagonal (h0 : ∀ i, q i x ≠ 0) (i j : Fin 4) :
    einstein (diagonal q) i j x
      = ricci (diagonal q) i j x - diagonal q i j x / 2 * ∑ k, ricci (diagonal q) k k x / q k x := by
  rw [einstein_at (diagonal_inverse h0)]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, inv_mul_eq_div]
end diag

/-! ### Expanding universe -/

/-- An expanding universe: space stretches by a(t), the same in every place and direction; t is direction 0. -/
def expanding (a : ℝ → ℝ) : Fin 4 → Fin 4 → Smooth → ℝ :=
  diagonal fun i y => if i = 0 then -1 else a (y 0) ^ 2

section cosmos
variable {a : ℝ → ℝ} {x : Smooth}

theorem expanding_ricci (ha : ContDiffAt ℝ 2 a (x 0)) (h0 : a (x 0) ≠ 0) (i j : Fin 4) :
    ricci (expanding a) i j x = if i = j then (if i = 0 then -3 * deriv (deriv a) (x 0) / a (x 0)
      else a (x 0) * deriv (deriv a) (x 0) + 2 * deriv a (x 0) ^ 2) else 0 := by
  have c := contDiff_one (c := 0) ha
  have da := ha.differentiableAt (by norm_num)
  have dc := c.differentiableAt (by norm_num)
  rw [expanding, ricci_diagonal (v := fun i => if i = 0 then -1 else a (x 0) ^ 2)
    (Q := fun i k => if i = 0 then 0 else if k = 0 then 2 * a (x 0) * deriv a (x 0) else 0)
    (R := fun i k l => if i = 0 then 0 else if k = 0 ∧ l = 0 then
      2 * (deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0)) else 0)]
  · fin_cases i <;> fin_cases j <;>
      simp [diagBend, diagBendSlope, Fin.sum_univ_four] <;> field_simp <;> ring
  · intro i; by_cases e : i = 0
    · simp only [e, ite_true]; exact contDiffAt_const
    · simp only [e, ite_false]; exact c.pow 2
  · intro i; by_cases e : i = 0 <;> simp [e, h0]
  · intro i; rfl
  · intro i k; by_cases e : i = 0
    · simp only [e, ite_true, slope_const]
    · simp only [e, ite_false, pow_two]
      rw [slope_mul dc dc, slope_one da]; split_ifs <;> ring
  · intro i k l; by_cases e : i = 0
    · simp only [e, ite_true, d2_const]
    · simp only [e, ite_false, pow_two]
      rw [d2_mul c c, slope_one da, slope_one da, d2_one ha]
      by_cases e1 : k = 0 <;> by_cases e2 : l = 0 <;> simp [e1, e2]; ring

/-- **Curvature of an expanding universe.** Along time it is 3 (a'/a)², along each direction of space it is
    −(2 a a'' + a'²), and there are no cross terms. -/
theorem expanding_einstein (ha : ContDiffAt ℝ 2 a (x 0)) (h0 : a (x 0) ≠ 0) (i j : Fin 4) :
    einstein (expanding a) i j x = if i = j then (if i = 0 then 3 * (deriv a (x 0) / a (x 0)) ^ 2
      else -(2 * a (x 0) * deriv (deriv a) (x 0) + deriv a (x 0) ^ 2)) else 0 := by
  have n : ∀ i : Fin 4, (fun i (y : Smooth) => if i = 0 then -1 else a (y 0) ^ 2) i x ≠ 0 := fun i => by
    by_cases e : i = 0 <;> simp [e, h0]
  have r := expanding_ricci ha h0
  rw [expanding] at r ⊢
  rw [einstein_diagonal n]
  simp only [r, Fin.sum_univ_four, diagonal]
  by_cases e : i = j
  · subst e
    by_cases e' : i = 0
    · subst e'; simp; field_simp; ring
    · simp [e']; field_simp; ring
  · simp [e]

end cosmos

/-! ### Round spacetimes -/

/-- A round spacetime in coordinates (t, r, θ, φ): clocks run at rate √α, struts that point outward have squared
    length β, and a sphere at r has area 4πr². -/
noncomputable def spherical (α β : Smooth → ℝ) : Fin 4 → Fin 4 → Smooth → ℝ :=
  diagonal ![fun y => -α y, β, fun y => y 1 ^ 2, fun y => y 1 ^ 2 * sin (y 2) ^ 2]

/-- A field that is the same in every direction: near x it does not change with the angles θ and φ. -/
def Round (f : Smooth → ℝ) (x : Smooth) : Prop := ∀ᶠ y in 𝓝 x, slope 2 f y = 0 ∧ slope 3 f y = 0

theorem Round.d2_zero {f : Smooth → ℝ} {x : Smooth} (h : Round f x) (hf : ContDiffAt ℝ 2 f x) (k : Fin 4) :
    d2 k 2 f x = 0 ∧ d2 k 3 f x = 0 ∧ d2 2 k f x = 0 ∧ d2 3 k f x = 0 := by
  have a : d2 k 2 f x = 0 := by
    rw [← slope_slope hf, slope_congr (h := fun _ => 0) (h.mono fun _ p => p.1), slope_const]
  have b : d2 k 3 f x = 0 := by
    rw [← slope_slope hf, slope_congr (h := fun _ => 0) (h.mono fun _ p => p.2), slope_const]
  exact ⟨a, b, d2_comm hf 2 k ▸ a, d2_comm hf 3 k ▸ b⟩

theorem sq_smooth (x : Smooth) : ContDiffAt ℝ 2 (fun y : Smooth => y 1 ^ 2) x :=
  by fun_prop

theorem sin_smooth (x : Smooth) : ContDiffAt ℝ 2 (fun y : Smooth => sin (y 2) ^ 2) x :=
  by fun_prop

theorem sq_slope (x : Smooth) (k : Fin 4) : slope k (fun y => y 1 ^ 2) x = if k = 1 then 2 * x 1 else 0 := by
  rw [slope_one (u := fun t => t ^ 2) (by fun_prop)]; simp

theorem sq_d2 (x : Smooth) (k l : Fin 4) : d2 k l (fun y => y 1 ^ 2) x = if k = 1 ∧ l = 1 then 2 else 0 := by
  rw [d2_one (u := fun t => t ^ 2) (by fun_prop), show deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t from
    funext fun t => by simp]
  simp

theorem sin_sq_deriv : deriv (fun t => sin t ^ 2) = fun t => 2 * (sin t * cos t) :=
  funext fun t => by rw [((hasDerivAt_sin t).fun_pow 2).deriv]; ring

theorem sin_slope (x : Smooth) (k : Fin 4) :
    slope k (fun y => sin (y 2) ^ 2) x = if k = 2 then 2 * (sin (x 2) * cos (x 2)) else 0 := by
  rw [slope_one (u := fun t => sin t ^ 2) (by fun_prop), sin_sq_deriv]

theorem sin_d2 (x : Smooth) (k l : Fin 4) :
    d2 k l (fun y => sin (y 2) ^ 2) x = if k = 2 ∧ l = 2 then 2 * (cos (x 2) ^ 2 - sin (x 2) ^ 2) else 0 := by
  rw [d2_one (u := fun t => sin t ^ 2) (by fun_prop), sin_sq_deriv,
    (((hasDerivAt_sin (x 2)).fun_mul (hasDerivAt_cos (x 2))).const_mul 2).deriv]
  congr 1; ring

theorem cap_slope (x : Smooth) (k : Fin 4) : slope k (fun y => y 1 ^ 2 * sin (y 2) ^ 2) x =
    ![0, 2 * x 1 * sin (x 2) ^ 2, 2 * x 1 ^ 2 * sin (x 2) * cos (x 2), 0] k := by
  rw [slope_mul ((sq_smooth x).differentiableAt (by norm_num)) ((sin_smooth x).differentiableAt (by norm_num)),
    sq_slope, sin_slope]
  fin_cases k <;> simp; ring

theorem cap_d2 (x : Smooth) (k l : Fin 4) : d2 k l (fun y => y 1 ^ 2 * sin (y 2) ^ 2) x =
    ![![0, 0, 0, 0], ![0, 2 * sin (x 2) ^ 2, 4 * x 1 * sin (x 2) * cos (x 2), 0],
      ![0, 4 * x 1 * sin (x 2) * cos (x 2), 2 * x 1 ^ 2 * (cos (x 2) ^ 2 - sin (x 2) ^ 2), 0], ![0, 0, 0, 0]] k l := by
  rw [d2_mul (sq_smooth x) (sin_smooth x), sq_slope, sin_slope, sq_slope, sin_slope, sin_d2, sq_d2]
  fin_cases k <;> fin_cases l <;> simp <;> ring

/-- The bending in a round spacetime, listed out. -/
theorem round_bend {a b r s : ℝ} (c a1 a2 b1 b2 : ℝ) (_ : a ≠ 0) (b0 : b ≠ 0) (r0 : r ≠ 0) (s0 : s ≠ 0) (k i j : Fin 4) :
    diagBend ![-a, b, r ^ 2, r ^ 2 * s ^ 2] ![![-a1, -a2, 0, 0], ![b1, b2, 0, 0], ![0, 2 * r, 0, 0],
      ![0, 2 * r * s ^ 2, 2 * r ^ 2 * s * c, 0]] k i j =
    ![![![a1 / (2 * a), a2 / (2 * a), 0, 0], ![a2 / (2 * a), b1 / (2 * a), 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![a2 / (2 * b), b1 / (2 * b), 0, 0], ![b1 / (2 * b), b2 / (2 * b), 0, 0], ![0, 0, -r / b, 0],
        ![0, 0, 0, -r * s ^ 2 / b]],
      ![![0, 0, 0, 0], ![0, 0, 1 / r, 0], ![0, 1 / r, 0, 0], ![0, 0, 0, -s * c]],
      ![![0, 0, 0, 0], ![0, 0, 0, 1 / r], ![0, 0, 0, c / s], ![0, 1 / r, c / s, 0]]] k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [diagBend] <;> field_simp

/-- Ricci's curvature in a round spacetime, as plain arithmetic. -/
theorem round_arith {a b r s c : ℝ} (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℝ) (a0 : a ≠ 0) (b0 : b ≠ 0) (r0 : r ≠ 0)
    (s0 : s ≠ 0) (sc : c ^ 2 = 1 - s ^ 2) (i j : Fin 4) {v : Fin 4 → ℝ} {Q : Fin 4 → Fin 4 → ℝ}
    {R : Fin 4 → Fin 4 → Fin 4 → ℝ} (hv : v = ![-a, b, r ^ 2, r ^ 2 * s ^ 2])
    (hQ : Q = ![![-a1, -a2, 0, 0], ![b1, b2, 0, 0], ![0, 2 * r, 0, 0], ![0, 2 * r * s ^ 2, 2 * r ^ 2 * s * c, 0]])
    (hR : R = ![![![-a3, -a4, 0, 0], ![-a4, -a5, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![b3, b4, 0, 0], ![b4, b5, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 2 * s ^ 2, 4 * r * s * c, 0], ![0, 4 * r * s * c, 2 * r ^ 2 * (c ^ 2 - s ^ 2), 0],
        ![0, 0, 0, 0]]]) :
    ∑ k, (diagBendSlope v Q R k k i j - diagBendSlope v Q R j k i k)
      + ∑ k, ∑ l, (diagBend v Q k k l * diagBend v Q l i j - diagBend v Q k j l * diagBend v Q l i k) =
      (let w := a5 - b3
       let n := 1 - 1 / b + r * b2 / (2 * b ^ 2) - r * a2 / (2 * a * b)
       ![![w / (2 * b) - a2 * b2 / (4 * b ^ 2) + b1 ^ 2 / (4 * b ^ 2) - a2 ^ 2 / (4 * a * b) + a1 * b1 / (4 * a * b)
            + a2 / (r * b), b1 / (r * b), 0, 0],
         ![b1 / (r * b), -w / (2 * a) + a2 * b2 / (4 * a * b) - b1 ^ 2 / (4 * a * b) + a2 ^ 2 / (4 * a ^ 2)
            - a1 * b1 / (4 * a ^ 2) + b2 / (r * b), 0, 0],
         ![0, 0, n, 0], ![0, 0, 0, s ^ 2 * n]] i j) := by
  have B := round_bend c a1 a2 b1 b2 a0 b0 r0 s0
  rw [← hv, ← hQ] at B
  simp only [diagBendSlope, B, Fin.sum_univ_four]
  subst hv hQ hR
  clear B
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> (try simp only [sc]) <;> ring

section round
variable {α β : Smooth → ℝ} {x : Smooth}

theorem spherical_ne (a0 : α x ≠ 0) (b0 : β x ≠ 0) (r0 : x 1 ≠ 0) (s0 : sin (x 2) ≠ 0) (i : Fin 4) :
    (![fun y => -α y, β, fun y => y 1 ^ 2, fun y => y 1 ^ 2 * sin (y 2) ^ 2] : Fin 4 → Smooth → ℝ) i x ≠ 0 := by
  fin_cases i <;> simp [a0, b0, r0, s0]

/-- Ricci's curvature along time, outward and around, in any round spacetime, and the one cross term. -/
theorem spherical_ricci (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (rα : Round α x) (rβ : Round β x)
    (a0 : α x ≠ 0) (b0 : β x ≠ 0) (r0 : x 1 ≠ 0) (s0 : sin (x 2) ≠ 0) (i j : Fin 4) :
    ricci (spherical α β) i j x =
      (let a := α x; let b := β x; let r := x 1
       let at' := slope 0 α x; let ar := slope 1 α x; let bt := slope 0 β x; let br := slope 1 β x
       let w := d2 1 1 α x - d2 0 0 β x
       let n := 1 - 1 / b + r * br / (2 * b ^ 2) - r * ar / (2 * a * b)
       ![![w / (2 * b) - ar * br / (4 * b ^ 2) + bt ^ 2 / (4 * b ^ 2) - ar ^ 2 / (4 * a * b) + at' * bt / (4 * a * b)
            + ar / (r * b), bt / (r * b), 0, 0],
         ![bt / (r * b), -w / (2 * a) + ar * br / (4 * a * b) - bt ^ 2 / (4 * a * b) + ar ^ 2 / (4 * a ^ 2)
            - at' * bt / (4 * a ^ 2) + br / (r * b), 0, 0],
         ![0, 0, n, 0], ![0, 0, 0, sin (x 2) ^ 2 * n]] i j) := by
  rw [spherical, ricci_diagonal (v := ![-α x, β x, x 1 ^ 2, x 1 ^ 2 * sin (x 2) ^ 2])
    (Q := ![![-slope 0 α x, -slope 1 α x, 0, 0], ![slope 0 β x, slope 1 β x, 0, 0], ![0, 2 * x 1, 0, 0],
      ![0, 2 * x 1 * sin (x 2) ^ 2, 2 * x 1 ^ 2 * sin (x 2) * cos (x 2), 0]])
    (R := ![![![-d2 0 0 α x, -d2 0 1 α x, 0, 0], ![-d2 0 1 α x, -d2 1 1 α x, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![d2 0 0 β x, d2 0 1 β x, 0, 0], ![d2 0 1 β x, d2 1 1 β x, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 2 * sin (x 2) ^ 2, 4 * x 1 * sin (x 2) * cos (x 2), 0],
        ![0, 4 * x 1 * sin (x 2) * cos (x 2), 2 * x 1 ^ 2 * (cos (x 2) ^ 2 - sin (x 2) ^ 2), 0], ![0, 0, 0, 0]]])]
  · exact round_arith _ _ _ _ _ _ _ _ _ _ a0 b0 r0 s0 (by rw [← sin_sq_add_cos_sq (x 2)]; ring) i j rfl rfl rfl
  · intro i; fin_cases i
    · exact hα.neg
    · exact hβ
    · exact sq_smooth x
    · exact (sq_smooth x).mul (sin_smooth x)
  · exact spherical_ne a0 b0 r0 s0
  · intro i; fin_cases i <;> rfl
  · intro i k; fin_cases i
    · change slope k (fun y => -α y) x = _
      rw [slope_neg]; fin_cases k <;> simp [rα.self_of_nhds]
    · change slope k β x = _
      fin_cases k <;> simp [rβ.self_of_nhds]
    · exact (sq_slope x k).trans (by fin_cases k <;> simp)
    · exact cap_slope x k
  · intro i k l; fin_cases i
    · change d2 k l (fun y => -α y) x = _
      rw [d2_neg]; fin_cases k <;> fin_cases l <;> simp [rα.d2_zero hα, d2_comm hα 1 0]
    · change d2 k l β x = _
      fin_cases k <;> fin_cases l <;> simp [rβ.d2_zero hβ, d2_comm hβ 1 0]
    · exact (sq_d2 x k l).trans (by fin_cases k <;> fin_cases l <;> simp)
    · exact cap_d2 x k l

/-- **Curvature of any round spacetime**, which may change with time. -/
theorem spherical_einstein (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (rα : Round α x) (rβ : Round β x)
    (a0 : α x ≠ 0) (b0 : β x ≠ 0) (r0 : x 1 ≠ 0) (s0 : sin (x 2) ≠ 0) (i j : Fin 4) :
    einstein (spherical α β) i j x =
      (let a := α x; let b := β x; let r := x 1
       let at' := slope 0 α x; let ar := slope 1 α x; let bt := slope 0 β x; let br := slope 1 β x
       let w := d2 1 1 α x - d2 0 0 β x
       let n := r * (2 * r * a * b * w - r * a * ar * br + r * a * bt ^ 2 - r * b * ar ^ 2 + r * b * at' * bt
        - 2 * a ^ 2 * br + 2 * a * b * ar) / (4 * a ^ 2 * b ^ 2)
       ![![a * (r * br + b ^ 2 - b) / (r ^ 2 * b ^ 2), bt / (r * b), 0, 0],
         ![bt / (r * b), (r * ar - a * b + a) / (r ^ 2 * a), 0, 0],
         ![0, 0, n, 0], ![0, 0, 0, sin (x 2) ^ 2 * n]] i j) := by
  have R := spherical_ricci hα hβ rα rβ a0 b0 r0 s0
  rw [spherical] at R ⊢
  rw [einstein_diagonal (spherical_ne a0 b0 r0 s0)]
  simp only [R, Fin.sum_univ_four]
  clear R
  have v : ∀ i, (![fun y => -α y, β, fun y => y 1 ^ 2, fun y => y 1 ^ 2 * sin (y 2) ^ 2] : Fin 4 → Smooth → ℝ) i x
      = ![-α x, β x, x 1 ^ 2, x 1 ^ 2 * sin (x 2) ^ 2] i := fun i => by fin_cases i <;> rfl
  simp only [diagonal, v]
  clear v
  generalize d2 1 1 α x - d2 0 0 β x = w
  generalize slope 0 α x = a1, slope 1 α x = a2, slope 0 β x = b1, slope 1 β x = b2
  generalize α x = a at *
  generalize β x = b at *
  generalize x 1 = r at *
  generalize sin (x 2) = s at *
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
end round

/-! ### What the fluid does to an expanding universe -/

/-- A fluid spread evenly and at rest: energy density ρ and pressure p, the same everywhere at a given time. -/
def fluid (a ρ p : ℝ → ℝ) (i j : Fin 4) (y : Smooth) : ℝ :=
  if i = j then (if i = 0 then ρ (y 0) else p (y 0) * a (y 0) ^ 2) else 0

section cosmos
variable {a ρ p : ℝ → ℝ} {x : Smooth} {G : ℝ}

/-- **Friedmann's equations are Einstein's equations.** In a universe that expands evenly and holds an even fluid,
    G = 8πG·T holds at a point exactly when both of Friedmann's equations hold there. -/
theorem friedmann_iff_einstein (ha : ContDiffAt ℝ 2 a (x 0)) (h0 : a (x 0) ≠ 0) :
    (∀ i j, einstein (expanding a) i j x = 8 * π * G * fluid a ρ p i j x) ↔
      (deriv a (x 0) / a (x 0)) ^ 2 = 8 * π * G / 3 * ρ (x 0) ∧
        deriv (deriv a) (x 0) / a (x 0) = -(4 * π * G / 3) * (ρ (x 0) + 3 * p (x 0)) := by
  simp only [expanding_einstein ha h0, fluid]
  constructor
  · intro h
    have e0 := h 0 0
    have e1 := h 1 1
    simp only [ite_true, one_ne_zero, ite_false] at e0 e1
    have f0 : (deriv a (x 0) / a (x 0)) ^ 2 = 8 * π * G / 3 * ρ (x 0) := by linarith
    refine ⟨f0, ?_⟩
    have f1 : 2 * (deriv (deriv a) (x 0) / a (x 0)) + (deriv a (x 0) / a (x 0)) ^ 2 = -(8 * π * G * p (x 0)) := by
      field_simp; linarith
    linarith
  · rintro ⟨f0, f1⟩ i j
    by_cases e : i = j
    · subst e
      by_cases e' : i = 0
      · simp only [e', ite_true]; linarith
      · simp only [e', ite_true, ite_false]
        have : -(2 * a (x 0) * deriv (deriv a) (x 0) + deriv a (x 0) ^ 2) = -(2 * (deriv (deriv a) (x 0) / a (x 0))
          + (deriv a (x 0) / a (x 0)) ^ 2) * a (x 0) ^ 2 := by field_simp
        rw [this, f0, f1]; ring
    · simp [e]

/-- **Energy is kept.** If Einstein's equations hold around a moment, the fluid thins out at the rate
    ρ' = −3 (a'/a)(ρ + p). This is not assumed; the curvature forces it. -/
theorem fluid_thins (hG : G ≠ 0) (ha : ContDiffAt ℝ 2 a (x 0)) (h0 : a (x 0) ≠ 0)
    (law : ∀ᶠ y in 𝓝 x, ∀ i j, einstein (expanding a) i j y = 8 * π * G * fluid a ρ p i j y) :
    HasDerivAt ρ (-3 * (deriv a (x 0) / a (x 0)) * (ρ (x 0) + p (x 0))) (x 0) := by
  have pi0 := pi_ne_zero
  have up : Tendsto (fun s => Function.update x 0 s) (𝓝 (x 0)) (𝓝 x) := by
    have : Continuous fun s => Function.update x 0 s := continuous_const.update 0 continuous_id
    simpa using this.tendsto (x 0)
  have e : ρ =ᶠ[𝓝 (x 0)] fun s => 3 / (8 * π * G) * (deriv a s / a s) ^ 2 := by
    filter_upwards [up.eventually law, ha.eventually (by simp), ha.continuousAt.eventually_ne h0] with s l c n
    have := ((friedmann_iff_einstein (x := Function.update x 0 s) (by simpa using c) (by simpa using n)).mp l).1
    simp only [Function.update_self] at this
    rw [this]; field_simp
  have da := (ha.differentiableAt (by norm_num)).hasDerivAt
  have dda : DifferentiableAt ℝ (deriv a) (x 0) := by
    have := ((ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
    simpa only [fderiv_apply_one_eq_deriv] using this
  have d := ((dda.hasDerivAt.fun_div da h0).fun_pow 2).const_mul (3 / (8 * π * G))
  refine (d.congr_of_eventuallyEq e).congr_deriv ?_
  obtain ⟨f0, f1⟩ := (friedmann_iff_einstein ha h0).mp law.self_of_nhds
  have r : ρ (x 0) = 3 / (8 * π * G) * (deriv a (x 0) / a (x 0)) ^ 2 := by rw [f0]; field_simp
  have r' : ρ (x 0) + p (x 0) = (2 / (8 * π * G)) *
      ((deriv a (x 0) / a (x 0)) ^ 2 - deriv (deriv a) (x 0) / a (x 0)) := by
    rw [f0, f1]; field_simp; ring
  rw [r', show (deriv a (x 0) / a (x 0)) ^ (2 - 1) = deriv a (x 0) / a (x 0) from pow_one _]
  push_cast
  clear d e r r' f0 f1 law up
  generalize a (x 0) = A at h0 ⊢
  field_simp; ring

theorem scaled_neg {k t : ℝ} (hk : 0 < k) : k * t < 0 ↔ t < 0 := by constructor <;> intro h <;> nlinarith

/-- Expansion speeds up exactly when the pressure is negative enough: ρ + 3p < 0. -/
theorem speeds_up_iff (hG : 0 < G) (ha : ContDiffAt ℝ 2 a (x 0)) (h0 : 0 < a (x 0))
    (law : ∀ i j, einstein (expanding a) i j x = 8 * π * G * fluid a ρ p i j x) :
    0 < deriv (deriv a) (x 0) ↔ ρ (x 0) + 3 * p (x 0) < 0 := by
  have f := ((friedmann_iff_einstein ha h0.ne').mp law).2
  have k : 0 < 4 * π * G / 3 := by positivity
  rw [← div_pos_iff_of_pos_right h0, f, neg_mul, neg_pos, scaled_neg k]

/-- For a fluid with pressure wρ and some energy, expansion speeds up exactly when w < −1/3: the same limit as
    `accelerates_iff` (§17), now from Einstein's equations. -/
theorem speeds_up_w (w : ℝ) (hG : 0 < G) (ha : ContDiffAt ℝ 2 a (x 0)) (h0 : 0 < a (x 0)) (hρ : 0 < ρ (x 0))
    (hw : p (x 0) = w * ρ (x 0))
    (law : ∀ i j, einstein (expanding a) i j x = 8 * π * G * fluid a ρ p i j x) :
    0 < deriv (deriv a) (x 0) ↔ w < -1 / 3 := by
  rw [speeds_up_iff hG ha h0 law, hw, ← accelerates_iff,
    show ρ (x 0) + 3 * (w * ρ (x 0)) = 2 * ρ (x 0) * ((1 + 3 * w) / 2) by ring, scaled_neg (by positivity)]

/-- **How a fluid thins as space grows.** With pressure wρ, the product ρ·a^{3(1+w)} never changes, as §17 takes
    for granted. Matter (w = 0) thins as 1/a³ and light (w = 1/3) as 1/a⁴. -/
theorem fluid_dilutes (w : ℝ) (hG : G ≠ 0) {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I)
    (ha : ContDiffOn ℝ 2 a I) (h0 : ∀ t ∈ I, 0 < a t) (hw : ∀ t ∈ I, p t = w * ρ t)
    (law : ∀ y : Smooth, y 0 ∈ I → ∀ i j, einstein (expanding a) i j y = 8 * π * G * fluid a ρ p i j y)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : ρ s * a s ^ (3 * (1 + w)) = ρ t * a t ^ (3 * (1 + w)) := by
  have d : ∀ t ∈ I, HasDerivAt (fun t => ρ t * a t ^ (3 * (1 + w))) 0 t := fun t ht => by
    have hat := ha.contDiffAt (hI.mem_nhds ht)
    have r := fluid_thins (x := fun _ => t) hG hat (h0 t ht).ne'
      (Filter.mem_of_superset ((hI.preimage (continuous_apply 0)).mem_nhds (show (fun _ => t : Smooth) 0 ∈ I from ht))
        fun y hy => law y hy)
    have q := (hat.differentiableAt (by norm_num)).hasDerivAt.rpow_const (p := 3 * (1 + w)) (Or.inl (h0 t ht).ne')
    refine (r.fun_mul q).congr_deriv ?_
    have := (h0 t ht).ne'
    rw [hw t ht, rpow_sub_one this]; field_simp; ring
  exact hI.is_const_of_deriv_eq_zero hI' (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (d t ht).deriv) hs ht

/-- **Power-law universes.** Space growing as t^q solves Einstein's equations exactly when the density is the one in
    `friedmann_powerlaw` (§17) and the pressure is q(2 − 3q)/(8πG t²). -/
theorem powerlaw_universe (q : ℝ) (hG : 0 < G) (ht : 0 < x 0) :
    (∀ i j, einstein (expanding fun s => s ^ q) i j x = 8 * π * G * fluid (fun s => s ^ q) ρ p i j x) ↔
      ρ (x 0) = 3 * q ^ 2 / (8 * π * G * x 0 ^ 2) ∧ p (x 0) = q * (2 - 3 * q) / (8 * π * G * x 0 ^ 2) := by
  have pi0 := pi_pos
  have t0 := ht.ne'
  have pos : 0 < x 0 ^ q := rpow_pos_of_pos ht q
  have d1 : deriv (fun s : ℝ => s ^ q) (x 0) / x 0 ^ q = q / x 0 := by
    rw [(powerlaw_hubble q (x 0) ht).deriv, mul_div_assoc, div_self pos.ne', mul_one]
  have d2 : deriv (deriv fun s : ℝ => s ^ q) (x 0) / x 0 ^ q = q * (q - 1) / x 0 ^ 2 := by
    have e : deriv (fun s : ℝ => s ^ q) =ᶠ[𝓝 (x 0)] fun s => q * s ^ (q - 1) := by
      filter_upwards [lt_mem_nhds ht] with s hs; exact (hasDerivAt_rpow_const (Or.inl hs.ne')).deriv
    rw [e.deriv_eq, ((hasDerivAt_rpow_const (p := q - 1) (Or.inl t0)).const_mul q).deriv, rpow_sub_one t0,
      rpow_sub_one t0]
    field_simp
  rw [friedmann_iff_einstein (contDiffAt_rpow_const_of_ne t0) pos.ne', d1, d2, friedmann_powerlaw G q (x 0) hG ht]
  have k : 8 * π * G / 3 ≠ 0 := by positivity
  rw [mul_right_inj' k]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rw [← h1] at h2
    field_simp at h2 ⊢; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rw [h1, h2]; field_simp; ring

/-- **Matter and light set the speed of growth.** A power-law universe with pressure wρ grows as t^{2/(3(1+w))}:
    t^{2/3} for matter and t^{1/2} for light. -/
theorem growth_exponent (q w : ℝ) (hq : q ≠ 0) (hw : -1 < w) (hG : 0 < G) (ht : 0 < x 0) (hp : p (x 0) = w * ρ (x 0))
    (law : ∀ i j, einstein (expanding fun s => s ^ q) i j x = 8 * π * G * fluid (fun s => s ^ q) ρ p i j x) :
    q = 2 / (3 * (1 + w)) := by
  obtain ⟨h1, h2⟩ := (powerlaw_universe q hG ht).mp law
  have pi0 := pi_pos
  rw [hp, h1] at h2
  refine (expansion_exponent q w hw).mp ?_
  field_simp at h2; linarith

/-- **Empty space that pushes.** A universe growing as e^{Ht} has curvature −3H² times its own metric: it solves
    Einstein's equations with no matter and Λ = 3H². -/
theorem deSitter_einstein (H : ℝ) (x : Smooth) (i j : Fin 4) :
    einstein (expanding fun s => exp (H * s)) i j x = -(3 * H ^ 2) * expanding (fun s => exp (H * s)) i j x := by
  have d1 : deriv (fun s => exp (H * s)) = fun s => H * exp (H * s) := funext fun s => (deSitter H s).deriv
  have d2 : deriv (deriv fun s => exp (H * s)) (x 0) = H * (H * exp (H * x 0)) := by
    rw [d1, ((deSitter H (x 0)).const_mul H).deriv]
  rw [expanding_einstein (a := fun s => exp (H * s)) (by fun_prop) (exp_pos _).ne', d2, d1, expanding, diagonal]
  have := (exp_pos (H * x 0)).ne'
  by_cases e : i = j
  · subst e
    by_cases e' : i = 0
    · subst e'; simp only [ite_true]; field_simp
    · simp only [e', ite_true, ite_false]; ring
  · simp [e]

end cosmos

/-! ### Black holes -/

/-- A still, round spacetime: clocks at radius r run at rate √f(r), and outward struts have squared length 1/f(r). -/
noncomputable def still (f : ℝ → ℝ) : Fin 4 → Fin 4 → Smooth → ℝ :=
  spherical (fun y => f (y 1)) fun y => (f (y 1))⁻¹

theorem round_one {u : ℝ → ℝ} {x : Smooth} (hu : ContDiffAt ℝ 2 u (x 1)) : Round (fun y => u (y 1)) x := by
  have near : ∀ᶠ y : Smooth in 𝓝 x, DifferentiableAt ℝ u (y 1) :=
    (continuous_apply 1).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num))
  filter_upwards [near] with y hy
  simp [slope_one hy]

theorem still_apply (f : ℝ → ℝ) (x : Smooth) (i j : Fin 4) : still f i j x =
    ![![-f (x 1), 0, 0, 0], ![0, (f (x 1))⁻¹, 0, 0], ![0, 0, x 1 ^ 2, 0], ![0, 0, 0, x 1 ^ 2 * sin (x 2) ^ 2]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Curvature of a still, round spacetime. -/
theorem still_einstein {f : ℝ → ℝ} {x : Smooth} (hf : ContDiffAt ℝ 2 f (x 1)) (f0 : f (x 1) ≠ 0) (r0 : x 1 ≠ 0)
    (s0 : sin (x 2) ≠ 0) (i j : Fin 4) :
    einstein (still f) i j x =
      (let r := x 1; let k := r * deriv f r + f r - 1; let n := r * (r * deriv (deriv f) r + 2 * deriv f r) / 2
       ![![-f r * k / r ^ 2, 0, 0, 0], ![0, k / (r ^ 2 * f r), 0, 0], ![0, 0, n, 0], ![0, 0, 0, sin (x 2) ^ 2 * n]] i j) := by
  have hi : ContDiffAt ℝ 2 (fun r => (f r)⁻¹) (x 1) := hf.inv f0
  have df := hf.differentiableAt (by norm_num)
  have di := hi.differentiableAt (by norm_num)
  rw [still, spherical_einstein (contDiff_one hf) (contDiff_one (u := fun r => (f r)⁻¹) hi) (round_one hf)
    (round_one (u := fun r => (f r)⁻¹) hi) f0 (inv_ne_zero f0) r0 s0]
  have e : deriv (fun r => (f r)⁻¹) (x 1) = -deriv f (x 1) / f (x 1) ^ 2 := (df.hasDerivAt.fun_inv f0).deriv
  simp only [slope_one df, slope_one (u := fun r => (f r)⁻¹) di, d2_one hf, d2_one (u := fun r => (f r)⁻¹) hi, e]
  generalize deriv f (x 1) = f1, deriv (deriv f) (x 1) = f2
  generalize f (x 1) = f at *
  generalize x 1 = r at *
  fin_cases i <;> fin_cases j <;> simp <;> (try left) <;> field_simp <;> ring

/-- Clock rate squared around a mass m (in lengths, m = GM/c²), with a cosmological constant Λ. -/
noncomputable def holeRate (m Λ r : ℝ) : ℝ := 1 - 2 * m / r - Λ * r ^ 2 / 3

theorem holeRate_deriv (m Λ : ℝ) {r : ℝ} (r0 : r ≠ 0) :
    HasDerivAt (holeRate m Λ) (2 * m / r ^ 2 - 2 * Λ * r / 3) r := by
  have := (((hasDerivAt_inv r0).const_mul (2 * m)).const_sub 1).fun_sub
    ((((hasDerivAt_id' r).fun_pow 2).const_mul Λ).div_const 3)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · field_simp; ring
  · simp only [holeRate, div_eq_mul_inv]

theorem holeRate_deriv2 (m Λ : ℝ) {r : ℝ} (r0 : r ≠ 0) :
    deriv (deriv (holeRate m Λ)) r = -(4 * m / r ^ 3) - 2 * Λ / 3 := by
  have e : deriv (holeRate m Λ) =ᶠ[𝓝 r] fun s => 2 * m * (s ^ 2)⁻¹ - 2 * Λ / 3 * s := by
    filter_upwards [eventually_ne_nhds r0] with s hs
    rw [(holeRate_deriv m Λ hs).deriv]; field_simp
  have := ((((hasDerivAt_id' r).fun_pow 2).fun_inv (pow_ne_zero 2 r0)).const_mul (2 * m)).fun_sub
    ((hasDerivAt_id' r).const_mul (2 * Λ / 3))
  rw [e.deriv_eq, this.deriv]; field_simp; ring

theorem holeRate_smooth (m Λ : ℝ) {r : ℝ} (r0 : r ≠ 0) : ContDiffAt ℝ 2 (holeRate m Λ) r := by
  unfold holeRate; fun_prop (disch := assumption)

/-- **A black hole solves Einstein's equations.** Schwarzschild's spacetime has no Einstein curvature anywhere outside or
    inside the horizon (away from the poles of the angles): gravity with no matter. With Λ, the curvature is −Λ times the metric. -/
theorem black_hole (m Λ : ℝ) {x : Smooth} (f0 : holeRate m Λ (x 1) ≠ 0) (r0 : x 1 ≠ 0) (s0 : sin (x 2) ≠ 0)
    (i j : Fin 4) : einstein (still (holeRate m Λ)) i j x = -Λ * still (holeRate m Λ) i j x := by
  rw [still_einstein (holeRate_smooth m Λ r0) f0 r0 s0]
  dsimp only
  rw [(holeRate_deriv m Λ r0).deriv, holeRate_deriv2 m Λ r0]
  have u : x 1 * (2 * m / x 1 ^ 2 - 2 * Λ * x 1 / 3) + holeRate m Λ (x 1) - 1 = -Λ * x 1 ^ 2 := by
    unfold holeRate; field_simp; ring
  simp only [u, still_apply]
  generalize holeRate m Λ (x 1) = f at *
  generalize x 1 = r at *
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- Schwarzschild's black hole, with no Λ: no curvature of Einstein's kind at all. -/
theorem schwarzschild_vacuum (m : ℝ) {x : Smooth} (h : x 1 ≠ 2 * m) (r0 : x 1 ≠ 0) (s0 : sin (x 2) ≠ 0) (i j : Fin 4) :
    einstein (still (holeRate m 0)) i j x = 0 := by
  rw [black_hole m 0 _ r0 s0, neg_zero, zero_mul]
  have : holeRate m 0 (x 1) = (x 1 - 2 * m) / x 1 := by unfold holeRate; field_simp; ring
  rw [this]; exact div_ne_zero (sub_ne_zero.mpr h) r0

/-! ### Across the horizon -/

/-- The same round spacetime in the coordinates of light falling in. Time is measured by infalling light, so nothing
    is divided by f and the horizon f = 0 is an ordinary place. -/
noncomputable def falling (f : ℝ → ℝ) (i j : Fin 4) (y : Smooth) : ℝ :=
  ![![-f (y 1), 1, 0, 0], ![1, 0, 0, 0], ![0, 0, y 1 ^ 2, 0], ![0, 0, 0, y 1 ^ 2 * sin (y 2) ^ 2]] i j

/-- The inverse of that metric; it needs r ≠ 0 but not f ≠ 0. -/
noncomputable def fallingInv (f r s : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 0, 0], ![1, f, 0, 0], ![0, 0, 1 / r ^ 2, 0], ![0, 0, 0, 1 / (r ^ 2 * s ^ 2)]]

section arith
variable {f f1 f2 r s c : ℝ}

theorem falling_bend (r0 : r ≠ 0) (s0 : s ≠ 0) (k i j : Fin 4) {Q : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hQ : Q = ![![![0, -f1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 2 * r, 0, 0], ![0, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 2 * r * s ^ 2, 2 * r ^ 2 * s * c, 0]]]) :
    bendAt (fallingInv f r s) Q k i j =
    ![![![f1 / 2, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -r, 0], ![0, 0, 0, -r * s ^ 2]],
      ![![f * f1 / 2, -f1 / 2, 0, 0], ![-f1 / 2, 0, 0, 0], ![0, 0, -r * f, 0], ![0, 0, 0, -r * f * s ^ 2]],
      ![![0, 0, 0, 0], ![0, 0, 1 / r, 0], ![0, 1 / r, 0, 0], ![0, 0, 0, -s * c]],
      ![![0, 0, 0, 0], ![0, 0, 0, 1 / r], ![0, 0, 0, c / s], ![0, 1 / r, c / s, 0]]] k i j := by
  subst hQ
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [bendAt, fallingInv, Fin.sum_univ_four] <;> field_simp

theorem falling_arith (r0 : r ≠ 0) (s0 : s ≠ 0) (sc : c ^ 2 = 1 - s ^ 2) (i j : Fin 4) {Q : Fin 4 → Fin 4 → Fin 4 → ℝ}
    {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hQ : Q = ![![![0, -f1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 2 * r, 0, 0], ![0, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 2 * r * s ^ 2, 2 * r ^ 2 * s * c, 0]]])
    (hR : R = fun i j k l => if i = j then
      ![![![0, 0, 0, 0], ![0, -f2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
        ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
        ![![0, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
        ![![0, 0, 0, 0], ![0, 2 * s ^ 2, 4 * r * s * c, 0], ![0, 4 * r * s * c, 2 * r ^ 2 * (c ^ 2 - s ^ 2), 0],
          ![0, 0, 0, 0]]] i k l else 0) :
    ricciAt (fallingInv f r s) Q R i j = (let w := f2 / 2 + f1 / r; let n := 1 - f - r * f1
      ![![f * w, -w, 0, 0], ![-w, 0, 0, 0], ![0, 0, n, 0], ![0, 0, 0, s ^ 2 * n]] i j) := by
  have B := fun k i j => falling_bend (f := f) r0 s0 k i j hQ
  simp only [ricciAt, bendSlope, B]
  subst hQ hR
  clear B
  fin_cases i <;> fin_cases j <;> simp [fallingInv, Fin.sum_univ_four] <;> field_simp <;> (try simp only [sc]) <;>
    first | ring1 | (right; ring1)
end arith

section falling
variable {f : ℝ → ℝ} {x : Smooth}

theorem falling_inverse (r0 : x 1 ≠ 0) (s0 : sin (x 2) ≠ 0) :
    Matrix.of (fallingInv (f (x 1)) (x 1) (sin (x 2))) * (Matrix.of fun i j => falling f i j x) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, fallingInv, falling, Fin.sum_univ_four, r0]
  field_simp

theorem falling_smooth (hf : ContDiffAt ℝ 2 f (x 1)) (i j : Fin 4) : ContDiffAt ℝ 2 (falling f i j) x := by
  have a := (contDiff_one (c := 1) hf).neg
  have b := (sq_smooth x).mul (sin_smooth x)
  fin_cases i <;> fin_cases j <;> first | exact contDiffAt_const | exact a | exact sq_smooth x | exact b

theorem falling_slope (hf : ContDiffAt ℝ 2 f (x 1)) (i j k : Fin 4) : slope k (falling f i j) x =
    ![![![0, -deriv f (x 1), 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 2 * x 1, 0, 0], ![0, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
        ![0, 2 * x 1 * sin (x 2) ^ 2, 2 * x 1 ^ 2 * sin (x 2) * cos (x 2), 0]]] i j k := by
  have a : slope k (falling f 0 0) x = ![0, -deriv f (x 1), 0, 0] k := by
    change slope k (fun y => -f (y 1)) x = _
    rw [slope_neg, slope_one (hf.differentiableAt (by norm_num))]; fin_cases k <;> simp
  have b : slope k (falling f 2 2) x = ![0, 2 * x 1, 0, 0] k := (sq_slope x k).trans (by fin_cases k <;> simp)
  have z : ∀ i j : Fin 4, falling f i j = (fun _ => 0) ∨ falling f i j = (fun _ => 1) → slope k (falling f i j) x = 0 := by
    rintro i j (e | e) <;> rw [e, slope_const]
  have z' : (0 : ℝ) = ![0, 0, 0, 0] k := by fin_cases k <;> rfl
  fin_cases i <;> fin_cases j <;> first
    | exact a | exact b | exact cap_slope x k | exact (z _ _ (.inl rfl)).trans z' | exact (z _ _ (.inr rfl)).trans z'

theorem falling_d2 (hf : ContDiffAt ℝ 2 f (x 1)) (i j k l : Fin 4) : d2 k l (falling f i j) x =
    if i = j then
      ![![![0, 0, 0, 0], ![0, -deriv (deriv f) (x 1), 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
        ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
        ![![0, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
        ![![0, 0, 0, 0], ![0, 2 * sin (x 2) ^ 2, 4 * x 1 * sin (x 2) * cos (x 2), 0],
          ![0, 4 * x 1 * sin (x 2) * cos (x 2), 2 * x 1 ^ 2 * (cos (x 2) ^ 2 - sin (x 2) ^ 2), 0],
          ![0, 0, 0, 0]]] i k l else 0 := by
  have a : d2 k l (falling f 0 0) x =
      ![![0, 0, 0, 0], ![0, -deriv (deriv f) (x 1), 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] k l := by
    change d2 k l (fun y => -f (y 1)) x = _
    rw [d2_neg, d2_one hf]; fin_cases k <;> fin_cases l <;> simp
  have b : d2 k l (falling f 2 2) x = ![![0, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] k l :=
    (sq_d2 x k l).trans (by fin_cases k <;> fin_cases l <;> simp)
  have z : ∀ i j : Fin 4, falling f i j = (fun _ => 0) ∨ falling f i j = (fun _ => 1) → d2 k l (falling f i j) x = 0 := by
    rintro i j (e | e) <;> rw [e, d2_const]
  have z' : (0 : ℝ) = ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] k l := by
    fin_cases k <;> fin_cases l <;> rfl
  fin_cases i <;> fin_cases j <;> first
    | exact a | exact b | exact cap_d2 x k l | exact (z _ _ (.inl rfl)).trans z' | exact z _ _ (.inl rfl)
    | exact z _ _ (.inr rfl)

/-- Curvature in the coordinates of infalling light. Nothing here needs f ≠ 0. -/
theorem falling_einstein (hf : ContDiffAt ℝ 2 f (x 1)) (r0 : x 1 ≠ 0) (s0 : sin (x 2) ≠ 0) (i j : Fin 4) :
    einstein (falling f) i j x =
      (let r := x 1; let k := (r * deriv f r + f r - 1) / r ^ 2; let n := r * (r * deriv (deriv f) r + 2 * deriv f r) / 2
       ![![-f r * k, k, 0, 0], ![k, 0, 0, 0], ![0, 0, n, 0], ![0, 0, 0, sin (x 2) ^ 2 * n]] i j) := by
  have R : ∀ i j, ricci (falling f) i j x = _ := fun i j =>
    (ricci_at (falling_smooth hf) (falling_inverse r0 s0) i j).trans
      (falling_arith r0 s0 (by rw [← sin_sq_add_cos_sq (x 2)]; ring) i j
        (funext fun i => funext fun j => funext fun k => falling_slope hf i j k)
        (funext fun i => funext fun j => funext fun k => funext fun l => falling_d2 hf i j k l))
  rw [einstein_at (falling_inverse r0 s0)]
  simp only [R, Fin.sum_univ_four, falling, fallingInv]
  clear R
  generalize deriv f (x 1) = f1, deriv (deriv f) (x 1) = f2
  generalize f (x 1) = f0
  generalize x 1 = r at *
  generalize sin (x 2) = s at *
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- **Nothing special happens at the horizon.** In these coordinates the black hole solves Einstein's equations at every
    radius except the centre, and the horizon is included. -/
theorem black_hole_falling (m Λ : ℝ) {x : Smooth} (r0 : x 1 ≠ 0) (s0 : sin (x 2) ≠ 0) (i j : Fin 4) :
    einstein (falling (holeRate m Λ)) i j x = -Λ * falling (holeRate m Λ) i j x := by
  rw [falling_einstein (holeRate_smooth m Λ r0) r0 s0]
  dsimp only
  rw [(holeRate_deriv m Λ r0).deriv, holeRate_deriv2 m Λ r0]
  have u : x 1 * (2 * m / x 1 ^ 2 - 2 * Λ * x 1 / 3) + holeRate m Λ (x 1) - 1 = -Λ * x 1 ^ 2 := by
    unfold holeRate; field_simp; ring
  simp only [u, falling]
  generalize holeRate m Λ (x 1) = f at *
  generalize x 1 = r at *
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- At the horizon r = 2m a resting clock would stop (the time part of the metric is 0), yet the metric is invertible and
    Einstein's curvature is zero. -/
theorem horizon_is_ordinary {m : ℝ} (hm : m ≠ 0) {x : Smooth} (h : x 1 = 2 * m) (s0 : sin (x 2) ≠ 0) :
    falling (holeRate m 0) 0 0 x = 0 ∧ (Matrix.of fun i j => falling (holeRate m 0) i j x).det ≠ 0 ∧
      ∀ i j, einstein (falling (holeRate m 0)) i j x = 0 := by
  have r0 : x 1 ≠ 0 := by rw [h]; exact mul_ne_zero two_ne_zero hm
  refine ⟨?_, det_ne (falling_inverse r0 s0), fun i j => by rw [black_hole_falling m 0 r0 s0, neg_zero, zero_mul]⟩
  simp [falling, holeRate, h, hm]

/-- **The horizon radius.** With m = GM/c², resting clocks stop exactly where r = 2GM/c², the radius `horizon_radius` (§12)
    finds from Newton's escape speed. Here it comes from a solution of Einstein's equations. -/
theorem hole_horizon (G M c r : ℝ) (hr : 0 < r) (hc : 0 < c) :
    holeRate (G * M / c ^ 2) 0 r = 0 ↔ r = 2 * G * M / c ^ 2 := by
  rw [← horizon_radius G M c r hr hc, holeRate]
  have := hc.ne'
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · field_simp at h ⊢; linarith
end falling

/-! ### Why every round hole looks the same -/

/-- **Only one kind of hole.** A still, round spacetime −f dt² + dr²/f + r² dΩ² with no matter must have
    f = 1 − 2m/r − Λr²/3 for some number m. So Einstein's equations force the horizon; no other shape is allowed. -/
theorem still_forced {f : ℝ → ℝ} {Λ : ℝ} {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) (pos : ∀ r ∈ I, 0 < r)
    (hf : ContDiffOn ℝ 2 f I) (f0 : ∀ r ∈ I, f r ≠ 0) :
    (∀ y : Smooth, y 1 ∈ I → sin (y 2) ≠ 0 → ∀ i j, einstein (still f) i j y = -Λ * still f i j y) ↔
      ∃ m, ∀ r ∈ I, f r = holeRate m Λ r := by
  constructor
  · intro vac
    have d : ∀ r ∈ I, HasDerivAt (fun r => r * (1 - f r) - Λ * r ^ 3 / 3) 0 r := fun r hr => by
      have hc := hf.contDiffAt (hI.mem_nhds hr)
      have df := (hc.differentiableAt (by norm_num)).hasDerivAt
      have p := (pos r hr).ne'
      have g := ((hasDerivAt_id' r).fun_mul (df.const_sub 1)).fun_sub
        ((((hasDerivAt_id' r).fun_pow 3).const_mul Λ).div_const 3)
      refine g.congr_deriv ?_
      have e := vac ![0, r, π / 2, 0] hr (by simp) 0 0
      rw [still_einstein hc (f0 r hr) p (by simp), still_apply] at e
      have n := f0 r hr
      simp at e
      field_simp at e
      push_cast; linarith
    rcases I.eq_empty_or_nonempty with rfl | ⟨r₁, h₁⟩
    · exact ⟨0, fun r hr => absurd hr (Set.notMem_empty r)⟩
    · refine ⟨(r₁ * (1 - f r₁) - Λ * r₁ ^ 3 / 3) / 2, fun r hr => ?_⟩
      have c := hI.is_const_of_deriv_eq_zero hI' (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (d t ht).deriv) h₁ hr
      have p := (pos r hr).ne'
      rw [c, holeRate]; field_simp; ring
  · rintro ⟨m, hm⟩ y hy s0 i j
    have near : ∀ᶠ r in 𝓝 (y 1), f r = holeRate m Λ r := (hI.eventually_mem hy).mono hm
    have p := (pos _ hy).ne'
    have n := f0 _ hy
    have e1 : deriv f =ᶠ[𝓝 (y 1)] deriv (holeRate m Λ) := Filter.EventuallyEq.deriv near
    have same : einstein (still f) i j y = einstein (still (holeRate m Λ)) i j y := by
      rw [still_einstein (hf.contDiffAt (hI.mem_nhds hy)) n p s0,
        still_einstein (holeRate_smooth m Λ p) (hm _ hy ▸ n) p s0]
      dsimp only
      rw [e1.deriv_eq, e1.eq_of_nhds, hm _ hy]
    rw [same, black_hole m Λ (hm _ hy ▸ n) p s0, still_apply, still_apply, hm _ hy]

/-- A quantity that depends only on time and radius. -/
def lift (A : ℝ → ℝ → ℝ) (y : Smooth) : ℝ := A (y 0) (y 1)

section lift
variable {A : ℝ → ℝ → ℝ} {x : Smooth}

theorem lift_smooth (hA : ContDiffAt ℝ 2 (Function.uncurry A) (x 0, x 1)) : ContDiffAt ℝ 2 (lift A) x := by
  have h := ContDiffAt.comp x hA (show ContDiffAt ℝ 2 (fun y : Smooth => (y 0, y 1)) x by fun_prop)
  exact h

theorem lift_slope (hA : DifferentiableAt ℝ (Function.uncurry A) (x 0, x 1)) (k : Fin 4) : slope k (lift A) x =
    ![deriv (fun t => A t (x 1)) (x 0), deriv (A (x 0)) (x 1), 0, 0] k := by
  have p := fun c => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).hasFDerivAt (x := x)
  have h := HasFDerivAt.comp x hA.hasFDerivAt ((p 0).prodMk (p 1))
  have a := HasFDerivAt.comp_hasDerivAt (x 0) hA.hasFDerivAt
    ((hasDerivAt_id' (x 0)).prodMk (hasDerivAt_const (x 0) (x 1)))
  have b := HasFDerivAt.comp_hasDerivAt (x 1) hA.hasFDerivAt
    ((hasDerivAt_const (x 1) (x 0)).prodMk (hasDerivAt_id' (x 1)))
  have h' : fderiv ℝ (lift A) x = _ := h.fderiv
  have a' : deriv (fun t => A t (x 1)) (x 0) = _ := a.deriv
  have b' : deriv (A (x 0)) (x 1) = _ := b.deriv
  rw [slope, h', a', b']
  fin_cases k <;> simp [← Prod.zero_eq_mk]

theorem lift_round (hA : ContDiffAt ℝ 2 (Function.uncurry A) (x 0, x 1)) : Round (lift A) x := by
  have c : Tendsto (fun y : Smooth => (y 0, y 1)) (𝓝 x) (𝓝 (x 0, x 1)) :=
    (show Continuous fun y : Smooth => (y 0, y 1) by fun_prop).tendsto x
  filter_upwards [c.eventually (hA.eventually (by simp))] with y hy
  have d := hy.differentiableAt (by norm_num)
  exact ⟨lift_slope d 2, lift_slope d 3⟩
end lift

/-- **Birkhoff's theorem.** Take any round spacetime −A dt² + B dr² + r² dΩ² with no matter, and let A and B change with
    time as they like. Einstein's equations then force B = 1/(1 − 2m/r − Λr²/3) with one fixed number m, and
    A = c(t)(1 − 2m/r − Λr²/3), where c(t) only says how time is labelled. So a star that pulses or collapses, and
    stays round, leaves the empty space around it unchanged. The region may lie outside the horizon (A, B > 0) or
    inside it (A, B < 0). -/
theorem birkhoff {A B : ℝ → ℝ → ℝ} {Λ : ℝ} {T I : Set ℝ} (hT : IsOpen T) (hT' : IsPreconnected T) (hI : IsOpen I)
    (hI' : IsPreconnected I) (pos : ∀ r ∈ I, 0 < r) (hA : ContDiffOn ℝ 2 (Function.uncurry A) (T ×ˢ I))
    (hB : ContDiffOn ℝ 2 (Function.uncurry B) (T ×ˢ I)) (sig : ∀ t ∈ T, ∀ r ∈ I, 0 < A t r * B t r)
    (vac : ∀ y : Smooth, y 0 ∈ T → y 1 ∈ I → sin (y 2) ≠ 0 → ∀ i j,
      einstein (spherical (lift A) (lift B)) i j y = -Λ * spherical (lift A) (lift B) i j y) :
    ∃ (m : ℝ) (c : ℝ → ℝ), ∀ t ∈ T, 0 < c t ∧ ∀ r ∈ I, B t r * holeRate m Λ r = 1 ∧ A t r = c t * holeRate m Λ r := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₁, ht₁⟩
  · exact ⟨0, 0, fun t ht => absurd ht (Set.notMem_empty t)⟩
  rcases I.eq_empty_or_nonempty with rfl | ⟨r₁, hr₁⟩
  · exact ⟨0, 1, fun t ht => ⟨one_pos, fun r hr => absurd hr (Set.notMem_empty r)⟩⟩
  have cA : ∀ t ∈ T, ∀ r ∈ I, ContDiffAt ℝ 2 (Function.uncurry A) (t, r) := fun t ht r hr =>
    hA.contDiffAt ((hT.prod hI).mem_nhds ⟨ht, hr⟩)
  have cB : ∀ t ∈ T, ∀ r ∈ I, ContDiffAt ℝ 2 (Function.uncurry B) (t, r) := fun t ht r hr =>
    hB.contDiffAt ((hT.prod hI).mem_nhds ⟨ht, hr⟩)
  have a0 : ∀ t ∈ T, ∀ r ∈ I, A t r ≠ 0 := fun t ht r hr => left_ne_zero_of_mul (sig t ht r hr).ne'
  have b0 : ∀ t ∈ T, ∀ r ∈ I, B t r ≠ 0 := fun t ht r hr => right_ne_zero_of_mul (sig t ht r hr).ne'
  -- slopes exist
  have dAr : ∀ t ∈ T, ∀ r ∈ I, HasDerivAt (A t) (deriv (A t) r) r := fun t ht r hr => by
    have h : DifferentiableAt ℝ (A t) r := by
      have h := DifferentiableAt.comp r ((cA t ht r hr).differentiableAt (by norm_num))
        (show DifferentiableAt ℝ (fun r => (t, r)) r by fun_prop)
      exact h
    exact h.hasDerivAt
  have dBr : ∀ t ∈ T, ∀ r ∈ I, HasDerivAt (B t) (deriv (B t) r) r := fun t ht r hr => by
    have h : DifferentiableAt ℝ (B t) r := by
      have h := DifferentiableAt.comp r ((cB t ht r hr).differentiableAt (by norm_num))
        (show DifferentiableAt ℝ (fun r => (t, r)) r by fun_prop)
      exact h
    exact h.hasDerivAt
  have dBt : ∀ t ∈ T, ∀ r ∈ I, HasDerivAt (fun t => B t r) (deriv (fun t => B t r) t) t := fun t ht r hr => by
    have h : DifferentiableAt ℝ (fun t => B t r) t := by
      have h := DifferentiableAt.comp t ((cB t ht r hr).differentiableAt (by norm_num))
        (show DifferentiableAt ℝ (fun t => (t, r)) t by fun_prop)
      exact h
    exact h.hasDerivAt
  -- what the equations say, in A and B
  have eqs : ∀ t ∈ T, ∀ r ∈ I, deriv (fun t => B t r) t = 0 ∧
      r * deriv (B t) r + B t r ^ 2 - B t r = Λ * r ^ 2 * B t r ^ 2 ∧
      r * deriv (A t) r - A t r * B t r + A t r = -Λ * r ^ 2 * A t r * B t r := fun t ht r hr => by
    have E := fun i j => vac ![t, r, π / 2, 0] ht hr (by simp) i j
    have a := a0 t ht r hr
    have b := b0 t ht r hr
    have p := (pos r hr).ne'
    have F := fun i j => spherical_einstein (x := ![t, r, π / 2, 0]) (lift_smooth (A := A) (cA t ht r hr))
      (lift_smooth (A := B) (cB t ht r hr)) (lift_round (A := A) (cA t ht r hr)) (lift_round (A := B) (cB t ht r hr))
      a b p (by simp) i j
    have sA := fun k => lift_slope (x := ![t, r, π / 2, 0]) ((cA t ht r hr).differentiableAt (by norm_num)) k
    have sB := fun k => lift_slope (x := ![t, r, π / 2, 0]) ((cB t ht r hr).differentiableAt (by norm_num)) k
    simp only [F, sA, sB] at E
    have e00 := E 0 0
    have e01 := E 0 1
    have e11 := E 1 1
    simp [spherical, diagonal, lift] at e00 e01 e11
    refine ⟨?_, ?_, ?_⟩
    · tauto
    · field_simp at e00; linarith
    · field_simp at e11; linarith
  -- B does not change with time
  have still : ∀ t ∈ T, ∀ r ∈ I, B t r = B t₁ r := fun t ht r hr =>
    hT.is_const_of_deriv_eq_zero (f := fun t => B t r) hT'
      (fun t ht => (dBt t ht r hr).differentiableAt.differentiableWithinAt) (fun t ht => (eqs t ht r hr).1) ht ht₁
  -- the mass inside r is the same for every r
  have mass : ∀ r ∈ I, HasDerivAt (fun r => r * (1 - (B t₁ r)⁻¹) - Λ * r ^ 3 / 3) 0 r := fun r hr => by
    have b := b0 t₁ ht₁ r hr
    have g := ((hasDerivAt_id' r).fun_mul (((dBr t₁ ht₁ r hr).fun_inv b).const_sub 1)).fun_sub
      ((((hasDerivAt_id' r).fun_pow 3).const_mul Λ).div_const 3)
    refine g.congr_deriv ?_
    have e := (eqs t₁ ht₁ r hr).2.1
    push_cast; field_simp; linarith
  -- A·B is the same for every r
  have rate : ∀ t ∈ T, ∀ r ∈ I, HasDerivAt (fun r => A t r * B t r) 0 r := fun t ht r hr => by
    refine ((dAr t ht r hr).fun_mul (dBr t ht r hr)).congr_deriv ?_
    obtain ⟨-, e, e'⟩ := eqs t ht r hr
    refine mul_left_cancel₀ (pos r hr).ne' ?_
    linear_combination B t r * e' + A t r * e
  refine ⟨(r₁ * (1 - (B t₁ r₁)⁻¹) - Λ * r₁ ^ 3 / 3) / 2, fun t => A t r₁ * B t r₁, fun t ht =>
    ⟨sig t ht r₁ hr₁, fun r hr => ?_⟩⟩
  have c1 := hI.is_const_of_deriv_eq_zero hI' (fun s hs => (mass s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (mass s hs).deriv) hr₁ hr
  have c2 := hI.is_const_of_deriv_eq_zero hI' (fun s hs => (rate t ht s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (rate t ht s hs).deriv) hr₁ hr
  have p := (pos r hr).ne'
  have b := b0 t ht r hr
  have k : holeRate ((r₁ * (1 - (B t₁ r₁)⁻¹) - Λ * r₁ ^ 3 / 3) / 2) Λ r = (B t r)⁻¹ := by
    rw [c1, still t ht r hr, holeRate]; field_simp; ring
  rw [k]
  dsimp only
  rw [c2]
  exact ⟨mul_inv_cancel₀ b, by field_simp⟩

/-! ### Orbits -/

/-- A path that falls freely: it goes as straight as the geometry allows (the geodesic equation). -/
def Falls (g : Fin 4 → Fin 4 → Smooth → ℝ) (γ : ℝ → Smooth) : Prop := ∀ s k,
  deriv (deriv fun u => γ u k) s
    = -∑ i, ∑ j, christoffel g k i j (γ s) * deriv (fun u => γ u i) s * deriv (fun u => γ u j) s

/-- Squared length per unit step along a path: 0 for light, −1 for matter that carries its own clock. -/
noncomputable def pace (g : Fin 4 → Fin 4 → Smooth → ℝ) (γ : ℝ → Smooth) (s : ℝ) : ℝ :=
  ∑ i, ∑ j, g i j (γ s) * deriv (fun u => γ u i) s * deriv (fun u => γ u j) s

/-- How straight lines bend in a still, round spacetime, listed out. -/
theorem still_christoffel {f : ℝ → ℝ} {x : Smooth} (df : DifferentiableAt ℝ f (x 1)) (f0 : f (x 1) ≠ 0) (r0 : x 1 ≠ 0)
    (s0 : sin (x 2) ≠ 0) (k i j : Fin 4) : christoffel (still f) k i j x =
      (let r := x 1; let h := deriv f r / (2 * f r)
       ![![![0, h, 0, 0], ![h, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
        ![![f r * deriv f r / 2, 0, 0, 0], ![0, -h, 0, 0], ![0, 0, -r * f r, 0], ![0, 0, 0, -r * f r * sin (x 2) ^ 2]],
        ![![0, 0, 0, 0], ![0, 0, 1 / r, 0], ![0, 1 / r, 0, 0], ![0, 0, 0, -sin (x 2) * cos (x 2)]],
        ![![0, 0, 0, 0], ![0, 0, 0, 1 / r], ![0, 0, 0, cos (x 2) / sin (x 2)], ![0, 1 / r, cos (x 2) / sin (x 2), 0]]]
        k i j) := by
  have n := spherical_ne (α := fun y => f (y 1)) (β := fun y => (f (y 1))⁻¹) f0 (inv_ne_zero f0) r0 s0
  have e : deriv (fun r => (f r)⁻¹) (x 1) = -deriv f (x 1) / f (x 1) ^ 2 := (df.hasDerivAt.fun_inv f0).deriv
  have Q : ∀ i k, slope k ((![fun y => -f (y 1), fun y => (f (y 1))⁻¹, fun y => y 1 ^ 2,
      fun y => y 1 ^ 2 * sin (y 2) ^ 2] : Fin 4 → Smooth → ℝ) i) x = ![![-0, -deriv f (x 1), 0, 0],
      ![0, -deriv f (x 1) / f (x 1) ^ 2, 0, 0], ![0, 2 * x 1, 0, 0],
      ![0, 2 * x 1 * sin (x 2) ^ 2, 2 * x 1 ^ 2 * sin (x 2) * cos (x 2), 0]] i k := by
    intro i k; fin_cases i
    · change slope k (fun y => -f (y 1)) x = _
      rw [slope_neg, slope_one df]; fin_cases k <;> simp
    · change slope k (fun y => (f (y 1))⁻¹) x = _
      rw [slope_one (u := fun r => (f r)⁻¹) (df.fun_inv f0), e]; fin_cases k <;> simp
    · exact (sq_slope x k).trans (by fin_cases k <;> simp)
    · exact cap_slope x k
  have V : ∀ i, (![fun y => -f (y 1), fun y => (f (y 1))⁻¹, fun y => y 1 ^ 2,
      fun y => y 1 ^ 2 * sin (y 2) ^ 2] : Fin 4 → Smooth → ℝ) i x
      = ![-f (x 1), (f (x 1))⁻¹, x 1 ^ 2, x 1 ^ 2 * sin (x 2) ^ 2] i := fun i => by fin_cases i <;> rfl
  have b : christoffel (still f) k i j x = diagBend ![-f (x 1), (f (x 1))⁻¹, x 1 ^ 2, x 1 ^ 2 * sin (x 2) ^ 2]
      ![![-0, -deriv f (x 1), 0, 0], ![0, -deriv f (x 1) / f (x 1) ^ 2, 0, 0], ![0, 2 * x 1, 0, 0],
      ![0, 2 * x 1 * sin (x 2) ^ 2, 2 * x 1 ^ 2 * sin (x 2) * cos (x 2), 0]] k i j := by
    simp only [christoffel, still, spherical, inverse_at (diagonal_inverse n), diagonal_slope, Q, V, diagBend, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [b, round_bend (cos (x 2)) 0 (deriv f (x 1)) 0 _ f0 (inv_ne_zero f0) r0 s0]
  clear b V Q e n df
  dsimp only
  generalize deriv f (x 1) = f1
  generalize f (x 1) = f at *
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- A path in the plane through the middle of the hole: its time, radius and angle at each step. -/
noncomputable def planar (t r φ : ℝ → ℝ) (s : ℝ) : Smooth := ![t s, r s, π / 2, φ s]

section orbit
variable {m : ℝ} {t r φ : ℝ → ℝ}

theorem hole_mul {m r : ℝ} (r0 : r ≠ 0) : r * holeRate m 0 r = r - 2 * m := by unfold holeRate; field_simp; ring

theorem hole_ne {m r : ℝ} (r0 : r ≠ 0) (h : r ≠ 2 * m) : holeRate m 0 r ≠ 0 := by
  have : holeRate m 0 r = (r - 2 * m) / r := by unfold holeRate; field_simp; ring
  rw [this]; exact div_ne_zero (sub_ne_zero.mpr h) r0

/-- Free fall around a hole, written out for time, radius and angle. -/
theorem planar_falls (r0 : ∀ s, r s ≠ 0) (h : ∀ s, r s ≠ 2 * m) :
    Falls (still (holeRate m 0)) (planar t r φ) ↔ ∀ s,
      deriv (deriv t) s = -(2 * m / r s ^ 2 / holeRate m 0 (r s)) * deriv t s * deriv r s ∧
      deriv (deriv r) s = -(holeRate m 0 (r s) * (m / r s ^ 2)) * deriv t s ^ 2
        + m / r s ^ 2 / holeRate m 0 (r s) * deriv r s ^ 2 + r s * holeRate m 0 (r s) * deriv φ s ^ 2 ∧
      deriv (deriv φ) s = -(2 / r s) * deriv r s * deriv φ s := by
  have c := fun s => still_christoffel (x := planar t r φ s) (holeRate_deriv m 0 (r0 s)).differentiableAt
    (hole_ne (r0 s) (h s)) (r0 s) (show sin (π / 2) ≠ 0 by simp)
  have d := fun s => (holeRate_deriv m 0 (r0 s)).deriv
  have k0 : (fun u => planar t r φ u 0) = t := rfl
  have k1 : (fun u => planar t r φ u 1) = r := rfl
  have k2 : (fun u => planar t r φ u 2) = fun _ => π / 2 := rfl
  have k3 : (fun u => planar t r φ u 3) = φ := rfl
  have p1 : ∀ s, planar t r φ s 1 = r s := fun _ => rfl
  have p2 : ∀ s, planar t r φ s 2 = π / 2 := fun _ => rfl
  refine forall_congr' fun s => ?_
  have n := hole_ne (r0 s) (h s)
  have q := r0 s
  simp only [Fin.forall_fin_succ, Fin.sum_univ_four, c, p1, p2, d, k0, k3, deriv_const']
  have z : deriv (deriv fun u => planar t r φ u 2) s = 0 := by rw [k2]; simp
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at *
  simp
  constructor
  · rintro ⟨h0, h1, -, h3⟩
    exact ⟨h0.trans (by field_simp; ring), h1.trans (by field_simp; ring), h3.trans (by field_simp; ring)⟩
  · rintro ⟨h0, h1, h3⟩
    exact ⟨h0.trans (by field_simp; ring), h1.trans (by field_simp; ring), z, h3.trans (by field_simp; ring)⟩

/-- Squared length per step for such a path. -/
theorem planar_pace (s : ℝ) : pace (still (holeRate m 0)) (planar t r φ) s
    = -holeRate m 0 (r s) * deriv t s ^ 2 + deriv r s ^ 2 / holeRate m 0 (r s) + r s ^ 2 * deriv φ s ^ 2 := by
  have k0 : (fun u => planar t r φ u 0) = t := rfl
  have k1 : (fun u => planar t r φ u 1) = r := rfl
  have k2 : (fun u => planar t r φ u 2) = fun _ => π / 2 := rfl
  have k3 : (fun u => planar t r φ u 3) = φ := rfl
  simp only [pace, Fin.sum_univ_four, still_apply, k0, k1, k2, k3, deriv_const']
  simp [planar]; ring

/-- **Energy and spin are kept in free fall.** Around a hole, f·t' (energy) and r²·φ' (spin) never change. -/
theorem fall_keeps (ht : ContDiff ℝ 2 t) (hr : ContDiff ℝ 2 r) (hφ : ContDiff ℝ 2 φ) (r0 : ∀ s, r s ≠ 0)
    (h : ∀ s, r s ≠ 2 * m) (fall : Falls (still (holeRate m 0)) (planar t r φ)) (s u : ℝ) :
    holeRate m 0 (r s) * deriv t s = holeRate m 0 (r u) * deriv t u ∧ r s ^ 2 * deriv φ s = r u ^ 2 * deriv φ u := by
  have F := (planar_falls r0 h).mp fall
  have one : ∀ {q : ℝ → ℝ}, ContDiff ℝ 2 q → ∀ s, HasDerivAt q (deriv q s) s := fun hq s =>
    (hq.differentiable (by norm_num) s).hasDerivAt
  have two : ∀ {q : ℝ → ℝ}, ContDiff ℝ 2 q → ∀ s, HasDerivAt (deriv q) (deriv (deriv q) s) s := fun hq s =>
    ((hq.deriv' (n := 1)).differentiable (by norm_num) s).hasDerivAt
  have a : ∀ s, HasDerivAt (fun s => holeRate m 0 (r s) * deriv t s) 0 s := fun s => by
    have n := hole_ne (r0 s) (h s)
    have q := r0 s
    refine (((holeRate_deriv m 0 (r0 s)).comp s (one hr s)).fun_mul (two ht s)).congr_deriv ?_
    rw [(F s).1, Function.comp_apply]; field_simp; ring
  have b : ∀ s, HasDerivAt (fun s => r s ^ 2 * deriv φ s) 0 s := fun s => by
    have q := r0 s
    refine (((one hr s).fun_pow 2).fun_mul (two hφ s)).congr_deriv ?_
    rw [(F s).2.2]; push_cast; field_simp; ring
  exact ⟨is_const_of_deriv_eq_zero (fun s => (a s).differentiableAt) (fun s => (a s).deriv) s u,
    is_const_of_deriv_eq_zero (fun s => (b s).differentiableAt) (fun s => (b s).deriv) s u⟩

/-- **Where the orbit potential comes from.** For matter falling freely around a hole, with energy E and spin L, the
    radius obeys r'² = E² − V(r), and V is `orbitV` (§47), until now taken from general relativity. -/
theorem orbitV_derived (ht : ContDiff ℝ 2 t) (hr : ContDiff ℝ 2 r) (hφ : ContDiff ℝ 2 φ) (r0 : ∀ s, r s ≠ 0)
    (h : ∀ s, r s ≠ 2 * m) (fall : Falls (still (holeRate m 0)) (planar t r φ))
    (matter : ∀ s, pace (still (holeRate m 0)) (planar t r φ) s = -1) :
    ∃ E L, ∀ s, deriv r s ^ 2 = E ^ 2 - orbitV m (L ^ 2) (r s) := by
  refine ⟨holeRate m 0 (r 0) * deriv t 0, r 0 ^ 2 * deriv φ 0, fun s => ?_⟩
  obtain ⟨e, l⟩ := fall_keeps ht hr hφ r0 h fall 0 s
  have n := hole_ne (r0 s) (h s)
  have q := r0 s
  have p := matter s
  rw [planar_pace] at p
  have v : orbitV m ((r s ^ 2 * deriv φ s) ^ 2) (r s) = holeRate m 0 (r s) * (1 + r s ^ 2 * deriv φ s ^ 2) := by
    unfold orbitV holeRate; field_simp; ring
  rw [e, l, v]
  field_simp at p; linear_combination p

/-- The same for light: r'² = E² − L²·V(r) with V = `photonV` (§47). -/
theorem photonV_derived (ht : ContDiff ℝ 2 t) (hr : ContDiff ℝ 2 r) (hφ : ContDiff ℝ 2 φ) (r0 : ∀ s, r s ≠ 0)
    (h : ∀ s, r s ≠ 2 * m) (fall : Falls (still (holeRate m 0)) (planar t r φ))
    (light : ∀ s, pace (still (holeRate m 0)) (planar t r φ) s = 0) :
    ∃ E L, ∀ s, deriv r s ^ 2 = E ^ 2 - L ^ 2 * photonV m (r s) := by
  refine ⟨holeRate m 0 (r 0) * deriv t 0, r 0 ^ 2 * deriv φ 0, fun s => ?_⟩
  obtain ⟨e, l⟩ := fall_keeps ht hr hφ r0 h fall 0 s
  have n := hole_ne (r0 s) (h s)
  have q := r0 s
  have p := light s
  rw [planar_pace] at p
  have v : (r s ^ 2 * deriv φ s) ^ 2 * photonV m (r s) = holeRate m 0 (r s) * (r s ^ 2 * deriv φ s ^ 2) := by
    unfold photonV holeRate; field_simp; ring
  rw [e, l, v]
  field_simp at p; linear_combination p

/-- A circle at radius R: the clock advances u and the angle ω per step. -/
noncomputable def circle (u R ω : ℝ) : ℝ → Smooth := planar (fun s => u * s) (fun _ => R) fun s => ω * s

/-- **Kepler's law is exact.** A circle around a hole is free fall exactly when R³ω² = m u², even in strong gravity. Time
    here is the coordinate t, the clock of someone far away. -/
theorem circle_falls {u R ω : ℝ} (r0 : 0 < R) (h : R ≠ 2 * m) :
    Falls (still (holeRate m 0)) (circle u R ω) ↔ R ^ 3 * ω ^ 2 = m * u ^ 2 := by
  have n := hole_ne r0.ne' h
  have d : ∀ c s : ℝ, deriv (fun s => c * s) s = c := fun c s => by
    simp
  have d' : ∀ c : ℝ, deriv (fun s => c * s) = fun _ => c := fun c => funext (d c)
  rw [circle, planar_falls (fun _ => r0.ne') fun _ => h]
  simp only [d', deriv_const']
  have q := r0.ne'
  constructor
  · intro k
    have := (k 0).2.1
    have e : holeRate m 0 R ^ 2 * (R ^ 3 * ω ^ 2 - m * u ^ 2) = 0 := by field_simp at this; linear_combination -this
    linarith [(mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 n)]
  · intro k s
    refine ⟨by simp, ?_, by simp⟩
    have e : ω ^ 2 = m * u ^ 2 / R ^ 3 := by rw [← k]; field_simp
    rw [e]; field_simp; ring

/-- **The photon sphere.** Light can circle a hole in free fall at just one radius, R = 3m. This comes from
    the geometry alone, and it is the radius `photon_sphere` (§47) finds from the potential. -/
theorem light_circles {u R ω : ℝ} (hu : u ≠ 0) (r0 : 0 < R) (h : R ≠ 2 * m)
    (light : ∀ s, pace (still (holeRate m 0)) (circle u R ω) s = 0) :
    (Falls (still (holeRate m 0)) (circle u R ω) ↔ R = 3 * m) ∧ (R = 3 * m ↔ HasDerivAt (photonV m) 0 R) := by
  refine ⟨?_, (photon_sphere m R r0.ne').symm⟩
  have d : ∀ c s : ℝ, deriv (fun s => c * s) s = c := fun c s => by
    simp
  have p := light 0
  rw [circle, planar_pace, d, d, deriv_const, zero_pow two_ne_zero, zero_div, add_zero] at p
  have q := r0.ne'
  rw [circle_falls r0 h]
  have e : R ^ 3 * ω ^ 2 = (R - 2 * m) * u ^ 2 := by
    linear_combination R * p + u ^ 2 * hole_mul (m := m) q
  rw [e, mul_left_inj' (pow_ne_zero 2 hu)]
  constructor <;> intro k <;> linarith

/-- **Circles of matter.** For matter with its own clock, a circle is free fall exactly where the potential `orbitV` is
    level. With `orbitV_derived`, this puts the last stable orbit R = 6m of `isco` (§47) on the geometry. -/
theorem matter_circles {u R ω : ℝ} (r0 : 0 < R) (h : R ≠ 2 * m)
    (matter : ∀ s, pace (still (holeRate m 0)) (circle u R ω) s = -1) :
    Falls (still (holeRate m 0)) (circle u R ω) ↔ dOrbitV m ((R ^ 2 * ω) ^ 2) R = 0 := by
  have d : ∀ c s : ℝ, deriv (fun s => c * s) s = c := fun c s => by
    simp
  have p := matter 0
  rw [circle, planar_pace, d, d, deriv_const, zero_pow two_ne_zero, zero_div, add_zero] at p
  have q := r0.ne'
  have w : R - 2 * m ≠ 0 := sub_ne_zero.mpr h
  rw [circle_falls r0 h]
  have e : (R - 2 * m) * u ^ 2 = R + R ^ 3 * ω ^ 2 := by
    linear_combination -R * p - u ^ 2 * hole_mul (m := m) q
  have v : dOrbitV m ((R ^ 2 * ω) ^ 2) R * R ^ 3 = -2 * (R - 2 * m) * (R ^ 3 * ω ^ 2 - m * u ^ 2) := by
    have : dOrbitV m ((R ^ 2 * ω) ^ 2) R * R ^ 3 = 2 * m * R - 2 * R ^ 4 * ω ^ 2 + 6 * m * R ^ 3 * ω ^ 2 := by
      unfold dOrbitV; field_simp
    rw [this]; linear_combination (-2 * m) * e
  constructor
  · intro k
    rw [k, sub_self, mul_zero] at v
    exact (mul_eq_zero.mp v).resolve_right (pow_ne_zero 3 q)
  · intro k
    rw [k, zero_mul] at v
    have := (mul_eq_zero.mp v.symm).resolve_left (mul_ne_zero (by norm_num) w)
    linarith
end orbit

end SmoothLimit.HolesAndCosmos

end QTS

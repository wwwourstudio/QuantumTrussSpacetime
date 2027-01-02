/-
  QTS · The smooth limit
  From the truss rule to Einstein's equations on smooth spacetime.
  Section §101 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.SpacetimeGravity

open Real Filter Topology

namespace QTS

/-! ## §101 The smooth limit

The truss rule for gravity (`bend`, §85) counts differences along struts. This section shrinks the struts.

* Differences settle on derivatives, so the rule becomes Einstein's linear rule on smooth spacetime: `bend_settles`.
* Gravity need not be weak. An observer who falls freely sees flat geometry with no slope at the place where they are, and
  there the nonlinear terms of Einstein's curvature vanish: `einstein_falling`. So a truss laid in that frame counts
  Einstein's full curvature, and its law becomes G = 8πG·T exactly: `truss_counts_einstein`, `full_einstein`.

The falling frame is a hypothesis here (`Falling`); §104 proves that there is one at every point. `tidal_curved` gives a
curved example.

What is not proved. The rule used here is the one of §85, checked point by point. That
Regge's nonlinear equations reduce to it on a fine truss is not proved (§106 goes part of the way), nor that whole
solutions of Regge's nonlinear equations (§98, §100) close in on solutions of Einstein's. -/

namespace SmoothLimit

/-- Space and time with no grain: four real coordinates. -/
abbrev Smooth := Fin 4 → ℝ

/-- A node's place, when struts have length a and node 0 sits at x. -/
def place (x : Smooth) (a : ℝ) (n : Node) : Smooth := x + a • fun i => (n i : ℝ)

/-- A smooth field read off at the nodes. -/
def read (x : Smooth) (a : ℝ) (g : Smooth → ℝ) (n : Node) : ℝ := g (place x a n)

/-- Second derivative along directions i and j. -/
noncomputable def d2 (i j : Fin 4) (g : Smooth → ℝ) (x : Smooth) : ℝ :=
  fderiv ℝ (fderiv ℝ g) x (Pi.single i 1) (Pi.single j 1)

/-- Differences over a², at every node, close in on L as the struts shrink. -/
def Settles (f : ℝ → Node → ℝ) (L : ℝ) : Prop := ∀ m, Tendsto (fun a => f a m / a ^ 2) (𝓝[>] 0) (𝓝 L)

theorem Settles.add {f g : ℝ → Node → ℝ} {L M : ℝ} (hf : Settles f L) (hg : Settles g M) :
    Settles (fun a => f a + g a) (L + M) := fun m => by
  simpa only [Pi.add_apply, add_div] using (hf m).add (hg m)
theorem Settles.sub {f g : ℝ → Node → ℝ} {L M : ℝ} (hf : Settles f L) (hg : Settles g M) :
    Settles (fun a => f a - g a) (L - M) := fun m => by
  simpa only [Pi.sub_apply, sub_div] using (hf m).sub (hg m)
theorem Settles.smul {f : ℝ → Node → ℝ} {L : ℝ} (c : ℝ) (hf : Settles f L) :
    Settles (fun a => c • f a) (c * L) := fun m => by
  simpa only [Pi.smul_apply, smul_eq_mul, mul_div_assoc] using (hf m).const_mul c
theorem Settles.sum {ι : Type*} [Fintype ι] {f : ι → ℝ → Node → ℝ} {L : ι → ℝ} (h : ∀ k, Settles (f k) (L k)) :
    Settles (fun a => ∑ k, f k a) (∑ k, L k) := fun m => by
  simpa only [Finset.sum_apply, Finset.sum_div] using tendsto_finsetSum Finset.univ fun k _ => h k m
theorem Settles.onward {f : ℝ → Node → ℝ} {L : ℝ} (i : Fin 4) (h : Settles f L) :
    Settles (fun a => onward i (f a)) L := fun m => h (m + step i)
theorem Settles.backward {f : ℝ → Node → ℝ} {L : ℝ} (i : Fin 4) (h : Settles f L) :
    Settles (fun a => backward i (f a)) L := fun m => h (m - step i)

/-- **Differences along struts become derivatives.** -/
theorem differences_settle (g : Smooth → ℝ) (hg : ContDiff ℝ 2 g) (x : Smooth) (i j : Fin 4) :
    Settles (fun a => aheadL i (aheadL j (read x a g))) (d2 i j g x) := fun m => by
  have d1 : ∀ y, HasFDerivAt g (fderiv ℝ g y) y := fun y => (hg.differentiable (by norm_num) y).hasFDerivAt
  have d2' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have tay := fun v w => Convex.taylor_approx_two_segment (s := Set.univ) (f := g) (f' := fderiv ℝ g) (x := x)
    convex_univ (fun y _ => d1 y) (Set.mem_univ x) d2'.hasFDerivWithinAt (v := v) (w := w) (by simp) (by simp)
  let o : Smooth := fun k => (m k : ℝ)
  have t1 := (tay (o + Pi.single i 1) (Pi.single j 1)).sub (tay o (Pi.single j 1))
  have t2 := t1.tendsto_div_nhds_zero
  have t3 := t2.add_const (d2 i j g x)
  rw [zero_add] at t3
  refine t3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have a0 : a ≠ 0 := (show (0 : ℝ) < a from ha).ne'
  have p : ∀ n : Node, place x a (n + step j) = x + a • (fun k => (n k : ℝ)) + a • Pi.single j 1 := fun n => by
    funext k; simp [place, step, Pi.single_apply, mul_add, add_assoc]
  have p' : ∀ n : Node, place x a n = x + a • (fun k => (n k : ℝ)) := fun n => rfl
  have p'' : (fun k => ((m + step i) k : ℝ)) = o + Pi.single i 1 := by
    funext k; simp [step, o, Pi.single_apply]
  simp only [aheadL, LinearMap.coe_mk, AddHom.coe_mk, ahead, read]
  rw [show m + Pi.single i 1 + Pi.single j 1 = (m + step i) + step j from rfl, show m + Pi.single j 1 = m + step j from rfl,
    show m + Pi.single i 1 = m + step i from rfl, p, p, p', p', p'']
  simp only [d2, map_add, add_apply, smul_eq_mul, smul_add, add_assoc]
  field_simp
  ring

/-- Einstein's linear rule on smooth spacetime, for a small stretch H of the flat geometry. -/
noncomputable def smoothBend (w : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → Smooth → ℝ) (i j : Fin 4) (x : Smooth) : ℝ :=
  ∑ k, w k * d2 k k (H i j) x - ∑ k, w k * d2 i k (H k j) x - ∑ k, w k * d2 j k (H k i) x
    + ∑ k, w k * d2 i j (H k k) x
    + if i = j then (w i)⁻¹ * (∑ k, w k * ∑ l, w l * d2 k l (H l k) x - ∑ k, w k * ∑ l, w l * d2 k k (H l l) x)
      else 0

/-- **The truss rule becomes Einstein's smooth rule.** Read any smooth stretch of spacetime off at the nodes. As the
    struts shrink, the curvature counted along the struts closes in on the curvature of smooth spacetime. -/
theorem bend_settles (w : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → Smooth → ℝ) (hH : ∀ i j, ContDiff ℝ 2 (H i j))
    (x : Smooth) (i j : Fin 4) :
    Settles (fun a => bend w (fun i j => read x a (H i j)) i j) (smoothBend w H i j x) := by
  have D := fun i j k l => differences_settle (H i j) (hH i j) x k l
  -- each part of the rule, as a shifted double difference
  have flow : ∀ i j, Settles (fun a => aheadL i (netFlow w (fun i j => read x a (H i j)) j))
      (∑ k, w k * d2 i k (H k j) x) := fun i j => by
    have h := Settles.sum fun k => ((D k j i k).backward k).smul (w k)
    convert h using 2 with a
    simp only [netFlow, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← backL_aheadL, ← backward_aheadL, aheadL_comm]
  have tot : ∀ i j, Settles (fun a => aheadL i (aheadL j (total w (fun i j => read x a (H i j)))))
      (∑ k, w k * d2 i j (H k k) x) := fun i j => by
    have h := Settles.sum fun k => ((D k k i j).backward k).smul (w k)
    convert h using 2 with a
    simp only [total, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have c : ∀ (i k : Fin 4) (f : Node → ℝ), aheadL i (backward k f) = backward k (aheadL i f) := fun i k f => by
      funext y; simp only [aheadL, backward, LinearMap.coe_mk, AddHom.coe_mk, ahead, step]; congr 2; abel
    rw [c, c]
  have wav : Settles (fun a => wave w (read x a (H i j))) (∑ k, w k * d2 k k (H i j) x) := by
    have h := Settles.sum fun k => ((D i j k k).backward k).smul (w k)
    convert h using 2 with a
    rw [wave_eq]
    exact Finset.sum_congr rfl fun k _ => by rw [← backward_aheadL]
  have kn : Settles (fun a => knot w (fun i j => read x a (H i j)))
      (∑ k, w k * ∑ l, w l * d2 k l (H l k) x - ∑ k, w k * ∑ l, w l * d2 k k (H l l) x) := by
    have h1 := Settles.sum fun k => ((flow k k).backward k).smul (w k)
    have h2 := Settles.sum fun k => ((tot k k).backward k).smul (w k)
    convert h1.sub h2 using 2 with a
    rw [knot, wave_eq]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => by rw [← backward_aheadL]
  have main := ((wav.sub (flow i j)).sub (flow j i)).add (tot i j)
  by_cases e : i = j
  · have r := main.add ((kn.onward i).smul (w i)⁻¹)
    convert r using 2 with a
    · simp only [bend, e, ite_true]
    · simp only [smoothBend, e, ite_true]
  · convert main using 2 with a
    · simp only [bend, e, ite_false, add_zero]
    · simp only [smoothBend, e, ite_false, add_zero]

/-- **Einstein's smooth equations from the truss.** If a smooth stretch H obeys the truss law with source S, with
    an error that shrinks faster than a², then H obeys Einstein's equations on smooth spacetime exactly. This is for
    weak gravity. -/
theorem smooth_einstein (w : Fin 4 → ℝ) (κ : ℝ) (H S : Fin 4 → Fin 4 → Smooth → ℝ)
    (hH : ∀ i j, ContDiff ℝ 2 (H i j)) (x : Smooth) (i j : Fin 4)
    (law : Tendsto (fun a => (bend w (fun i j => read x a (H i j)) i j 0 - κ * a ^ 2 * S i j x) / a ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    smoothBend w H i j x = κ * S i j x := by
  have b := bend_settles w H hH x i j 0
  have c : Tendsto (fun a => bend w (fun i j => read x a (H i j)) i j 0 / a ^ 2) (𝓝[>] 0) (𝓝 (κ * S i j x)) := by
    have := law.add_const (κ * S i j x)
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have a0 : a ≠ 0 := (show (0 : ℝ) < a from ha).ne'
    field_simp; ring
  exact tendsto_nhds_unique b c

/-- The other way: a smooth solution obeys the truss law, up to an error that vanishes with the struts. -/
theorem einstein_on_truss (w : Fin 4 → ℝ) (κ : ℝ) (H S : Fin 4 → Fin 4 → Smooth → ℝ)
    (hH : ∀ i j, ContDiff ℝ 2 (H i j)) (x : Smooth) (i j : Fin 4) (law : smoothBend w H i j x = κ * S i j x) :
    Tendsto (fun a => bend w (fun i j => read x a (H i j)) i j 0 / a ^ 2) (𝓝[>] 0) (𝓝 (κ * S i j x)) :=
  law ▸ bend_settles w H hH x i j 0

/-! ### The full equations, in a falling frame -/

/-- Slope along direction i. -/
noncomputable def slope (i : Fin 4) (g : Smooth → ℝ) (x : Smooth) : ℝ := fderiv ℝ g x (Pi.single i 1)

/-- The metric's inverse at a point. -/
noncomputable def inverse (g : Fin 4 → Fin 4 → Smooth → ℝ) (k l : Fin 4) (x : Smooth) : ℝ :=
  (Matrix.of fun i j => g i j x)⁻¹ k l

/-- Christoffel's symbols: how straight lines bend in these coordinates. -/
noncomputable def christoffel (g : Fin 4 → Fin 4 → Smooth → ℝ) (k i j : Fin 4) (x : Smooth) : ℝ :=
  ∑ l, inverse g k l x * ((slope i (g l j) x + slope j (g l i) x - slope l (g i j) x) / 2)

/-- Ricci's curvature in full, with its nonlinear terms. -/
noncomputable def ricci (g : Fin 4 → Fin 4 → Smooth → ℝ) (i j : Fin 4) (x : Smooth) : ℝ :=
  ∑ k, (slope k (christoffel g k i j) x - slope j (christoffel g k i k) x)
    + ∑ k, ∑ l, (christoffel g k k l x * christoffel g l i j x - christoffel g k j l x * christoffel g l i k x)

/-- Einstein's curvature in full. -/
noncomputable def einstein (g : Fin 4 → Fin 4 → Smooth → ℝ) (i j : Fin 4) (x : Smooth) : ℝ :=
  ricci g i j x - g i j x / 2 * ∑ k, ∑ l, inverse g k l x * ricci g k l x

/-- Coordinates of an observer falling freely at x: there the geometry is flat and has no slope. Curvature is still
    there, in the second derivatives. -/
structure Falling (w : Fin 4 → ℝ) (g : Fin 4 → Fin 4 → Smooth → ℝ) (x : Smooth) : Prop where
  flat : ∀ i j, g i j x = FullGravity.flat w i j
  level : ∀ i j k, slope k (g i j) x = 0

/-- Order of differences does not matter. -/
theorem d2_symm (g : Smooth → ℝ) (hg : ContDiff ℝ 2 g) (x : Smooth) (i j : Fin 4) : d2 i j g x = d2 j i g x :=
  (hg.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- Where a factor vanishes, only its slope counts. -/
theorem slope_mul_zero (f h : Smooth → ℝ) (x : Smooth) (hf : ContinuousAt f x) (h0 : h x = 0)
    (hh : DifferentiableAt ℝ h x) : HasFDerivAt (fun y => f y * h y) (f x • fderiv ℝ h x) x := by
  rw [hasFDerivAt_iff_isLittleO]
  have a := (hasFDerivAt_iff_isLittleO.mp hh.hasFDerivAt)
  have b : (fun y => f y * (h y - h x - fderiv ℝ h x (y - x))) =o[𝓝 x] fun y => y - x := by
    simpa using (hf.isBigO_one ℝ).mul_isLittleO a.norm_right |>.norm_right
  have c : (fun y => (f y - f x) * fderiv ℝ h x (y - x)) =o[𝓝 x] fun y => y - x := by
    have s : (fun y => f y - f x) =o[𝓝 x] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]; simpa using hf.sub_const (f x)
    simpa using (s.mul_isBigO ((fderiv ℝ h x).isBigO_sub (𝓝 x) x).norm_right).norm_right
  refine (b.add c).congr_left fun y => ?_
  rw [h0, show (f x • fderiv ℝ h x) (y - x) = f x * fderiv ℝ h x (y - x) from rfl]; ring

/-- **In a falling frame the nonlinear terms vanish.** At that point, Einstein's full curvature is −½ of his linear
    rule. -/
theorem einstein_falling (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (g : Fin 4 → Fin 4 → Smooth → ℝ)
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) (x : Smooth) (fall : Falling w g x)
    (i j : Fin 4) : einstein g i j x = -(smoothBend w g i j x) / 2 := by
  have mat : (Matrix.of fun i j => g i j x) = Matrix.diagonal fun i => (w i)⁻¹ := by
    ext i j; simp [fall.flat, FullGravity.flat, Matrix.diagonal_apply]
  have det0 : (Matrix.of fun i j => g i j x).det ≠ 0 := by
    rw [mat, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hw i)
  have inv0 : ∀ k l, inverse g k l x = if k = l then w k else 0 := fun k l => by
    have : (Matrix.diagonal fun i => (w i)⁻¹)⁻¹ = Matrix.diagonal w := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg _ (funext fun i => inv_mul_cancel₀ (hw i))
    rw [inverse, mat, this, Matrix.diagonal_apply]
  have cont : ∀ k l, ContinuousAt (inverse g k l) x := fun k l => by
    have cm : Continuous fun y => Matrix.of fun i j => g i j y := continuous_matrix fun i j => (hg i j).continuous
    have e : inverse g k l = fun y => ((Matrix.of fun i j => g i j y).det)⁻¹ *
        (Matrix.of fun i j => g i j y).adjugate k l := by
      funext y; rw [inverse, Matrix.inv_def]; simp
    rw [e]
    exact (cm.matrix_det.continuousAt.inv₀ det0).mul (cm.matrix_adjugate.matrix_elem k l).continuousAt
  have gam0 : ∀ k i j, christoffel g k i j x = 0 := fun k i j => by simp [christoffel, fall.level]
  have sd : ∀ i j k, DifferentiableAt ℝ (slope k (g i j)) x := fun i j k =>
    (((hg i j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).clm_apply
      (differentiableAt_const _)
  have ss : ∀ i j k l, fderiv ℝ (slope k (g i j)) x (Pi.single l 1) = d2 l k (g i j) x := fun i j k l => by
    have := (((hg i j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single k (1 : ℝ) : Smooth) x)
    rw [show slope k (g i j) = fun y => fderiv ℝ (g i j) y (Pi.single k 1) from rfl, this.fderiv]
    simp [d2]
  have dgam : ∀ m k i j, slope m (christoffel g k i j) x
      = w k * ((d2 m i (g k j) x + d2 m j (g k i) x - d2 m k (g i j) x) / 2) := fun m k i j => by
    have dh : ∀ l, DifferentiableAt ℝ
        (fun y => (slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2) x := fun l => by
      have := (((sd l j i).fun_add (sd l i j)).fun_sub (sd i j l)).fun_mul (differentiableAt_const (2⁻¹ : ℝ))
      simpa only [div_eq_mul_inv] using this
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => slope_mul_zero (inverse g k l)
      (fun y => (slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2) x (cont k l)
      (by simp [fall.level]) (dh l)
    rw [slope, show christoffel g k i j = fun y => ∑ l, inverse g k l y *
      ((slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2) from rfl, h.fderiv]
    have inner : ∀ l, fderiv ℝ (fun y => (slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2) x
        (Pi.single m 1) = (d2 m i (g l j) x + d2 m j (g l i) x - d2 m l (g i j) x) / 2 := fun l => by
      have := ((((sd l j i).hasFDerivAt.fun_add (sd l i j).hasFDerivAt).fun_sub (sd i j l).hasFDerivAt).const_smul (1 / 2 : ℝ))
      rw [show (fun y => (slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2) =
        (1 / 2 : ℝ) • fun y => slope i (g l j) y + slope j (g l i) y - slope l (g i j) y from
        funext fun y => by simp only [Pi.smul_apply, smul_eq_mul]; ring,
        this.fderiv]
      simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, ss]; ring
    simp only [sum_apply, smul_apply, smul_eq_mul, inner, inv0]
    simp
  have ric : ∀ i j, ricci g i j x = ∑ k, w k * ((d2 i k (g k j) x + d2 j k (g k i) x - d2 k k (g i j) x
      - d2 i j (g k k) x) / 2) := fun i j => by
    simp only [ricci, gam0, dgam, mul_zero, sub_self, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [d2_symm _ (hg k j) x k i, d2_symm _ (hg k i) x k j, d2_symm _ (hg k k) x j i, sym i k]; ring
  have tr : ∑ k, ∑ l, inverse g k l x * ricci g k l x = ∑ k, w k * ricci g k k x := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [inv0]
  rw [einstein, tr, fall.flat]
  simp only [ric, smoothBend, FullGravity.flat]
  have s10 := sym 1 0; have s20 := sym 2 0; have s30 := sym 3 0
  have s21 := sym 2 1; have s31 := sym 3 1; have s32 := sym 3 2
  have y := fun i j k l => d2_symm _ (hg i j) x k l
  by_cases e : i = j
  · subst e
    simp only [ite_true, Fin.sum_univ_four, s10, s20, s30, s21, s31, s32]
    simp only [y _ _ 1 0, y _ _ 2 0, y _ _ 3 0, y _ _ 2 1, y _ _ 3 1, y _ _ 3 2]
    ring
  · simp only [e, ite_false, zero_div, zero_mul, sub_zero, add_zero]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **The truss counts Einstein's full curvature.** Lay a truss in the frame of a freely falling observer, in any
    smooth curved spacetime. As the struts shrink, the truss rule gives exactly −2 times Einstein's curvature at that
    point. All the nonlinear terms are included, and gravity need not be weak. -/
theorem truss_counts_einstein (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (g : Fin 4 → Fin 4 → Smooth → ℝ)
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) (x : Smooth) (fall : Falling w g x)
    (i j : Fin 4) :
    Settles (fun a => bend w (fun i j => read x a (g i j)) i j) (-2 * einstein g i j x) := by
  rw [einstein_falling w hw g hg sym x fall i j]
  convert bend_settles w g hg x i j using 1; ring

/-- **Einstein's full equations.** If the truss law holds in the falling frame at x, up to an error that shrinks faster
    than a², then the smooth spacetime obeys Einstein's equations there, G = 8πG·T, and the other way round. -/
theorem full_einstein (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (G : ℝ) (g T : Fin 4 → Fin 4 → Smooth → ℝ)
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) (x : Smooth) (fall : Falling w g x)
    (i j : Fin 4) :
    Tendsto (fun a => (bend w (fun i j => read x a (g i j)) i j 0 - -(16 * π * G) * a ^ 2 * T i j x) / a ^ 2)
      (𝓝[>] 0) (𝓝 0) ↔ einstein g i j x = 8 * π * G * T i j x := by
  have e := einstein_falling w hw g hg sym x fall i j
  constructor
  · intro law
    have := smooth_einstein w (-(16 * π * G)) g T hg x i j law
    rw [e, this]; ring
  · intro law
    have s : smoothBend w g i j x = -(16 * π * G) * T i j x := by linarith
    have := (einstein_on_truss w _ g T hg x i j s).sub_const (-(16 * π * G) * T i j x)
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have a0 : a ≠ 0 := (show (0 : ℝ) < a from ha).ne'
    field_simp

/-- A curved spacetime seen from a falling frame: clocks run slower away from the middle, by an amount that
    grows with the square of the distance along direction 1. -/
noncomputable def tidal (w : Fin 4 → ℝ) (i j : Fin 4) (y : Smooth) : ℝ :=
  FullGravity.flat w i j + if i = 0 ∧ j = 0 then y 1 ^ 2 else 0

/-- **Falling frames can hold real curvature.** So the two theorems above are not empty. -/
theorem tidal_curved (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) :
    Falling w (tidal w) 0 ∧ einstein (tidal w) 3 3 0 = (w 3)⁻¹ * w 0 * w 1 := by
  have s : ∀ i j (y : Smooth), HasFDerivAt (tidal w i j)
      ((if i = 0 ∧ j = 0 then 2 * y 1 else 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) y :=
    fun i j y => by
      by_cases e : i = 0 ∧ j = 0
      · have p := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt (x := y)).pow 2
        have q := p.const_add (FullGravity.flat w i j)
        have f : tidal w i j = fun y => FullGravity.flat w i j + y 1 ^ 2 := by
          funext y; simp [tidal, e]
        rw [f, ite_eq_left e]
        refine q.congr_fderiv ?_
        ext v; simp
      · have f : tidal w i j = fun _ => FullGravity.flat w i j := by funext y; simp [tidal, e]
        rw [f, ite_eq_right e, zero_smul]; exact hasFDerivAt_const _ _
  have fall : Falling w (tidal w) 0 := ⟨fun i j => by simp [tidal], fun i j k => by rw [slope, (s i j 0).fderiv]; simp⟩
  refine ⟨fall, ?_⟩
  have c2 : ∀ i j, ContDiff ℝ 2 (tidal w i j) := fun i j => by
    unfold tidal; split_ifs <;> fun_prop
  have dd : ∀ k l i j, d2 k l (tidal w i j) 0 = if (i = 0 ∧ j = 0) ∧ k = 1 ∧ l = 1 then 2 else 0 := fun k l i j => by
    have f : fderiv ℝ (tidal w i j) = fun y => (if i = 0 ∧ j = 0 then 2 * y 1 else 0) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 := funext fun y => (s i j y).fderiv
    by_cases e : i = 0 ∧ j = 0
    · have p := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
        (x := (0 : Smooth))).const_mul 2).smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)
      have f' : fderiv ℝ (tidal w i j) = fun y => (2 * (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) y) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 := by rw [f]; simp [e]
      rw [d2, f', p.fderiv]
      fin_cases k <;> fin_cases l <;> simp [e]
    · rw [d2, f]; simp [e]
  rw [einstein_falling w hw _ c2 (fun i j => by funext y; simp only [tidal, FullGravity.flat, and_comm, eq_comm (a := i)]; by_cases e : j = i <;> simp [e]) 0 fall]
  simp only [smoothBend, dd, Fin.sum_univ_four]
  simp; ring
end SmoothLimit

end QTS

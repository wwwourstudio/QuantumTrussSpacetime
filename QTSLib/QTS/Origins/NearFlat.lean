/-
  QTS · Gravity near a flat truss
  Regge's nonlinear equations close to a flat truss.
  Section §106 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.HeavyPairs

open Real

namespace QTS

/-! ## §106 Gravity near a flat truss

§98 and §100 proved Regge's nonlinear equations. This section asks what they become when the truss is almost flat.

* **They become linear.** Near a flat truss the left side changes only through the missing angles: `near_flat_law`.
* **The linear law is symmetric** and comes from the action: `linear_symm`, `linear_is_hessian`.
* **Moving nodes is invisible.** Lay a truss out in flat space and move its nodes: nothing goes missing around any
  triangle, exactly and not only to first order: `moving_nodes_invisible`. So the linear law balances at every node,
  and only matter that does the same can be its source: `balance_at_every_node`, `source_balances`.
* **What is then left open is ten numbers.** A symmetric rule with two differences that does not feel relabelling is
  Einstein's linear rule for some flat background, and ten entries of its table say which: `background_forced`,
  `einstein_from_ten`.

What is assumed. The truss has no edge: the blocks around each triangle form a closed ring (`Ring`) and do not fold back
(`Ring.Onward`). No wall or triangle lies along light.

That such a truss exists was checked by computer on one example, a
lattice that closes on itself, and not in Lean.

What is not proved. That the linear law of a real truss, for waves much longer than its struts, is a rule of the kind in
the last point, and that its ten numbers are those of the truss itself. So this section does not derive the rule `bend`
of §85 from Regge's equations. -/

namespace NearFlat
open Filter Topology

/-! ### The law near a flat truss -/
section General
set_option linter.unusedSectionVars false
variable {Ed H : Type*} [Fintype Ed] [Fintype H] [DecidableEq Ed]

/-- Areas and missing angles can be differentiated twice in all struts at once. Proved below for real trusses. -/
structure Smooth (R : Regge4 Ed H) : Prop where
  area : ∀ h, ∀ q ∈ R.admissible, ContDiffAt ℝ 2 (R.area h) q
  missing : ∀ h, ∀ q ∈ R.admissible, ContDiffAt ℝ 2 (R.δ h) q

/-- The left side of Regge's equation for strut k. -/
noncomputable def left (R : Regge4 Ed H) (k : Ed) (q : Ed → ℝ) : ℝ := ∑ h, R.dArea h k q * R.δ h q

/-- The linear law near a flat truss: how the left side for strut k answers to strut l. -/
noncomputable def linear (R : Regge4 Ed H) (q : Ed → ℝ) (k l : Ed) : ℝ := ∑ h, R.dArea h k q * R.dδ h l q

theorem one_strut (q : Ed → ℝ) (k : Ed) :
    HasDerivAt (fun t : ℝ => Function.update q k (q k + t)) (Pi.single k 1) 0 := by
  rw [hasDerivAt_pi]
  intro i
  by_cases e : i = k
  · subst e; simpa using (hasDerivAt_id (0 : ℝ)).const_add (q i)
  · simpa [e] using hasDerivAt_const (0 : ℝ) (q i)

/-- A rate along one strut is the slope in that direction. -/
theorem slope (f : (Ed → ℝ) → ℝ) (q : Ed → ℝ) (hf : DifferentiableAt ℝ f q) (k : Ed) (d : ℝ)
    (h : HasDerivAt (fun t => f (Function.update q k (q k + t))) d 0) : fderiv ℝ f q (Pi.single k 1) = d := by
  have e : Function.update q k (q k + 0) = q := by simp
  have := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [e]; exact hf.hasFDerivAt) (one_strut q k)
  exact this.unique h

theorem area_slope (R : Regge4 Ed H) (S : Smooth R) (h : H) (k : Ed) (q : Ed → ℝ) (hq : q ∈ R.admissible) :
    R.dArea h k q = fderiv ℝ (R.area h) q (Pi.single k 1) :=
  (slope _ q ((S.area h q hq).differentiableAt two_ne_zero) k _ (R.hasDerivArea h k q hq)).symm

theorem missing_slope (R : Regge4 Ed H) (S : Smooth R) (h : H) (k : Ed) (q : Ed → ℝ) (hq : q ∈ R.admissible) :
    R.dδ h k q = fderiv ℝ (R.δ h) q (Pi.single k 1) :=
  (slope _ q ((S.missing h q hq).differentiableAt two_ne_zero) k _ (R.hasDerivδ h k q hq)).symm

/-- Any change of the struts is a sum of changes of single struts. -/
theorem slope_sum (L : (Ed → ℝ) →L[ℝ] ℝ) (v : Ed → ℝ) : L v = ∑ l, L (Pi.single l 1) * v l := by
  conv_lhs => rw [show v = ∑ l, v l • (Pi.single l 1 : Ed → ℝ) from by
    funext i; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, mul_comm]

theorem slope_smooth (f : (Ed → ℝ) → ℝ) (q : Ed → ℝ) (hf : ContDiffAt ℝ 2 f q) (k : Ed) :
    DifferentiableAt ℝ (fun p => fderiv ℝ f p (Pi.single k 1)) q :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)

/-- How fast an area changes with a strut is itself smooth. -/
theorem dArea_smooth (R : Regge4 Ed H) (S : Smooth R) (h : H) (k : Ed) (q : Ed → ℝ) (hq : q ∈ R.admissible) :
    DifferentiableAt ℝ (R.dArea h k) q :=
  (slope_smooth _ q (S.area h q hq) k).congr_of_eventuallyEq <| by
    filter_upwards [R.admissible_open.mem_nhds hq] with p hp using area_slope R S h k p hp

theorem dmissing_smooth (R : Regge4 Ed H) (S : Smooth R) (h : H) (k : Ed) (q : Ed → ℝ) (hq : q ∈ R.admissible) :
    DifferentiableAt ℝ (R.dδ h k) q :=
  (slope_smooth _ q (S.missing h q hq) k).congr_of_eventuallyEq <| by
    filter_upwards [R.admissible_open.mem_nhds hq] with p hp using missing_slope R S h k p hp

/-- **Near a flat truss gravity is linear.** Start from a truss with nothing missing around any triangle and change
    its struts in any way, at rate v. The left side of Regge's nonlinear equation then changes at the rate
    `linear`·v. How areas bend (their second derivatives) drops out. -/
theorem near_flat_law (R : Regge4 Ed H) (S : Smooth R) (q : Ed → ℝ) (hq : q ∈ R.admissible)
    (flat : ∀ h, R.δ h q = 0) (path : ℝ → Ed → ℝ) (v : Ed → ℝ) (start : path 0 = q) (move : HasDerivAt path v 0)
    (k : Ed) : HasDerivAt (fun t => left R k (path t)) (∑ l, linear R q k l * v l) 0 := by
  subst start
  have e : ∑ l, linear R (path 0) k l * v l = ∑ h, (fderiv ℝ (R.dArea h k) (path 0) v * R.δ h (path 0) +
      R.dArea h k (path 0) * fderiv ℝ (R.δ h) (path 0) v) := by
    simp only [flat, mul_zero, zero_add, linear, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [slope_sum _ v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [missing_slope R S h l _ hq, mul_assoc]
  rw [e]
  exact HasDerivAt.fun_sum fun h _ =>
    ((dArea_smooth R S h k _ hq).hasFDerivAt.comp_hasDerivAt (0 : ℝ) move).mul
      (((S.missing h _ hq).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt (0 : ℝ) move)

/-- **The linear law is symmetric**: strut l acts on strut k as k acts on l. It follows from Schläfli's identity, and
    the truss need not even be flat. -/
theorem linear_symm (R : Regge4 Ed H) (S : Smooth R) (q : Ed → ℝ) (hq : q ∈ R.admissible) (k l : Ed) :
    linear R q k l = linear R q l k := by
  have second : ∀ k l, linear R q k l =
      -∑ h, R.area h q * fderiv ℝ (fderiv ℝ (R.δ h)) q (Pi.single k 1) (Pi.single l 1) := fun k l => by
    have z : (fun p => ∑ h, R.area h p * R.dδ h l p) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [R.admissible_open.mem_nhds hq] with p hp using R.schlafli l p hp
    have d : HasFDerivAt (fun p => ∑ h, R.area h p * R.dδ h l p) (∑ h, (R.area h q • fderiv ℝ (R.dδ h l) q +
        R.dδ h l q • fderiv ℝ (R.area h) q)) q := HasFDerivAt.fun_sum fun h _ =>
      ((S.area h q hq).differentiableAt two_ne_zero).hasFDerivAt.mul (dmissing_smooth R S h l q hq).hasFDerivAt
    have u := congrArg (fun L => L (Pi.single k (1 : ℝ))) (d.unique ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq z))
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, zero_apply, Finset.sum_add_distrib] at u
    have s : ∀ h, fderiv ℝ (R.dδ h l) q (Pi.single k 1)
        = fderiv ℝ (fderiv ℝ (R.δ h)) q (Pi.single k 1) (Pi.single l 1) := fun h => by
      have ev : R.dδ h l =ᶠ[𝓝 q] fun p => fderiv ℝ (R.δ h) p (Pi.single l 1) := by
        filter_upwards [R.admissible_open.mem_nhds hq] with p hp using missing_slope R S h l p hp
      rw [ev.fderiv_eq, fderiv_clm_apply
        (((S.missing h q hq).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        (differentiableAt_const _)]
      simp
    simp only [s] at u
    rw [linear]
    have c : ∑ h, R.dArea h k q * R.dδ h l q = ∑ h, R.dδ h l q * fderiv ℝ (R.area h) q (Pi.single k 1) :=
      Finset.sum_congr rfl fun h _ => by rw [area_slope R S h k q hq, mul_comm]
    rw [c]; linarith
  rw [second, second]
  refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
  rw [((S.missing h q hq).isSymmSndFDerivAt (by simp)).eq]

/-- **The linear law comes from the action**: at a flat truss it is how the slopes of the action change, for every
    change of the struts. -/
theorem linear_is_hessian (R : Regge4 Ed H) (S : Smooth R) (q : Ed → ℝ) (hq : q ∈ R.admissible)
    (flat : ∀ h, R.δ h q = 0) (k l : Ed) :
    linear R q k l = fderiv ℝ (fun p => fderiv ℝ R.action p (Pi.single k 1)) q (Pi.single l 1) := by
  have ev : (fun p => fderiv ℝ R.action p (Pi.single k 1)) =ᶠ[𝓝 q] left R k := by
    filter_upwards [R.admissible_open.mem_nhds hq] with p hp
    have da : DifferentiableAt ℝ R.action p := by
      unfold Regge4.action
      exact DifferentiableAt.fun_sum fun h _ => ((S.area h p hp).differentiableAt two_ne_zero).mul
        ((S.missing h p hp).differentiableAt two_ne_zero)
    exact slope _ p da k _ (regge_eom R p hp k)
  have dl : DifferentiableAt ℝ (left R k) q := by
    unfold left
    exact DifferentiableAt.fun_sum fun h _ => (dArea_smooth R S h k q hq).mul
      ((S.missing h q hq).differentiableAt two_ne_zero)
  rw [ev.fderiv_eq, slope _ q dl l]
  have := near_flat_law R S q hq flat (fun t => Function.update q l (q l + t)) (Pi.single l 1) (by simp)
    (one_strut q l) k
  simpa [Pi.single_apply] using this

/-- **What does not turn the truss costs nothing and obeys a law.** If a change v of the struts leaves every missing
    angle unchanged, the linear law does not feel it, and what the linear law gives for any change u is conserved
    along v. -/
theorem unfelt_is_conserved (R : Regge4 Ed H) (S : Smooth R) (q : Ed → ℝ) (hq : q ∈ R.admissible) (v : Ed → ℝ)
    (still : ∀ h, ∑ l, R.dδ h l q * v l = 0) :
    (∀ k, ∑ l, linear R q k l * v l = 0) ∧ ∀ u : Ed → ℝ, ∑ k, v k * ∑ l, linear R q k l * u l = 0 := by
  have a : ∀ k, ∑ l, linear R q k l * v l = 0 := fun k => by
    simp only [linear, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun h _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, still, mul_zero]
  refine ⟨a, fun u => ?_⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  calc ∑ k, v k * (linear R q k l * u l) = (∑ k, linear R q l k * v k) * u l := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by rw [linear_symm R S q hq k l]; ring
    _ = 0 := by rw [a, zero_mul]
end General

/-! ### Real trusses are smooth -/
section Smoothness
open FullGravity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem det_twice {n : Type*} [Fintype n] [DecidableEq n] (M : E → Matrix n n ℝ)
    (h : ∀ i j, ContDiff ℝ 2 fun x => M x i j) : ContDiff ℝ 2 fun x => (M x).det := by
  simp only [Matrix.det_apply]
  exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ => h _ _).const_smul _

theorem table_twice (s : E → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, ContDiff ℝ 2 fun x => s x a b) (i j : Fin 6) :
    ContDiff ℝ 2 fun x => table (s x) i j := by
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact (h a b).neg.div_const 2

theorem wall_twice (s : E → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, ContDiff ℝ 2 fun x => s x a b) (a b : Fin 5) :
    ContDiff ℝ 2 fun x => wall (s x) a b := by
  simp only [wall, Matrix.adjugate_apply]
  refine det_twice _ fun i j => ?_
  by_cases e : i = b.succ
  · subst e; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne e]; exact table_twice s h i j

/-- Angles and boosts can be differentiated twice. -/
theorem turn_twice (p w : E → ℝ) (x : E) (hp : ContDiffAt ℝ 2 p x) (hw : ContDiffAt ℝ 2 w x) (p0 : p x ≠ 0)
    (pw : w x ^ 2 ≠ p x) : ContDiffAt ℝ 2 (fun y => SpacetimeGravity.turn (p y) (w y)) x := by
  have a0 : 0 < |p x| := abs_pos.mpr p0
  have r0 : 0 < √|p x| := Real.sqrt_pos.mpr a0
  have hc : ContDiffAt ℝ 2 (fun y => w y / √|p y|) x := by
    have ab : ContDiffAt ℝ 2 (fun y => |p y|) x := (contDiffAt_abs p0).comp x hp
    exact hw.div (ab.sqrt a0.ne') r0.ne'
  have cs : (w x / √|p x|) ^ 2 = w x ^ 2 / |p x| := by rw [div_pow, Real.sq_sqrt a0.le]
  have cp := hp.continuousAt
  have cw := hw.continuousAt
  rcases lt_or_gt_of_ne p0 with neg | pos
  · refine (Real.contDiff_arsinh.contDiffAt.comp x hc).congr_of_eventuallyEq ?_
    filter_upwards [cp.eventually_lt continuousAt_const neg] with t ht
    simp [SpacetimeGravity.turn, ht]
  · have pa : |p x| = p x := abs_of_pos pos
    have evp : ∀ᶠ t in 𝓝 x, 0 < p t := continuousAt_const.eventually_lt cp pos
    rcases lt_or_gt_of_ne pw with lt | gt
    · have q : (w x / √|p x|) ^ 2 < 1 := by rw [cs, pa, div_lt_one pos]; exact lt
      have b := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp q)
      refine (contDiffAt_const.add
        ((Real.contDiffAt_arcsin b.1.ne' b.2.ne).comp x hc) : ContDiffAt ℝ 2 (fun y => π / 2 + _) x)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [evp, (cw.pow 2).eventually_lt cp lt] with t h1 h2
      simp only [SpacetimeGravity.turn, not_lt.mpr h1.le, ite_false]; exact ite_eq_left h2
    · have big : 1 < (w x / √|p x|) ^ 2 := by rw [cs, pa, one_lt_div pos]; exact gt
      have evw : ∀ᶠ t in 𝓝 x, p t < w t ^ 2 := cp.eventually_lt (cw.pow 2) gt
      have w0 : w x ≠ 0 := fun h => by rw [h] at gt; simp at gt; linarith
      rcases lt_or_gt_of_ne w0 with wn | wp
      · have q : 1 < -(w x / √|p x|) := by
          have : w x / √|p x| < 0 := div_neg_of_neg_of_pos wn r0
          nlinarith
        refine ((Real.contDiffAt_arcosh q).comp x hc.neg).neg.congr_of_eventuallyEq ?_
        filter_upwards [evp, evw, cw.eventually_lt continuousAt_const wn] with t h1 h2 h3
        simp [SpacetimeGravity.turn, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le]
      · have q : 1 < w x / √|p x| := by
          have : 0 < w x / √|p x| := div_pos wp r0
          nlinarith
        refine ((Real.contDiffAt_arcosh q).comp x hc).congr_of_eventuallyEq ?_
        filter_upwards [evp, evw, continuousAt_const.eventually_lt cw wp] with t h1 h2 h3
        simp [SpacetimeGravity.turn, not_lt.mpr h1.le, not_lt.mpr h2.le, h3]

set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

theorem gap_twice (x y : V) : ContDiff ℝ 2 fun q : Sym2 V → ℝ => SpacetimeGravity.gap q x y := by
  by_cases h : x = y
  · simp only [SpacetimeGravity.gap, h, ite_true]; exact contDiff_const
  · simp only [SpacetimeGravity.gap, h, ite_false]; exact contDiff_apply ℝ _ _

theorem area16_twice (g : E → V → V → ℝ) (h : ∀ x y, ContDiff ℝ 2 fun q => g q x y) (t : Finset V) :
    ContDiff ℝ 2 fun q => area16 (g q) t := by
  simp only [area16]
  exact ((ContDiff.sum fun x _ => ContDiff.sum fun y _ => (h x y).div_const 2).pow 2).sub
    (ContDiff.sum fun x _ => ContDiff.sum fun y _ => (h x y).pow 2)

/-- **Trusses with time are smooth** wherever their blocks are real. -/
theorem spacetime_smooth (B : C → Fin 5 ↪ V) : Smooth (SpacetimeGravity.trussSpacetime B) where
  area := by
    rintro ⟨t, c, a, b, hab, rfl⟩ q hq
    have p := SpacetimeGravity.tri_area_ne B q c (hq c) a b hab
    have ab : ContDiffAt ℝ 2 (fun q => |area16 (SpacetimeGravity.gap q) (tri B c a b)|) q :=
      ContDiffAt.comp q (g := fun x : ℝ => |x|) (contDiffAt_abs p)
        (area16_twice SpacetimeGravity.gap gap_twice (tri B c a b)).contDiffAt
    exact (ab.sqrt (abs_pos.mpr p).ne').div_const 4
  missing := by
    intro h q hq
    have p : area16 (SpacetimeGravity.gap q) h.1 ≠ 0 := by
      obtain ⟨t, c, a, b, hab, rfl⟩ := h
      exact SpacetimeGravity.tri_area_ne B q c (hq c) a b hab
    have ca := (area16_twice _ gap_twice h.1).continuous.continuousAt (x := q)
    have w : (fun r => SpacetimeGravity.whole r h.1) =ᶠ[𝓝 q] fun _ => SpacetimeGravity.whole q h.1 := by
      rcases lt_or_gt_of_ne p with n | n
      · filter_upwards [ca.eventually_lt continuousAt_const n] with r hr
        simp only [SpacetimeGravity.whole, hr, n, ite_true]
      · filter_upwards [continuousAt_const.eventually_lt ca n] with r hr
        simp only [SpacetimeGravity.whole, not_lt.mpr hr.le, not_lt.mpr n.le, ite_false]
    refine (contDiffAt_const.congr_of_eventuallyEq w).sub (ContDiffAt.div_const ?_ 2)
    refine ContDiffAt.sum fun c _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
    by_cases e : a ≠ b ∧ tri B c a b = h.1
    · simp only [ite_eq_left e]
      have W := fun a b => wall_twice (fun q : Sym2 V → ℝ => SpacetimeGravity.block B q c)
        (fun _ _ => gap_twice _ _) a b
      exact turn_twice _ _ q ((W a a).mul (W b b)).contDiffAt (W a b).contDiffAt
        (mul_ne_zero ((hq c).walls a) ((hq c).walls b)) ((hq c).angles a b e.1)
    · simp only [ite_eq_right e]; exact contDiffAt_const

theorem sq_twice (x y : V) : ContDiff ℝ 2 fun q : Sym2 V → ℝ => FullGravity.sq q x y := by
  by_cases h : x = y
  · simp only [FullGravity.sq, h, ite_true]; exact contDiff_const
  · simp only [FullGravity.sq, h, ite_false]; exact (contDiff_apply ℝ _ _).pow 2

/-- **Trusses with ordinary angles are smooth** wherever their blocks are real. -/
theorem euclidean_smooth (B : C → Fin 5 ↪ V) : Smooth (trussGravity B) where
  area := by
    rintro ⟨t, c, a, b, hab, rfl⟩ q hq
    exact ((area16_twice _ sq_twice _).contDiffAt.sqrt (tri_area_pos B q c (hq.2 c) a b hab).ne').div_const 4
  missing := by
    intro h q hq
    refine contDiffAt_const.sub (ContDiffAt.div_const ?_ 2)
    refine ContDiffAt.sum fun c _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
    by_cases e : a ≠ b ∧ tri B c a b = h.1
    · simp only [ite_eq_left e]
      have W := fun a b => wall_twice (fun q : Sym2 V → ℝ => block B q c) (fun _ _ => sq_twice _ _) a b
      have pr := mul_pos_of_neg_of_neg ((hq.2 c).walls a) ((hq.2 c).walls b)
      have bd := angle_bounds _ (hq.2 c) a b e.1
      exact (Real.contDiffAt_arccos bd.1.ne' bd.2.ne).comp q ((W a b).contDiffAt.div
        (((W a a).mul (W b b)).contDiffAt.sqrt pr.ne') (Real.sqrt_pos.mpr pr).ne')
    · simp only [ite_eq_right e]; exact contDiffAt_const

/-- **Gravity with time in it is linear near a flat truss.** -/
theorem near_flat_law_in_time (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (hq : q ∈ SpacetimeGravity.Real31 B)
    (flat : ∀ h : Hinge B, SpacetimeGravity.missing B q h.1 = 0) (path : ℝ → Sym2 V → ℝ) (v : Sym2 V → ℝ)
    (start : path 0 = q) (move : HasDerivAt path v 0) (k : Sym2 V) :
    HasDerivAt (fun t => left (SpacetimeGravity.trussSpacetime B) k (path t))
      (∑ l, linear (SpacetimeGravity.trussSpacetime B) q k l * v l) 0 :=
  near_flat_law _ (spacetime_smooth B) q hq flat path v start move k

/-- **Gravity on blocks with ordinary angles is linear near a flat truss.** -/
theorem near_flat_law_euclidean (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (hq : q ∈ Real4 B)
    (flat : ∀ h : Hinge B, missing B q h.1 = 0) (path : ℝ → Sym2 V → ℝ) (v : Sym2 V → ℝ) (start : path 0 = q)
    (move : HasDerivAt path v 0) (k : Sym2 V) :
    HasDerivAt (fun t => left (trussGravity B) k (path t)) (∑ l, linear (trussGravity B) q k l * v l) 0 :=
  near_flat_law _ (euclidean_smooth B) q hq flat path v start move k
end Smoothness

/-! ### Going once round a triangle -/
section Plane
open FullGravity

/-- Turns depend only on shape, not on size. -/
theorem turn_scale (c p w : ℝ) (hc : 0 < c) :
    SpacetimeGravity.turn (c ^ 2 * p) (c * w) = SpacetimeGravity.turn p w := by
  have c2 : 0 < c ^ 2 := by positivity
  have e : c * w / √|c ^ 2 * p| = w / √|p| := by
    rw [abs_mul, abs_of_pos c2, Real.sqrt_mul c2.le, Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']
  have h1 : c ^ 2 * p < 0 ↔ p < 0 := by rw [mul_neg_iff]; simp [c2, c2.not_gt]
  have h2 : (c * w) ^ 2 < c ^ 2 * p ↔ w ^ 2 < p := by rw [mul_pow, mul_lt_mul_iff_right₀ c2]
  have h3 : 0 < c * w ↔ 0 < w := by rw [mul_pos_iff_of_pos_left hc]
  simp only [SpacetimeGravity.turn, h1, h2, h3, e]

/-- The flat geometry of a plane: p(x,y)·q(x',y') for the form A, D, F. -/
def dot2 (A D F : ℝ) (p q : ℝ × ℝ) : ℝ := A * p.1 * q.1 + D * (p.1 * q.2 + p.2 * q.1) + F * p.2 * q.2

/-- The signed area between two directions. -/
def cross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

/-- **Once round in a plane with time: the boosts cancel.** -/
theorem round_boosts (n : ℕ) (A D F : ℝ) (hA : A ≠ 0) (hd : A * F - D ^ 2 < 0) (z : ZMod (n + 1) → ℝ × ℝ)
    (long : ∀ i, dot2 A D F (z i) (z i) ≠ 0) (way : ∀ i, 0 < cross (z i) (z (i + 1))) :
    ∑ i, SpacetimeGravity.turn (dot2 A D F (z i) (z i) * dot2 A D F (z (i + 1)) (z (i + 1)))
      (-dot2 A D F (z i) (z (i + 1))) = 0 := by
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = D ^ 2 - A * F :=
    ⟨√(D ^ 2 - A * F), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  let u : ℝ × ℝ → ℝ := fun p => (A * p.1 + D * p.2 - r * p.2) / A
  let v : ℝ × ℝ → ℝ := fun p => A * p.1 + D * p.2 + r * p.2
  have uv : ∀ p q, (u p * v q + u q * v p) / 2 = dot2 A D F p q := fun p q => by
    simp only [u, v, dot2]; field_simp; linear_combination (-2 * p.2 * q.2) * hr
  have uu : ∀ p, u p * v p = dot2 A D F p p := fun p => by rw [← uv]; ring
  have cr : ∀ p q, u p * v q - u q * v p = 2 * r * cross p q := fun p q => by
    simp only [u, v, cross]; field_simp; ring
  have hu : ∀ i, u (z i) ≠ 0 := fun i h => long i (by rw [← uu, h, zero_mul])
  have hv : ∀ i, v (z i) ≠ 0 := fun i h => long i (by rw [← uu, h, mul_zero])
  have one : ∀ i, SpacetimeGravity.turn (dot2 A D F (z i) (z i) * dot2 A D F (z (i + 1)) (z (i + 1)))
      (-dot2 A D F (z i) (z (i + 1)))
        = log |u (z (i + 1)) / v (z (i + 1))| / 2 - log |u (z i) / v (z i)| / 2 := fun i => by
    have b := SpacetimeGravity.boost_is_difference (u (z i)) (v (z i)) (-u (z (i + 1))) (-v (z (i + 1)))
      (hu i) (hv i) (neg_ne_zero.mpr (hu _)) (neg_ne_zero.mpr (hv _)) (by
        have := cr (z i) (z (i + 1)); nlinarith [mul_pos r0 (way i)])
    rw [neg_div_neg_eq] at b
    rw [← b, ← uu, ← uu, ← uv]
    congr 1 <;> ring
  rw [Finset.sum_congr rfl fun i _ => one i, Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod (n + 1))) fun i => log |u (z i) / v (z i)| / 2

/-- **Once round in a plane without time: a whole number of half turns.** -/
theorem round_angles (n : ℕ) (A D F : ℝ) (hA : A ≠ 0) (hd : 0 < A * F - D ^ 2) (z : ZMod (n + 1) → ℝ × ℝ)
    (long : ∀ i, dot2 A D F (z i) (z i) ≠ 0) (way : ∀ i, 0 < cross (z i) (z (i + 1))) :
    ∃ m : ℤ, ∑ i, SpacetimeGravity.turn (dot2 A D F (z i) (z i) * dot2 A D F (z (i + 1)) (z (i + 1)))
      (-dot2 A D F (z i) (z (i + 1))) = m * π := by
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = A * F - D ^ 2 :=
    ⟨√(A * F - D ^ 2), Real.sqrt_pos.mpr hd, Real.sq_sqrt hd.le⟩
  let c : ℝ × ℝ → ℂ := fun p => ⟨A * p.1 + D * p.2, r * p.2⟩
  have norm : ∀ p, (c p) * (starRingEnd ℂ) (c p) = ((A * dot2 A D F p p : ℝ) : ℂ) := fun p => by
    apply Complex.ext
    · simp only [c, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, dot2]
      linear_combination p.2 ^ 2 * hr
    · simp only [c, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]; ring
  have c0 : ∀ i, c (z i) ≠ 0 := fun i h => by
    have := norm (z i)
    rw [h, zero_mul] at this
    exact mul_ne_zero hA (long i) (by exact_mod_cast this.symm)
  have cc0 : ∀ i, (starRingEnd ℂ) (c (z i)) ≠ 0 := fun i => (map_ne_zero _).mpr (c0 i)
  -- twice the turn is the difference of the directions `c / conj c`
  have one : ∀ i, Complex.exp ((2 * SpacetimeGravity.turn (dot2 A D F (z i) (z i) *
      dot2 A D F (z (i + 1)) (z (i + 1))) (-dot2 A D F (z i) (z (i + 1))) : ℝ) * Complex.I)
      = (c (z (i + 1)) / (starRingEnd ℂ) (c (z (i + 1)))) / (c (z i) / (starRingEnd ℂ) (c (z i))) := fun i => by
    set p := z i with hp
    set q := z (i + 1) with hq
    set P := dot2 A D F p p * dot2 A D F q q with hP
    set b := dot2 A D F p q with hb
    have gap : P - b ^ 2 = (r * cross p q) ^ 2 := by
      simp only [hP, hb, dot2, cross]; rw [mul_pow, hr]; ring
    have way' : 0 < r * cross p q := mul_pos r0 (way i)
    have P0 : 0 < P := by nlinarith [sq_nonneg b, pow_pos way' 2]
    have lt : (-b) ^ 2 < P := by rw [neg_sq]; nlinarith [pow_pos way' 2]
    have s0 : 0 < √P := Real.sqrt_pos.mpr P0
    have ss : √P ^ 2 = P := Real.sq_sqrt P0.le
    have t : SpacetimeGravity.turn P (-b) = arccos (b / √P) := by
      rw [SpacetimeGravity.turn, ite_eq_right (not_lt.mpr P0.le), ite_eq_left lt, abs_of_pos P0, neg_div,
        Real.arcsin_neg, Real.arccos]; ring
    have bd : (b / √P) ^ 2 < 1 := by rw [div_pow, ss, div_lt_one P0]; simpa using lt
    have bd' := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp bd)
    have co : cos (arccos (b / √P)) = b / √P := Real.cos_arccos bd'.1.le bd'.2.le
    have si : sin (arccos (b / √P)) = r * cross p q / √P := by
      rw [Real.sin_arccos]
      have : 1 - (b / √P) ^ 2 = (r * cross p q / √P) ^ 2 := by
        rw [div_pow, div_pow, ss, ← gap]; field_simp
      rw [this, Real.sqrt_sq (div_pos way' s0).le]
    have ex : Complex.exp ((2 * SpacetimeGravity.turn P (-b) : ℝ) * Complex.I)
        = (((b : ℝ) : ℂ) + ((r * cross p q : ℝ) : ℂ) * Complex.I) ^ 2 / ((P : ℝ) : ℂ) := by
      have : ((2 * SpacetimeGravity.turn P (-b) : ℝ) : ℂ) * Complex.I
          = (2 : ℕ) * ((SpacetimeGravity.turn P (-b) : ℝ) * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_natCast_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, t, co, si]
      have : ((√P : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
      have sP : ((P : ℝ) : ℂ) = ((√P : ℝ) : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, ss]
      rw [sP]
      push_cast; field_simp
    have mix : c q * (starRingEnd ℂ) (c p) = ((A : ℝ) : ℂ) * (((b : ℝ) : ℂ) + ((r * cross p q : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp only [c, hb, dot2, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        linear_combination p.2 * q.2 * hr
      · simp only [c, hb, dot2, cross, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
    have A0 : ((A : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA
    have P0' : ((P : ℝ) : ℂ) ≠ 0 := by exact_mod_cast P0.ne'
    have h1 := norm p
    have h2 := norm q
    have cp := c0 i; have cq := c0 (i + 1); have cp' := cc0 i; have cq' := cc0 (i + 1)
    rw [← hp] at cp cp'
    rw [← hq] at cq cq'
    rw [ex, div_div_div_eq, div_eq_div_iff P0' (mul_ne_zero cq' cp)]
    have e : ((A : ℝ) : ℂ) ^ 2 * ((P : ℝ) : ℂ)
        = (c p * (starRingEnd ℂ) (c p)) * (c q * (starRingEnd ℂ) (c q)) := by
      rw [h1, h2, hP]; push_cast; ring
    refine mul_left_cancel₀ (pow_ne_zero 2 A0) ?_
    calc ((A : ℝ) : ℂ) ^ 2 * ((((b : ℝ) : ℂ) + ((r * cross p q : ℝ) : ℂ) * Complex.I) ^ 2 *
          ((starRingEnd ℂ) (c q) * c p))
        = (((A : ℝ) : ℂ) * (((b : ℝ) : ℂ) + ((r * cross p q : ℝ) : ℂ) * Complex.I)) ^ 2 *
          ((starRingEnd ℂ) (c q) * c p) := by ring
      _ = c q * (starRingEnd ℂ) (c p) * (((A : ℝ) : ℂ) ^ 2 * ((P : ℝ) : ℂ)) := by rw [← mix, e]; ring
      _ = _ := by ring
  have all : Complex.exp ((2 * ∑ i, SpacetimeGravity.turn (dot2 A D F (z i) (z i) *
      dot2 A D F (z (i + 1)) (z (i + 1))) (-dot2 A D F (z i) (z (i + 1))) : ℝ) * Complex.I) = 1 := by
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, Finset.prod_congr rfl fun i _ => one i,
      Finset.prod_div_distrib, div_eq_one_iff_eq
        (Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (c0 i) (cc0 i))]
    exact Equiv.prod_comp (Equiv.addRight (1 : ZMod (n + 1))) fun i => c (z i) / (starRingEnd ℂ) (c (z i))
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp all
  refine ⟨m, ?_⟩
  have h := congrArg Complex.im hm
  simp at h
  linarith
end Plane

section Corners
open FullGravity

/-- The volume spanned by four arrows. -/
def vol (a b c d : Fin 4 → ℝ) : ℝ := Matrix.det !![a 0, a 1, a 2, a 3; b 0, b 1, b 2, b 3; c 0, c 1, c 2, c 3; d 0, d 1, d 2, d 3]

/-- The direction across a, b and c, as a rule that gives the volume with one more arrow. -/
def across (a b c : Fin 4 → ℝ) (i : Fin 4) : ℝ := vol a b c (Pi.single i 1)

/-- The flat form on directions. -/
noncomputable def co (w : Fin 4 → ℝ) (m n : Fin 4 → ℝ) : ℝ := ∑ i, (w i)⁻¹ * m i * n i

theorem vol_across (a b c d : Fin 4 → ℝ) : vol a b c d = ∑ i, across a b c i * d i := by
  simp [vol, across, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem vol_swap (a b c d : Fin 4 → ℝ) : vol a b c d = -vol a b d c := by
  simp [vol, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem vol_flat (a b c : Fin 4 → ℝ) : vol a b c a = 0 ∧ vol a b c b = 0 ∧ vol a b c c = 0 ∧ vol a b c 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [vol, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] <;> ring

/-- Seen along a triangle, space is a plane: every direction across is a mixture of two. -/
theorem across_mix (e f a b c : Fin 4 → ℝ) (i : Fin 4) :
    vol e f a b * across e f c i = vol e f c b * across e f a i + vol e f a c * across e f b i := by
  simp only [across, vol]
  fin_cases i <;> simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] <;> ring

/-- Four arrows that span space reach every point. -/
theorem reach (a b c d : Fin 4 → ℝ) (h : vol a b c d ≠ 0) (z : Fin 4 → ℝ) :
    ∃ y : Fin 4 → ℝ, ∀ i, y 0 * a i + y 1 * b i + y 2 * c i + y 3 * d i = z i := by
  set M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![a 0, a 1, a 2, a 3; b 0, b 1, b 2, b 3; c 0, c 1, c 2, c 3; d 0, d 1, d 2, d 3] with hM
  have u : IsUnit M.transpose.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr h
  refine ⟨M.transpose⁻¹.mulVec z, fun i => ?_⟩
  have e : M.transpose.mulVec (M.transpose⁻¹.mulVec z) = z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ u, Matrix.one_mulVec]
  have := congrFun e i
  rw [← this]
  generalize M.transpose⁻¹.mulVec z = y
  fin_cases i <;> simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- One column of a flat block's walls, from the arrow that points straight away from a wall. -/
theorem wall_column (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (s : Fin 5 → Fin 5 → ℝ) (P : Fin 5 → Fin 4 → ℝ)
    (hs : ∀ a b, s a b = ∑ i, w i * (P a i - P b i) ^ 2) (b : Fin 5) (m : Fin 4 → ℝ)
    (one : ∀ a, ∑ i, m i * P a i = if a = b then 1 else 0) (y : Fin 5 → ℝ) (y0 : ∑ a, y a = 0)
    (ym : ∀ i, ∑ a, y a * P a i = (w i)⁻¹ * m i) (a : Fin 5) : wall s a b = (table s).det * y a := by
  let Y : Fin 6 → ℝ := Fin.cons ((∑ k, y k * ∑ i, w i * P k i ^ 2) / 2) y
  have e : (table s).mulVec Y = Pi.single b.succ 1 := by
    funext j
    refine Fin.cases ?_ (fun c => ?_) j
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 5), table, Y, y0, (Fin.succ_ne_zero b).symm]
    · have l : ∑ k, -s c k / 2 * y k = (∑ i, m i * P c i) - (∑ k, y k * ∑ i, w i * P k i ^ 2) / 2 := by
        have x : ∀ k, -s c k / 2 * y k = -(∑ i, w i * P c i ^ 2) / 2 * y k + ∑ i, w i * P c i * (y k * P k i)
            - (y k * ∑ i, w i * P k i ^ 2) / 2 := fun k => by
          rw [hs]; simp only [Fin.sum_univ_four]; ring
        rw [Finset.sum_congr rfl fun k _ => x k, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          y0, mul_zero, zero_add, Finset.sum_comm, ← Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ym]; have := hw i; field_simp
      have r : (table s).mulVec Y c.succ = Y 0 + ∑ k, -s c k / 2 * y k := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 5), table, Y]
      rw [r, l, one]
      simp [Y, Pi.single_apply]
  have h := congrArg (fun v => (table s).adjugate.mulVec v a.succ) e
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_single_one] at h
  simpa [wall, Y, Matrix.col] using h.symm

/-- Five different corners of a block. -/
structure Spots (o x y a b : Fin 5) : Prop where
  ox : o ≠ x
  oy : o ≠ y
  xy : x ≠ y
  ao : a ≠ o
  ax : a ≠ x
  ay : a ≠ y
  bo : b ≠ o
  bx : b ≠ x
  bY : b ≠ y
  ab : a ≠ b

theorem five_places : ∀ o x y a b : Fin 5, o ≠ x → o ≠ y → x ≠ y → a ≠ o → a ≠ x → a ≠ y → b ≠ o → b ≠ x → b ≠ y →
    a ≠ b → (Finset.univ : Finset (Fin 5)) = {o, x, y, a, b} := by decide

theorem Spots.all {o x y a b : Fin 5} (s : Spots o x y a b) : (Finset.univ : Finset (Fin 5)) = {o, x, y, a, b} :=
  five_places o x y a b s.ox s.oy s.xy s.ao s.ax s.ay s.bo s.bx s.bY s.ab

theorem Spots.sum {o x y a b : Fin 5} (s : Spots o x y a b) (f : Fin 5 → ℝ) :
    ∑ k, f k = f o + f x + f y + f a + f b := by
  rw [s.all, Finset.sum_insert (by simp [s.ox, s.oy, s.ao.symm, s.bo.symm]),
    Finset.sum_insert (by simp [s.xy, s.ax.symm, s.bx.symm]), Finset.sum_insert (by simp [s.ay.symm, s.bY.symm]),
    Finset.sum_insert (by simp [s.ab]), Finset.sum_singleton]; ring

/-- The direction that picks out corner b and no other. -/
theorem unit_direction {o x y a b : Fin 5} (s : Spots o x y a b) (P : Fin 5 → Fin 4 → ℝ) (at0 : P o = 0) (D : ℝ)
    (full : D ≠ 0) (hD : vol (P x) (P y) (P a) (P b) = D) (k : Fin 5) :
    ∑ i, (D⁻¹ * across (P x) (P y) (P a) i) * P k i = if k = b then 1 else 0 := by
  have f := vol_flat (P x) (P y) (P a)
  have := Finset.mem_univ k
  rw [s.all] at this
  simp only [mul_assoc, ← Finset.mul_sum, ← vol_across]
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h | h | h <;> rw [h]
  · rw [at0, f.2.2.2]; simp [s.bo.symm]
  · rw [f.1]; simp [s.bx.symm]
  · rw [f.2.1]; simp [s.bY.symm]
  · rw [f.2.2.1]; simp [s.ab]
  · rw [hD]; simp [full]

/-- One column of a flat block's walls. -/
theorem flat_column (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (s : Fin 5 → Fin 5 → ℝ) (P : Fin 5 → Fin 4 → ℝ)
    (hs : ∀ a b, s a b = ∑ i, w i * (P a i - P b i) ^ 2) {o x y a b : Fin 5} (sp : Spots o x y a b) (at0 : P o = 0)
    (full : vol (P x) (P y) (P a) (P b) ≠ 0) (c : Fin 5) (m : Fin 4 → ℝ)
    (hm : ∀ k, ∑ i, m i * P k i = if k = c then 1 else 0) (d : Fin 5) (l : Fin 4 → ℝ)
    (hl : ∀ k, ∑ i, l i * P k i = if k = d then 1 else 0) : wall s d c = (table s).det * co w m l := by
  obtain ⟨y', hy'⟩ := reach _ _ _ _ full fun i => (w i)⁻¹ * m i
  let Y : Fin 5 → ℝ := fun k => if k = x then y' 0 else if k = y then y' 1 else if k = a then y' 2 else
    if k = b then y' 3 else -(y' 0 + y' 1 + y' 2 + y' 3)
  have vx : Y x = y' 0 := by simp [Y]
  have vy : Y y = y' 1 := by simp [Y, sp.xy.symm]
  have va : Y a = y' 2 := by simp [Y, sp.ax, sp.ay]
  have vb : Y b = y' 3 := by simp [Y, sp.bx, sp.bY, sp.ab.symm]
  have vo : Y o = -(y' 0 + y' 1 + y' 2 + y' 3) := by simp [Y, sp.ox, sp.oy, sp.ao.symm, sp.bo.symm]
  clear_value Y
  have Y0 : ∑ k, Y k = 0 := by rw [sp.sum, vx, vy, va, vb, vo]; ring
  have Ym : ∀ i, ∑ k, Y k * P k i = (w i)⁻¹ * m i := fun i => by
    rw [← hy' i, sp.sum, vx, vy, va, vb, at0]; simp
  rw [wall_column w hw s P hs c m hm Y Y0 Ym]
  have pick : Y d = ∑ i, l i * ((w i)⁻¹ * m i) := by
    simp only [← Ym, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ i, l i * (Y k * P k i) = Y k * if k = d then 1 else 0 := fun k => by
      rw [← hl k, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp [this]
  rw [pick]
  refine congrArg _ ?_
  simp only [co]; exact Finset.sum_congr rfl fun i _ => by ring

theorem co_scale (w m n : Fin 4 → ℝ) (r q : ℝ) :
    co w (fun i => r * m i) (fun i => q * n i) = r * (q * co w m n) := by
  simp only [co, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- Sizes drop out of a turn. -/
theorem sizes_out (τ D α β γ a b d : ℝ) (hτ : 0 < τ) (hD : D ≠ 0) (ha : a = τ * (-D⁻¹ * (-D⁻¹ * β)))
    (hb : b = τ * (D⁻¹ * (D⁻¹ * α))) (hd : d = τ * (-D⁻¹ * (D⁻¹ * γ))) :
    a * D ^ 2 = τ * β ∧ b * D ^ 2 = τ * α ∧ d * D ^ 2 = -(τ * γ) ∧
      SpacetimeGravity.turn (a * b) d = SpacetimeGravity.turn (α * β) (-γ) := by
  subst ha hb hd
  refine ⟨by field_simp, by field_simp, by field_simp, ?_⟩
  rw [← turn_scale (τ * D⁻¹ ^ 2) (α * β) (-γ) (by positivity)]
  exact congrArg₂ _ (by ring) (by ring)

theorem table_size (s : Fin 5 → Fin 5 → ℝ) (real : SpacetimeGravity.Solid s) :
    ∃ τ : ℝ, 0 < τ ∧ room s = -τ ∧ (table s).det = τ := by
  have v : room s < 0 := real.volume
  exact ⟨-room s, by linarith, by ring, by rw [room_eq, neg_neg]⟩

/-- **The turn inside a flat block.** Around the triangle o, x, y, from corner a to corner b, it is the turn between
    the two directions across. -/
theorem flat_angle (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (s : Fin 5 → Fin 5 → ℝ) (P : Fin 5 → Fin 4 → ℝ)
    (hs : ∀ a b, s a b = ∑ i, w i * (P a i - P b i) ^ 2) (real : SpacetimeGravity.Solid s) {o x y a b : Fin 5}
    (sp : Spots o x y a b) (at0 : P o = 0) (D : ℝ) (full : D ≠ 0) (hD : vol (P x) (P y) (P a) (P b) = D) :
    let ma := across (P x) (P y) (P a)
    let mb := across (P x) (P y) (P b)
    ∃ τ : ℝ, 0 < τ ∧ room s = -τ ∧
    wall s a a * D ^ 2 = τ * co w mb mb ∧ wall s b b * D ^ 2 = τ * co w ma ma ∧ wall s a b * D ^ 2 = -(τ * co w ma mb) ∧
    SpacetimeGravity.angle s a b = SpacetimeGravity.turn (co w ma ma * co w mb mb) (-co w ma mb) := by
  obtain ⟨τ, T, rt, dt⟩ := table_size s real
  intro ma mb
  have oneb := unit_direction sp P at0 D full hD
  have sp' : Spots o x y b a := ⟨sp.ox, sp.oy, sp.xy, sp.bo, sp.bx, sp.bY, sp.ao, sp.ax, sp.ay, sp.ab.symm⟩
  have onea := unit_direction sp' P at0 (-D) (neg_ne_zero.mpr full) (by rw [vol_swap, hD])
  simp only [inv_neg] at onea
  have col := flat_column w hw s P hs sp at0 (by rw [hD]; exact full)
  have aa := col a _ onea a _ onea
  have bb := col b _ oneb b _ oneb
  have ab := col b _ oneb a _ onea
  rw [co_scale] at aa bb ab
  unfold SpacetimeGravity.angle
  rw [dt] at aa bb ab
  exact ⟨τ, T, rt, sizes_out τ D _ _ _ _ _ _ T full aa bb (by rw [ab]; ring)⟩
end Corners

/-! ### Moving nodes -/
section Moving
open FullGravity
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- A truss laid out in flat space: each strut is an arrow, and inside each block the arrows close up. Only blocks have
    to close, so flat space may also be rolled up and then a finite truss needs no edge. -/
structure Layout (B : C → Fin 5 ↪ V) where
  arrow : V → V → Fin 4 → ℝ
  back : ∀ x y, arrow y x = -arrow x y
  closes : ∀ c a b d, arrow (B c a) (B c b) + arrow (B c b) (B c d) = arrow (B c a) (B c d)

variable {B : C → Fin 5 ↪ V}

/-- Strut numbers of a layout: the squared lengths of its arrows, where direction i has weight w i (minus for time). -/
def Layout.struts (L : Layout B) (w : Fin 4 → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => ∑ i, w i * L.arrow x y i ^ 2, fun x y => by simp [L.back x y]⟩

/-- Every node x moves by ξ x. -/
def Layout.move (L : Layout B) (ξ : V → Fin 4 → ℝ) : Layout B where
  arrow x y := L.arrow x y + ξ y - ξ x
  back x y := by rw [L.back x y]; abel
  closes c a b d := by rw [← L.closes c a b d]; abel

theorem Layout.move_zero (L : Layout B) : L.move 0 = L := by
  cases L; simp [Layout.move]

theorem Layout.self (L : Layout B) (x : V) : L.arrow x x = 0 := self_eq_neg.mp (L.back x x)

/-- The blocks around a triangle form one closed ring: walk from corner to corner round the triangle o, x, y, one
    block per step, and come back after meeting each block that holds the triangle once. This says that the truss has
    no edge there. -/
structure Ring (B : C → Fin 5 ↪ V) (t : Finset V) where
  n : ℕ
  cell : ZMod (n + 1) → C
  rim : ZMod (n + 1) → V
  o : V
  x : V
  y : V
  apart : o ≠ x ∧ o ≠ y ∧ x ≠ y
  corners : t = {o, x, y}
  from_ : ZMod (n + 1) → Fin 5
  to_ : ZMod (n + 1) → Fin 5
  differ : ∀ i, from_ i ≠ to_ i
  at_from : ∀ i, B (cell i) (from_ i) = rim i
  at_to : ∀ i, B (cell i) (to_ i) = rim (i + 1)
  holds : ∀ i, tri B (cell i) (from_ i) (to_ i) = t
  once : Function.Injective cell
  all : ∀ c a b, a ≠ b → tri B c a b = t → ∃ i, cell i = c

/-- The volume of the i-th block of a ring, with a sign for the way it turns. -/
def Ring.size {t : Finset V} (r : Ring B t) (L : Layout B) (i : ZMod (r.n + 1)) : ℝ :=
  vol (L.arrow r.o r.x) (L.arrow r.o r.y) (L.arrow r.o (r.rim i)) (L.arrow r.o (r.rim (i + 1)))

/-- All blocks of the ring turn the same way, so they lie side by side and do not fold back. -/
def Ring.Onward {t : Finset V} (r : Ring B t) (L : Layout B) : Prop := ∀ i j, 0 < r.size L i * r.size L j

theorem same_triangle : ∀ a b c d : Fin 5, c ≠ d →
    ((a ≠ b ∧ (Finset.univ \ {a, b} : Finset (Fin 5)) = Finset.univ \ {c, d}) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  decide

theorem angle_symm (q : Sym2 V → ℝ) (c : C) (a b : Fin 5) :
    SpacetimeGravity.angle (SpacetimeGravity.block B q c) a b
      = SpacetimeGravity.angle (SpacetimeGravity.block B q c) b a := by
  simp only [SpacetimeGravity.angle]
  rw [wall_symm _ (SpacetimeGravity.block_symm B q c) a b, mul_comm]

/-- What is missing around a triangle, counted round its ring. -/
theorem missing_round {t : Finset V} (r : Ring B t) (q : Sym2 V → ℝ) :
    SpacetimeGravity.missing B q t = SpacetimeGravity.whole q t -
      ∑ i, SpacetimeGravity.angle (SpacetimeGravity.block B q (r.cell i)) (r.from_ i) (r.to_ i) := by
  have cellsum : ∀ i, (∑ a, ∑ b, if a ≠ b ∧ tri B (r.cell i) a b = t then
      SpacetimeGravity.angle (SpacetimeGravity.block B q (r.cell i)) a b else 0)
      = 2 * SpacetimeGravity.angle (SpacetimeGravity.block B q (r.cell i)) (r.from_ i) (r.to_ i) := fun i => by
    have e : ∀ a b, (a ≠ b ∧ tri B (r.cell i) a b = t) ↔
        (a = r.from_ i ∧ b = r.to_ i) ∨ (a = r.to_ i ∧ b = r.from_ i) := fun a b => by
      have h : tri B (r.cell i) a b = t ↔ tri B (r.cell i) a b = tri B (r.cell i) (r.from_ i) (r.to_ i) := by
        rw [r.holds i]
      rw [← same_triangle a b _ _ (r.differ i), h, tri, tri, Finset.map_inj]
    have s : ∀ a b, (if a ≠ b ∧ tri B (r.cell i) a b = t then
        SpacetimeGravity.angle (SpacetimeGravity.block B q (r.cell i)) a b else 0)
        = (if a = r.from_ i then if b = r.to_ i then
            SpacetimeGravity.angle (SpacetimeGravity.block B q (r.cell i)) a b else 0 else 0)
          + (if a = r.to_ i then if b = r.from_ i then
            SpacetimeGravity.angle (SpacetimeGravity.block B q (r.cell i)) a b else 0 else 0) := fun a b => by
      have d := r.differ i
      simp only [e]
      by_cases h1 : a = r.from_ i
      · have : a ≠ r.to_ i := fun h => d (h1.symm.trans h)
        simp [h1, d]
      · simp [h1, ite_and]
    simp only [s, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [angle_symm q (r.cell i) (r.to_ i)]; ring
  have tot : (∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = t then
      SpacetimeGravity.angle (SpacetimeGravity.block B q c) a b else 0)
      = ∑ i, 2 * SpacetimeGravity.angle (SpacetimeGravity.block B q (r.cell i)) (r.from_ i) (r.to_ i) := by
    refine (Fintype.sum_of_injective r.cell r.once _ _ (fun c hc => ?_) fun i => (cellsum i).symm).symm
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ite_eq_right fun h => hc ?_
    exact r.all c a b h.1 h.2
  rw [SpacetimeGravity.missing, tot, ← Finset.mul_sum]; ring

theorem layout_block (L : Layout B) (w : Fin 4 → ℝ) (c : C) (o : Fin 5) (a b : Fin 5) :
    SpacetimeGravity.block B (L.struts w) c a b
      = ∑ i, w i * (L.arrow (B c o) (B c a) i - L.arrow (B c o) (B c b) i) ^ 2 := by
  have e : ∀ i, L.arrow (B c o) (B c a) i - L.arrow (B c o) (B c b) i = -L.arrow (B c a) (B c b) i := fun i => by
    rw [← L.closes c o a b]; simp
  simp only [e, neg_sq, SpacetimeGravity.block, SpacetimeGravity.gap]
  by_cases h : B c a = B c b
  · simp [h, L.self]
  · simp [h, Layout.struts]

/-- The corners of a ring, as seen from one of its blocks. -/
theorem ring_angle {t : Finset V} (r : Ring B t) (L : Layout B) (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0)
    (real : L.struts w ∈ SpacetimeGravity.Real31 B) (on : r.Onward L) (i : ZMod (r.n + 1)) :
    let m := fun j => across (L.arrow r.o r.x) (L.arrow r.o r.y) (L.arrow r.o (r.rim j))
    co w (m i) (m i) ≠ 0 ∧ co w (m i) (m (i + 1)) ^ 2 ≠ co w (m i) (m i) * co w (m (i + 1)) (m (i + 1)) ∧
    (0 < area16 (SpacetimeGravity.gap (L.struts w)) t →
      co w (m i) (m i) * co w (m (i + 1)) (m (i + 1)) < co w (m i) (m (i + 1)) ^ 2) ∧
    SpacetimeGravity.angle (SpacetimeGravity.block B (L.struts w) (r.cell i)) (r.from_ i) (r.to_ i)
      = SpacetimeGravity.turn (co w (m i) (m i) * co w (m (i + 1)) (m (i + 1))) (-co w (m i) (m (i + 1))) := by
  intro m
  have inside : ∀ v ∈ t, ∃ k, B (r.cell i) k = v ∧ k ≠ r.from_ i ∧ k ≠ r.to_ i := fun v hv => by
    rw [← r.holds i, tri, Finset.mem_map] at hv
    obtain ⟨k, hk, e⟩ := hv
    simp at hk
    exact ⟨k, e, hk.1, hk.2⟩
  have mem : ∀ v, v ∈ t ↔ v = r.o ∨ v = r.x ∨ v = r.y := fun v =>
    (Finset.ext_iff.mp r.corners v).trans (by simp)
  obtain ⟨o, ho, o1, o2⟩ := inside r.o ((mem _).mpr (by simp))
  obtain ⟨x, hx, x1, x2⟩ := inside r.x ((mem _).mpr (by simp))
  obtain ⟨y, hy, y1, y2⟩ := inside r.y ((mem _).mpr (by simp))
  have ox : o ≠ x := fun h => r.apart.1 (by rw [← ho, ← hx, h])
  have oy : o ≠ y := fun h => r.apart.2.1 (by rw [← ho, ← hy, h])
  have xy : x ≠ y := fun h => r.apart.2.2 (by rw [← hx, ← hy, h])
  have D0 : r.size L i ≠ 0 := fun h => by have := on i i; rw [h] at this; simp at this
  have f := flat_angle w hw _ (fun k => L.arrow (B (r.cell i) o) (B (r.cell i) k))
    (layout_block L w (r.cell i) o) (real (r.cell i)) (o := o) (x := x) (y := y) (a := r.from_ i) (b := r.to_ i)
    ⟨ox, oy, xy, o1.symm, x1.symm, y1.symm, o2.symm, x2.symm, y2.symm, r.differ i⟩ (L.self _) (r.size L i) D0
    (by rw [ho, hx, hy, r.at_from, r.at_to]; rfl)
  simp only [ho, hx, hy, r.at_from, r.at_to] at f
  obtain ⟨τ, T, rt, waa, wbb, wab, ang⟩ := f
  have solid := real (r.cell i)
  have tr := SpacetimeGravity.tri_room B (L.struts w) (r.cell i) solid _ _ (r.differ i)
  rw [r.holds i, rt] at tr
  have an := solid.angles _ _ (r.differ i)
  have wb := solid.walls (r.to_ i)
  refine ⟨fun h => ?_, fun h => ?_, fun pos => ?_, ang⟩
  · change co w (m i) (m i) = 0 at h
    change _ = _ * co w (m i) (m i) at wbb
    rw [h, mul_zero] at wbb
    exact mul_ne_zero wb (pow_ne_zero 2 D0) wbb
  all_goals
    change _ = _ * co w (m i) (m i) at wbb
    change _ = _ * co w (m (i + 1)) (m (i + 1)) at waa
    change _ = -(_ * co w (m i) (m (i + 1))) at wab
    generalize co w (m i) (m i) = α at *
    generalize co w (m (i + 1)) (m (i + 1)) = β at *
    generalize co w (m i) (m (i + 1)) = γ at *
    generalize r.size L i = D at *
    generalize wall (SpacetimeGravity.block B (L.struts w) (r.cell i)) (r.from_ i) (r.from_ i) = a at *
    generalize wall (SpacetimeGravity.block B (L.struts w) (r.cell i)) (r.to_ i) (r.to_ i) = b at *
    generalize wall (SpacetimeGravity.block B (L.struts w) (r.cell i)) (r.from_ i) (r.to_ i) = c at *
  · refine an (mul_right_cancel₀ (pow_ne_zero 4 D0) ?_)
    calc c ^ 2 * D ^ 4 = (c * D ^ 2) ^ 2 := by ring
      _ = (a * D ^ 2) * (b * D ^ 2) := by rw [wab, waa, wbb]; linear_combination τ ^ 2 * h
      _ = a * b * D ^ 4 := by ring
  · have D4 : 0 < D ^ 4 := by positivity
    have k : 4 * τ ^ 2 * (α * β - γ ^ 2) = -τ * area16 (SpacetimeGravity.gap (L.struts w)) t * D ^ 4 := by
      rw [← tr]
      calc 4 * τ ^ 2 * (α * β - γ ^ 2) = 4 * ((τ * β) * (τ * α) - (-(τ * γ)) ^ 2) := by ring
        _ = _ := by rw [← waa, ← wbb, ← wab]; ring
    have : 4 * τ ^ 2 * (α * β - γ ^ 2) < 0 := by rw [k]; nlinarith [mul_pos (mul_pos T pos) D4]
    nlinarith [pow_pos T 2]

/-- **In flat space what is missing is a whole number of half turns.** Around a triangle in space, where the turns are
    boosts, nothing at all is missing. Nothing is assumed about the sum of the angles. -/
theorem flat_round {t : Finset V} (r : Ring B t) (L : Layout B) (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0)
    (real : L.struts w ∈ SpacetimeGravity.Real31 B) (on : r.Onward L) :
    (∃ m : ℤ, SpacetimeGravity.missing B (L.struts w) t = m * π) ∧
      (0 < area16 (SpacetimeGravity.gap (L.struts w)) t → SpacetimeGravity.missing B (L.struts w) t = 0) := by
  set e := L.arrow r.o r.x
  set f := L.arrow r.o r.y
  let v : ZMod (r.n + 1) → Fin 4 → ℝ := fun j => L.arrow r.o (r.rim j)
  let m : ZMod (r.n + 1) → Fin 4 → ℝ := fun j => across e f (v j)
  have ra := ring_angle r L w hw real on
  set D := vol e f (v 0) (v (0 + 1)) with hD
  have D0 : D ≠ 0 := fun h => by
    have := on 0 0; change 0 < D * D at this; rw [h] at this; simp at this
  let z : ZMod (r.n + 1) → ℝ × ℝ := fun j => (vol e f (v j) (v (0 + 1)) / D, vol e f (v 0) (v j) / D)
  set A := co w (m 0) (m 0)
  set E := co w (m 0) (m (0 + 1))
  set F := co w (m (0 + 1)) (m (0 + 1))
  have mix : ∀ j i, m j i = (z j).1 * m 0 i + (z j).2 * m (0 + 1) i := fun j i => by
    have := across_mix e f (v 0) (v (0 + 1)) (v j) i
    change D * m j i = _ * m 0 i + _ * m (0 + 1) i at this
    simp only [z]; field_simp; linarith
  have form : ∀ j k, co w (m j) (m k) = dot2 A E F (z j) (z k) := fun j k => by
    have : co w (m j) (m k) = ∑ i, (w i)⁻¹ * ((z j).1 * m 0 i + (z j).2 * m (0 + 1) i) *
        ((z k).1 * m 0 i + (z k).2 * m (0 + 1) i) :=
      Finset.sum_congr rfl fun i _ => by rw [mix j, mix k]
    rw [this]
    simp only [dot2, A, E, F, co, Fin.sum_univ_four]; ring
  have cr : ∀ j k, D * cross (z j) (z k) = vol e f (v j) (v k) := fun j k => by
    have h1 : vol e f (v j) (v k) = (z j).1 * vol e f (v 0) (v k) + (z j).2 * vol e f (v (0 + 1)) (v k) := by
      simp only [vol_across e f (v j), vol_across e f (v 0), vol_across e f (v (0 + 1)), Fin.sum_univ_four]
      have := mix j; simp only [m] at this; simp only [this]; ring
    rw [h1, vol_swap e f (v (0 + 1)) (v k)]
    simp only [cross, z]; field_simp; ring
  have way : ∀ i, 0 < cross (z i) (z (i + 1)) := fun i => by
    have h := on 0 i
    change 0 < D * vol e f (v i) (v (i + 1)) at h
    rw [← cr, ← mul_assoc] at h
    exact pos_of_mul_pos_right h (mul_self_nonneg D)
  have long : ∀ i, dot2 A E F (z i) (z i) ≠ 0 := fun i => by rw [← form]; exact (ra i).1
  have A0 : A ≠ 0 := (ra 0).1
  have ds : E ^ 2 ≠ A * F := (ra 0).2.1
  have sum : ∑ i, SpacetimeGravity.angle (SpacetimeGravity.block B (L.struts w) (r.cell i)) (r.from_ i) (r.to_ i)
      = ∑ i, SpacetimeGravity.turn (dot2 A E F (z i) (z i) * dot2 A E F (z (i + 1)) (z (i + 1)))
        (-dot2 A E F (z i) (z (i + 1))) := Finset.sum_congr rfl fun i _ => by
    rw [← form, ← form, ← form]; exact (ra i).2.2.2
  rw [missing_round r, sum]
  constructor
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, SpacetimeGravity.whole (L.struts w) t = k * π := by
      rw [SpacetimeGravity.whole]; split_ifs
      · exact ⟨2, by norm_num⟩
      · exact ⟨0, by simp⟩
    rcases lt_or_gt_of_ne ds with lt | gt
    · obtain ⟨j, hj⟩ := round_angles r.n A E F A0 (by linarith) z long way
      exact ⟨k - j, by rw [hk, hj]; push_cast; ring⟩
    · rw [round_boosts r.n A E F A0 (by linarith) z long way, sub_zero]; exact ⟨k, hk⟩
  · intro pos
    have := (ra 0).2.2.1 pos
    change A * F < E ^ 2 at this
    rw [round_boosts r.n A E F A0 (by linarith) z long way, SpacetimeGravity.whole, ite_eq_right (not_lt.mpr pos.le),
      sub_zero]

theorem struts_move (L : Layout B) (w : Fin 4 → ℝ) (k : Sym2 V) :
    Continuous fun ξ : V → Fin 4 → ℝ => (L.move ξ).struts w k := by
  induction k with | _ x y
  simp only [Layout.struts, Sym2.lift_mk, Layout.move, Pi.add_apply, Pi.sub_apply]
  fun_prop

theorem size_move {t : Finset V} (r : Ring B t) (L : Layout B) (i : ZMod (r.n + 1)) :
    Continuous fun ξ : V → Fin 4 → ℝ => r.size (L.move ξ) i := by
  simp only [Ring.size, vol, Layout.move, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove]
  fun_prop

/-- **Moving nodes is invisible.** Lay a truss with no edge out in flat space and move its nodes a little, each as it
    likes. The blocks stay real and what is missing around every triangle stays exactly the same. -/
theorem moving_nodes_invisible (L : Layout B) (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0)
    (real : L.struts w ∈ SpacetimeGravity.Real31 B) (rings : ∀ h : Hinge B, Ring B h.1)
    (on : ∀ h, (rings h).Onward L) :
    ∀ᶠ ξ in 𝓝 (0 : V → Fin 4 → ℝ), (L.move ξ).struts w ∈ SpacetimeGravity.Real31 B ∧
      ∀ h : Hinge B, SpacetimeGravity.missing B ((L.move ξ).struts w) h.1 =
        SpacetimeGravity.missing B (L.struts w) h.1 := by
  have c : ContinuousAt (fun ξ : V → Fin 4 → ℝ => (L.move ξ).struts w) 0 :=
    (continuous_pi fun k => struts_move L w k).continuousAt
  have z : (L.move 0).struts w = L.struts w := by rw [L.move_zero]
  have near := c.eventually_mem ((SpacetimeGravity.real31_open B).mem_nhds (by rw [z]; exact real))
  refine near.and (eventually_all.mpr fun h => ?_)
  have cm : ContinuousAt (fun ξ : V → Fin 4 → ℝ => SpacetimeGravity.missing B ((L.move ξ).struts w) h.1) 0 := by
    refine ContinuousAt.comp (g := fun q => SpacetimeGravity.missing B q h.1) ?_ c
    rw [z]; exact ((spacetime_smooth B).missing h _ real).continuousAt
  have close := Metric.continuousAt_iff.mp cm π Real.pi_pos
  obtain ⟨ε, e0, close⟩ := close
  have same : ∀ᶠ ξ in 𝓝 (0 : V → Fin 4 → ℝ), (rings h).Onward (L.move ξ) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    refine ContinuousAt.eventually_lt continuousAt_const
      ((size_move (rings h) L i).mul (size_move (rings h) L j)).continuousAt ?_
    simp only [L.move_zero]; exact on h i j
  filter_upwards [near, same, Metric.ball_mem_nhds 0 e0] with ξ h1 h2 h3
  obtain ⟨m, hm⟩ := (flat_round (rings h) (L.move ξ) w hw h1 h2).1
  obtain ⟨n, hn⟩ := (flat_round (rings h) L w hw real (on h)).1
  have d := close h3
  rw [z, hm, hn, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos Real.pi_pos] at d
  have : |((m - n : ℤ) : ℝ)| < 1 := by
    push_cast; by_contra x; push Not at x; nlinarith [Real.pi_pos]
  have : m - n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast this)
  rw [hm, hn, sub_eq_zero.mp this]

/-- **A flat truss can be redrawn at will**: after any small move of its nodes its action is still zero and it still
    solves Regge's nonlinear equations with no matter. -/
theorem moved_flat_solves (L : Layout B) (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0)
    (real : L.struts w ∈ SpacetimeGravity.Real31 B) (rings : ∀ h : Hinge B, Ring B h.1)
    (on : ∀ h, (rings h).Onward L) (flat : ∀ h : Hinge B, SpacetimeGravity.missing B (L.struts w) h.1 = 0) :
    ∀ᶠ ξ in 𝓝 (0 : V → Fin 4 → ℝ),
      (SpacetimeGravity.trussSpacetime B).action ((L.move ξ).struts w) = 0 ∧
      ∀ k, left (SpacetimeGravity.trussSpacetime B) k ((L.move ξ).struts w) = 0 := by
  filter_upwards [moving_nodes_invisible L w hw real rings on] with ξ h
  have z : ∀ h, (SpacetimeGravity.trussSpacetime B).δ h ((L.move ξ).struts w) = 0 := fun t =>
    (h.2 t).trans (flat t)
  exact ⟨by simp [Regge4.action, z], fun k => by simp [left, z]⟩

/-- How strut numbers change when the nodes move at rates ξ. -/
def Layout.push (L : Layout B) (w : Fin 4 → ℝ) (ξ : V → Fin 4 → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => ∑ i, 2 * w i * L.arrow x y i * (ξ y i - ξ x i), fun x y =>
    Finset.sum_congr rfl fun i _ => by rw [L.back x y, Pi.neg_apply]; ring⟩

theorem push_moves (L : Layout B) (w : Fin 4 → ℝ) (ξ : V → Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => (L.move (t • ξ)).struts w) (L.push w ξ) 0 := by
  rw [hasDerivAt_pi]
  intro k
  induction k with | _ x y
  simp only [Layout.struts, Sym2.lift_mk, Layout.move, Layout.push, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have d : HasDerivAt (fun t : ℝ => L.arrow x y i + t * ξ y i - t * ξ x i) (ξ y i - ξ x i) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (ξ y i)).const_add (L.arrow x y i)).fun_sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (ξ x i))
    simpa using this
  refine ((d.pow 2).const_mul (w i)).congr_deriv ?_
  simp; ring

/-- Moving nodes changes no missing angle, to first order. -/
theorem push_unfelt (L : Layout B) (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0)
    (real : L.struts w ∈ SpacetimeGravity.Real31 B) (rings : ∀ h : Hinge B, Ring B h.1)
    (on : ∀ h, (rings h).Onward L) (ξ : V → Fin 4 → ℝ) (h : Hinge B) :
    ∑ l, (SpacetimeGravity.trussSpacetime B).dδ h l (L.struts w) * L.push w ξ l = 0 := by
  have z : (L.move ((0 : ℝ) • ξ)).struts w = L.struts w := by rw [zero_smul, L.move_zero]
  have S := spacetime_smooth B
  have d := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (by rw [z]; exact ((S.missing h _ real).differentiableAt two_ne_zero).hasFDerivAt) (push_moves L w ξ)
  have c : (fun t : ℝ => SpacetimeGravity.missing B ((L.move (t • ξ)).struts w) h.1) =ᶠ[𝓝 0]
      fun _ => SpacetimeGravity.missing B (L.struts w) h.1 := by
    have t : Tendsto (fun t : ℝ => t • ξ) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t • ξ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [t.eventually (moving_nodes_invisible L w hw real rings on)] with t ht using ht.2 h
  have u := d.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq c)
  rw [slope_sum] at u
  rw [← u]
  exact Finset.sum_congr rfl fun l _ => by rw [missing_slope _ S h l _ real]

/-- The linear law of a truss with time in it is symmetric, flat or not. -/
theorem linear_symm_in_time (q : Sym2 V → ℝ) (real : q ∈ SpacetimeGravity.Real31 B) (k l : Sym2 V) :
    linear (SpacetimeGravity.trussSpacetime B) q k l = linear (SpacetimeGravity.trussSpacetime B) q l k :=
  linear_symm _ (spacetime_smooth B) q real k l

/-- **The linear law does not feel nodes that move.** -/
theorem linear_invisible (L : Layout B) (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0)
    (real : L.struts w ∈ SpacetimeGravity.Real31 B) (rings : ∀ h : Hinge B, Ring B h.1)
    (on : ∀ h, (rings h).Onward L) (ξ : V → Fin 4 → ℝ) (k : Sym2 V) :
    ∑ l, linear (SpacetimeGravity.trussSpacetime B) (L.struts w) k l * L.push w ξ l = 0 :=
  (unfelt_is_conserved _ (spacetime_smooth B) _ real _ (push_unfelt L w hw real rings on ξ)).1 k

/-- A sum over all struts of something that lives at node x is a sum over its neighbours. -/
theorem push_at_node (L : Layout B) (w : Fin 4 → ℝ) (x : V) (i : Fin 4) (f : Sym2 V → ℝ) :
    ∑ k, L.push w (Pi.single x (Pi.single i 1)) k * f k = -2 * w i * ∑ y, L.arrow x y i * f s(x, y) := by
  have single : ∀ y j, (Pi.single x (Pi.single i 1) : V → Fin 4 → ℝ) y j = if y = x then if j = i then 1 else 0 else 0 :=
    fun y j => by
      by_cases h : y = x
      · subst h; simp [Pi.single_apply]
      · simp [h]
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective (fun y => s(x, y)) (fun _ _ h => Sym2.congr_right.mp h) _ _ (fun k hk => ?_) fun y => ?_).symm
  · induction k with | _ a b
    have ha : a ≠ x := fun h => hk ⟨b, by rw [h]⟩
    have hb : b ≠ x := fun h => hk ⟨a, by rw [h]; exact Sym2.eq_swap⟩
    simp [Layout.push, ha, hb]
  · simp only [Layout.push, Sym2.lift_mk, single, ite_true]
    by_cases h : y = x
    · subst h; simp [L.self]
    · simp [h]; ring

/-- **The linear law is conserved at every node.** For any change u of the struts, whatever the linear law gives on
    the struts that meet at a node balances, like forces, in each of the four directions. -/
theorem balance_at_every_node (L : Layout B) (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0)
    (real : L.struts w ∈ SpacetimeGravity.Real31 B) (rings : ∀ h : Hinge B, Ring B h.1)
    (on : ∀ h, (rings h).Onward L) (u : Sym2 V → ℝ) (x : V) (i : Fin 4) :
    ∑ y, L.arrow x y i * ∑ l, linear (SpacetimeGravity.trussSpacetime B) (L.struts w) s(x, y) l * u l = 0 := by
  have h := (unfelt_is_conserved _ (spacetime_smooth B) _ real _
    (push_unfelt L w hw real rings on (Pi.single x (Pi.single i 1)))).2 u
  rw [push_at_node L w x i fun k => ∑ l, linear (SpacetimeGravity.trussSpacetime B) (L.struts w) k l * u l] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (hw i))

/-- **Near a flat truss gravity answers only to matter that is conserved.** If the linear law holds with pushes T from
    matter and κ is not zero, those pushes balance at every node. -/
theorem source_balances (L : Layout B) (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0)
    (real : L.struts w ∈ SpacetimeGravity.Real31 B) (rings : ∀ h : Hinge B, Ring B h.1)
    (on : ∀ h, (rings h).Onward L) (κ : ℝ) (hκ : κ ≠ 0) (u T : Sym2 V → ℝ)
    (law : ∀ k, ∑ l, linear (SpacetimeGravity.trussSpacetime B) (L.struts w) k l * u l = κ * T k) (x : V) (i : Fin 4) :
    ∑ y, L.arrow x y i * T s(x, y) = 0 := by
  have h := balance_at_every_node L w hw real rings on u x i
  simp only [law, mul_left_comm _ κ, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left hκ
end Moving

/-! ### What symmetry and invisibility leave open

§69 forced Einstein's linear rule from relabelling and symmetry, for rules that treat all directions alike. A truss does
not treat all directions alike. Here that assumption is dropped. -/
section TenNumbers

/-- The most general linear rule with two differences, as a table: what a wave g with momentum p does to a change f. -/
abbrev Table := Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

/-- The work of the rule: f answers to the wave g with momentum p. -/
def Table.cost (c : Table) (p : Fin 4 → ℝ) (f g : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ u, ∑ j, ∑ v, ∑ k, ∑ l, c i u j v k l * f i u * g j v * p k * p l

/-- A rule that is symmetric and does not feel relabelling, with its table written symmetrically (which changes no
    work). Directions may all differ. -/
structure Table.Fair (c : Table) : Prop where
  one : ∀ i u j v k l, c u i j v k l = c i u j v k l
  two : ∀ i u j v k l, c i u v j k l = c i u j v k l
  three : ∀ i u j v k l, c i u j v l k = c i u j v k l
  symm : ∀ p f g, (∀ i j, f i j = f j i) → (∀ i j, g i j = g j i) → c.cost p f g = c.cost p g f
  blind : ∀ p ξ g, (∀ i j, g i j = g j i) → c.cost p (relabel p ξ) g = 0

/-- A cubic that vanishes everywhere has no symmetric part. -/
theorem cubic_zero (C : Fin 4 → Fin 4 → Fin 4 → ℝ) (s : ∀ i k l, C i l k = C i k l)
    (h : ∀ p : Fin 4 → ℝ, ∑ i, ∑ k, ∑ l, C i k l * p i * p k * p l = 0) (x y z : Fin 4) :
    C x y z + C y x z + C z x y = 0 := by
  let t : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun a b d => ∑ i, ∑ k, ∑ l, C i k l * a i * b k * d l
  have a1 : ∀ a a' b d, t (a + a') b d = t a b d + t a' b d := fun a a' b d => by
    simp only [t, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have a2 : ∀ a b b' d, t a (b + b') d = t a b d + t a b' d := fun a b b' d => by
    simp only [t, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have a3 : ∀ a b d d', t a b (d + d') = t a b d + t a b d' := fun a b d d' => by
    simp only [t, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have e : ∀ x y z, t (Pi.single x 1) (Pi.single y 1) (Pi.single z 1) = C x y z := fun x y z => by
    simp [t, Pi.single_apply]
  have q : ∀ p, t p p p = 0 := h
  have h1 := q (Pi.single x 1 + Pi.single y 1 + Pi.single z 1)
  have h2 := q (Pi.single x 1 + Pi.single y 1)
  have h3 := q (Pi.single y 1 + Pi.single z 1)
  have h4 := q (Pi.single x 1 + Pi.single z 1)
  have h5 := q (Pi.single x 1)
  have h6 := q (Pi.single y 1)
  have h7 := q (Pi.single z 1)
  simp only [a1, a2, a3, e] at h1 h2 h3 h4 h5 h6 h7
  linarith [s x y z, s y x z, s z x y]

/-- What a rule's table must satisfy entry by entry. -/
structure Table.Closed (c : Table) : Prop where
  one : ∀ i u j v k l, c u i j v k l = c i u j v k l
  two : ∀ i u j v k l, c i u v j k l = c i u j v k l
  three : ∀ i u j v k l, c i u j v l k = c i u j v k l
  round : ∀ u j v x y z, c x u j v y z + c y u j v x z + c z u j v x y = 0
  swap : ∀ i u j v k l, c j v i u k l = c i u j v k l

theorem Table.Fair.closed {c : Table} (h : c.Fair) : c.Closed where
  one := h.one
  two := h.two
  three := h.three
  round := by
    intro u j v x y z
    refine cubic_zero (fun i k l => c i u j v k l) (fun i k l => h.three _ _ _ _ _ _) (fun p => ?_) x y z
    have b := h.blind p (Pi.single u 1)
      (fun a b => (if a = j then if b = v then 1 else 0 else 0) + if a = v then if b = j then 1 else 0 else 0)
      (fun a b => by split_ifs <;> simp_all)
    have e : c.cost p (relabel p (Pi.single u 1))
        (fun a b => (if a = j then if b = v then 1 else 0 else 0) + if a = v then if b = j then 1 else 0 else 0)
        = 4 * ∑ i, ∑ k, ∑ l, c i u j v k l * p i * p k * p l := by
      simp only [Table.cost, relabel, Pi.single_apply, mul_add, add_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, h.two _ _ v j, h.one _ u]
      simp only [h.two _ _ j v]
      ring
    rw [e] at b
    linarith
  swap := by
    intro i u j v k l
    -- polarise in p
    let f : Fin 4 → Fin 4 → ℝ := fun a b =>
      (if a = i then if b = u then 1 else 0 else 0) + if a = u then if b = i then 1 else 0 else 0
    let g : Fin 4 → Fin 4 → ℝ := fun a b =>
      (if a = j then if b = v then 1 else 0 else 0) + if a = v then if b = j then 1 else 0 else 0
    have fs : ∀ a b, f a b = f b a := fun a b => by simp only [f]; split_ifs <;> simp_all
    have gs : ∀ a b, g a b = g b a := fun a b => by simp only [g]; split_ifs <;> simp_all
    have ev : ∀ p, c.cost p f g = 4 * ∑ k, ∑ l, c i u j v k l * p k * p l := fun p => by
      simp only [Table.cost, f, g, mul_add, add_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, h.two _ _ v j, h.one u i]
      simp only [h.two _ _ j v, h.one i u]
      ring
    have ev' : ∀ p, c.cost p g f = 4 * ∑ k, ∑ l, c j v i u k l * p k * p l := fun p => by
      simp only [Table.cost, f, g, mul_add, add_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, h.two _ _ u i, h.one v j]
      simp only [h.two _ _ i u, h.one j v]
      ring
    have q : ∀ p : Fin 4 → ℝ, ∑ k, ∑ l, c j v i u k l * p k * p l = ∑ k, ∑ l, c i u j v k l * p k * p l := fun p => by
      have := h.symm p f g fs gs; rw [ev, ev'] at this; linarith
    have q1 := q (Pi.single k 1 + Pi.single l 1)
    have q2 := q (Pi.single k 1)
    have q3 := q (Pi.single l 1)
    simp only [Pi.add_apply, Pi.single_apply, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at q1 q2 q3
    linarith [h.three j v i u k l, h.three i u j v k l]

namespace Table.Closed
variable {c : Table}

/-- The first and last pairs of a closed table can trade places. -/
theorem trade (h : c.Closed) (i u j v k l : Fin 4) : c k l j v i u = c i u j v k l := by
  linarith [h.round u j v i k l, h.round l j v i k u, h.round k j v i l u, h.round i j v k l u, h.one l u j v i k,
    h.one k l j v i u, h.one k u j v i l, h.one i k j v l u, h.one i l j v k u, h.one i u j v k l]

/-- The last two pairs trade places as well. -/
theorem trade' (h : c.Closed) (a b d e f g : Fin 4) : c a b f g d e = c a b d e f g :=
  (h.swap a b f g d e).symm.trans ((h.trade f g a b d e).symm.trans (h.swap a b d e f g))

/-- A direction that appears in two pairs can be gathered into one. -/
theorem gather (h : c.Closed) (i u v k l : Fin 4) : c i u i v k l = -(c i i u v k l) / 2 := by
  have r := h.round u k l i i v
  rw [h.trade' i u i v k l, h.trade' v u i i k l, h.swap i i v u k l, h.two i i u v] at r
  linarith

theorem triple (h : c.Closed) (i u k l : Fin 4) : c i i i u k l = 0 := by
  have g := h.gather i i u k l; linarith

/-- **A closed table is fixed by ten entries.** If these are zero, all are. -/
theorem zero (h : c.Closed) (same : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → c i i j j k k = 0)
    (mixed : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → c i i j j k l = 0) (i u j v k l : Fin 4) :
    c i u j v k l = 0 := by
  have three : ∀ i u k l, c i i k l i u = 0 := fun i u k l => by rw [h.trade']; exact h.triple i u k l
  have two2 : ∀ i j k l, c i i j j k l = 0 := fun i j k l => by
    by_cases e1 : i = j
    · subst e1; exact h.triple i i k l
    by_cases e2 : i = k
    · subst e2; exact three _ _ _ _
    by_cases e3 : i = l
    · subst e3; rw [← h.three]; exact three _ _ _ _
    by_cases e4 : j = k
    · subst e4; rw [← h.swap]; exact three _ _ _ _
    by_cases e5 : j = l
    · subst e5; rw [← h.swap, ← h.three]; exact three _ _ _ _
    by_cases e6 : k = l
    · subst e6; exact same i j k e1 e2 e4
    · exact mixed i j k l e1 e2 e3 e4 e5 e6
  have pair1 : ∀ i x y z w, c i i x y z w = 0 := fun i x y z w => by
    have g : ∀ a x z, c i i a x a z = 0 := fun a x z => by
      rw [← h.swap, h.trade', h.gather, h.trade', h.swap, two2]; simp
    by_cases e1 : x = z
    · subst e1; exact g _ _ _
    by_cases e2 : x = w
    · subst e2; rw [← h.three]; exact g _ _ _
    by_cases e3 : y = z
    · subst e3; rw [← h.two]; exact g _ _ _
    by_cases e4 : y = w
    · subst e4; rw [← h.two, ← h.three]; exact g _ _ _
    by_cases e5 : x = y
    · subst e5; exact two2 _ _ _ _
    by_cases e6 : z = w
    · subst e6; rw [h.trade']; exact two2 _ _ _ _
    have some : ∀ i x y z w : Fin 4, x ≠ z → x ≠ w → y ≠ z → y ≠ w → x ≠ y → z ≠ w →
        i = x ∨ i = y ∨ i = z ∨ i = w := by decide
    rcases some i x y z w e1 e2 e3 e4 e5 e6 with e | e | e | e <;> subst e
    · exact h.triple _ _ _ _
    · rw [← h.two]; exact h.triple _ _ _ _
    · exact three _ _ _ _
    · rw [← h.three]; exact three _ _ _ _
  have g : ∀ a x y z w, c a x a y z w = 0 := fun a x y z w => by rw [h.gather, pair1]; simp
  have g' : ∀ a x y z w, c a x z w a y = 0 := fun a x y z w => by rw [h.trade']; exact g _ _ _ _ _
  have g2 : ∀ a x y z w, c z w a x a y = 0 := fun a x y z w => by rw [h.swap]; exact g' _ _ _ _ _
  by_cases e1 : i = u
  · subst e1; exact pair1 _ _ _ _ _
  by_cases e2 : i = j
  · subst e2; exact g _ _ _ _ _
  by_cases e3 : i = v
  · subst e3; rw [← h.two]; exact g _ _ _ _ _
  by_cases e4 : u = j
  · subst e4; rw [← h.one]; exact g _ _ _ _ _
  by_cases e5 : u = v
  · subst e5; rw [← h.one, ← h.two]; exact g _ _ _ _ _
  by_cases e6 : j = v
  · subst e6; rw [← h.swap]; exact pair1 _ _ _ _ _
  have some : ∀ k i u j v : Fin 4, i ≠ u → i ≠ j → i ≠ v → u ≠ j → u ≠ v → j ≠ v →
      k = i ∨ k = u ∨ k = j ∨ k = v := by decide
  rcases some k i u j v e1 e2 e3 e4 e5 e6 with e | e | e | e <;> subst e
  · exact g' _ _ _ _ _
  · rw [← h.one]; exact g' _ _ _ _ _
  · exact g2 _ _ _ _ _
  · rw [← h.two]; exact g2 _ _ _ _ _

theorem sub {d : Table} (h : c.Closed) (h' : d.Closed) :
    Table.Closed (fun i u j v k l => c i u j v k l - d i u j v k l) where
  one i u j v k l := by rw [h.one, h'.one]
  two i u j v k l := by rw [h.two, h'.two]
  three i u j v k l := by rw [h.three, h'.three]
  round u j v x y z := by linarith [h.round u j v x y z, h'.round u j v x y z]
  swap i u j v k l := by rw [h.swap, h'.swap]
end Table.Closed

/-- **Ten numbers decide.** Two rules that are symmetric, have two differences and do not feel relabelling are the same
    once ten entries of their tables agree. No direction is treated as special or as alike. -/
theorem ten_numbers_decide (c d : Table) (hc : c.Fair) (hd : d.Fair)
    (same : ∀ i j k, i < j → j < k → c i i j j k k = d i i j j k k)
    (mixed : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → c i i j j k l = d i i j j k l) : c = d := by
  have z := hc.closed.sub hd.closed
  have sw := z.swap
  have tr := z.trade'
  have hh := z.three
  have s' : ∀ i j k, i < j → j < k → c i i j j k k - d i i j j k k = 0 := fun i j k h1 h2 => sub_eq_zero.mpr (same i j k h1 h2)
  have m' : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → c i i j j k l - d i i j j k l = 0 :=
    fun i j k l h1 h2 h3 h4 h5 h6 => sub_eq_zero.mpr (mixed i j k l h1 h2 h3 h4 h5 h6)
  funext i u j v k l
  refine sub_eq_zero.mp (z.zero (fun i j k h1 h2 h3 => ?_) (fun i j k l h1 h2 h3 h4 h5 h6 => ?_) i u j v k l)
  · show c i i j j k k - d i i j j k k = 0
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;> rcases lt_or_gt_of_ne h3 with e | e
    · exact s' _ _ _ a e
    · rw [← tr]; exact s' _ _ _ b e
    · exact absurd (a.trans e) b.not_gt
    · rw [← tr, ← sw]; exact s' _ _ _ b a
    · rw [← sw]; exact s' _ _ _ a b
    · exact absurd (b.trans e) a.not_gt
    · rw [← sw, ← tr]; exact s' _ _ _ e b
    · rw [← sw, ← tr, ← sw]; exact s' _ _ _ e a
  · show c i i j j k l - d i i j j k l = 0
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h6 with b | b
    · exact m' _ _ _ _ a b h2 h3 h4 h5
    · rw [← hh]; exact m' _ _ _ _ a b h3 h2 h5 h4
    · rw [← sw]; exact m' _ _ _ _ a b h4 h5 h2 h3
    · rw [← sw, ← hh]; exact m' _ _ _ _ a b h5 h4 h3 h2

/-- Einstein's linear rule as a table. -/
noncomputable def einsteinTable : Table := fun i u j v k l =>
  eta k l * (eta i j * eta u v + eta i v * eta u j) / 4
    - ((eta i k * eta j l + eta i l * eta j k) * eta u v + (eta i k * eta v l + eta i l * eta v k) * eta u j
      + (eta u k * eta j l + eta u l * eta j k) * eta i v + (eta u k * eta v l + eta u l * eta v k) * eta i j) / 8
    + (eta i u * (eta j k * eta v l + eta j l * eta v k) + eta j v * (eta i k * eta u l + eta i l * eta u k)) / 4
    - eta k l * eta i u * eta j v / 2

theorem eta_symm (i j : Fin 4) : eta i j = eta j i := by
  by_cases h : i = j
  · rw [h]
  · simp [eta, h, Ne.symm h]

/-- The table does the work of Einstein's linear rule. -/
theorem einsteinTable_cost (p : Fin 4 → ℝ) (f g : Fin 4 → Fin 4 → ℝ) (hf : ∀ i j, f i j = f j i)
    (hg : ∀ i j, g i j = g j i) : einsteinTable.cost p f g = pair f (einstein.op p g) := by
  have e : ∀ i j, eta i j = if i = j then sgn i else 0 := fun _ _ => rfl
  simp only [Table.cost, einsteinTable, e, add_mul, sub_mul, mul_add, div_eq_mul_inv, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [pair, Rule.op, einstein, mdot, mdiv, mtrace, e, Fin.sum_univ_four, hf 1 0, hf 2 0, hf 3 0, hf 2 1,
    hf 3 1, hf 3 2, hg 1 0, hg 2 0, hg 3 0, hg 2 1, hg 3 1, hg 3 2]
  simp [sgn]
  ring

theorem einsteinTable_fair : einsteinTable.Fair where
  one i u j v k l := by simp only [einsteinTable, eta_symm u i]; ring
  two i u j v k l := by simp only [einsteinTable, eta_symm v j]; ring
  three i u j v k l := by simp only [einsteinTable, eta_symm l k]; ring
  symm p f g hf hg := by
    rw [einsteinTable_cost p f g hf hg, einsteinTable_cost p g f hg hf]
    simp only [pair, Rule.op, einstein, mdot, mdiv, mtrace, eta, Fin.sum_univ_four, hf 1 0, hf 2 0, hf 3 0, hf 2 1,
      hf 3 1, hf 3 2, hg 1 0, hg 2 0, hg 3 0, hg 2 1, hg 3 1, hg 3 2]
    simp [sgn]
    ring
  blind p ξ g hg := by
    have r : ∀ i j, relabel p ξ i j = relabel p ξ j i := fun i j => by simp only [relabel]; ring
    have s : einsteinTable.cost p (relabel p ξ) g = einsteinTable.cost p g (relabel p ξ) := by
      rw [einsteinTable_cost _ _ _ r hg, einsteinTable_cost _ _ _ hg r]
      simp only [pair, Rule.op, einstein, mdot, mdiv, mtrace, eta, Fin.sum_univ_four, hg 1 0, hg 2 0, hg 3 0, hg 2 1,
        hg 3 1, hg 3 2, relabel]
      simp [sgn]
      ring
    rw [s, einsteinTable_cost _ _ _ hg r]
    simp [pair, einstein_relabel]

/-- **Einstein's rule without treating directions alike.** A rule with two differences that is symmetric and does not
    feel relabelling is Einstein's linear rule times a strength s as soon as ten entries of its table say so: one for
    each choice of three directions, one for each pair of directions. -/
theorem einstein_from_ten (c : Table) (hc : c.Fair) (s : ℝ)
    (same : ∀ i j k, i < j → j < k → c i i j j k k = -(s / 2) * (sgn i * sgn j * sgn k))
    (mixed : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → c i i j j k l = 0) (p : Fin 4 → ℝ)
    (f g : Fin 4 → Fin 4 → ℝ) (hf : ∀ i j, f i j = f j i) (hg : ∀ i j, g i j = g j i) :
    c.cost p f g = s * pair f (einstein.op p g) := by
  let d : Table := fun i u j v k l => s * einsteinTable i u j v k l
  have cost : ∀ p f g, d.cost p f g = s * einsteinTable.cost p f g := fun p f g => by
    simp only [d, Table.cost, Finset.mul_sum, mul_assoc]
  have hd : d.Fair := {
    one := fun i u j v k l => congrArg (s * ·) (einsteinTable_fair.one i u j v k l)
    two := fun i u j v k l => congrArg (s * ·) (einsteinTable_fair.two i u j v k l)
    three := fun i u j v k l => congrArg (s * ·) (einsteinTable_fair.three i u j v k l)
    symm := fun p f g hf hg => by rw [cost, cost, einsteinTable_fair.symm p f g hf hg]
    blind := fun p ξ g hg => by rw [cost, einsteinTable_fair.blind p ξ g hg, mul_zero] }
  have e : c = d := by
    refine ten_numbers_decide c d hc hd (fun i j k h1 h2 => ?_) (fun i j k l h1 h2 h3 h4 h5 h6 => ?_)
    · rw [same i j k h1 h2]
      have a := h1.ne; have b := h2.ne; have e := (h1.trans h2).ne
      simp [d, einsteinTable, eta, a, b, e]; ring
    · rw [mixed i j k l h1 h2 h3 h4 h5 h6]
      simp [d, einsteinTable, eta, h1.ne, h2.ne, h3, h4, h5, h6]
  rw [e, cost, einsteinTable_cost p f g hf hg]

/-- The sign of an order of four directions, as a formula. -/
noncomputable def order (d i j k : Fin 4) : ℝ :=
  let n : Fin 4 → ℝ := fun a => (a.val : ℝ)
  (n i - n d) * (n j - n d) * (n k - n d) * (n j - n i) * (n k - n i) * (n k - n j) / 12

theorem order_12 (d i j k : Fin 4) : order d j i k = -order d i j k := by simp only [order]; ring
theorem order_13 (d i j k : Fin 4) : order d k j i = -order d i j k := by simp only [order]; ring

/-- The rule whose background geometry has the ten numbers M. -/
noncomputable def bentTable (M : Fin 4 → Fin 4 → ℝ) : Table := fun i u j v k l => ∑ d, ∑ e, M d e / 8 *
  (order d i j k * order e u v l + order d u j k * order e i v l + order d i v k * order e u j l +
    order d i j l * order e u v k + order d u v k * order e i j l + order d u j l * order e i v k +
    order d i v l * order e u j k + order d u v l * order e i j k)

theorem bent_closed (M : Fin 4 → Fin 4 → ℝ) : (bentTable M).Closed where
  one i u j v k l := Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
  two i u j v k l := Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
  three i u j v k l := Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
  round u j v x y z := by
    simp only [bentTable, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
    simp only [fun d a => order_13 d x a y, fun d a => order_13 d x a z, fun d a => order_13 d y a z]
    ring
  swap i u j v k l := Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by
    simp only [fun d a => order_12 d i j a, fun d a => order_12 d i v a, fun d a => order_12 d u j a,
      fun d a => order_12 d u v a]
    ring

/-- A table that is closed gives a fair rule. -/
theorem Table.Closed.fair {c : Table} (h : c.Closed) : c.Fair where
  one := h.one
  two := h.two
  three := h.three
  symm p f g _ _ := by
    have t := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x y : Fin 4 × Fin 4 =>
      ∑ k, ∑ l, c x.1 x.2 y.1 y.2 k l * f x.1 x.2 * g y.1 y.2 * p k * p l)
    simp only [Fintype.sum_prod_type] at t
    rw [Table.cost, Table.cost, t]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h.swap]; ring
  blind p ξ g _ := by
    have inner : ∀ u j v, ∑ i, ∑ k, ∑ l, c i u j v k l * p i * p k * p l = 0 := fun u j v => by
      set G : Fin 4 → Fin 4 → Fin 4 → ℝ := fun i k l => c i u j v k l * p i * p k * p l with hG
      have g1 : ∑ i, ∑ k, ∑ l, G k i l = ∑ i, ∑ k, ∑ l, G i k l := Finset.sum_comm
      have g2 : ∑ i, ∑ k, ∑ l, G l i k = ∑ i, ∑ k, ∑ l, G i k l := by
        rw [← g1]
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
      have z : ∑ i, ∑ k, ∑ l, (G i k l + G k i l + G l i k) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          simp only [hG]; linear_combination p i * p k * p l * h.round u j v i k l
      simp only [Finset.sum_add_distrib] at z
      rw [g1, g2] at z
      linarith
    have half : ∀ ξ' : Fin 4 → ℝ, ∑ i, ∑ u, ∑ j, ∑ v, ∑ k, ∑ l, c i u j v k l * (p i * ξ' u) * g j v * p k * p l = 0 :=
      fun ξ' => by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun v _ => ?_
        have := congrArg (ξ' u * g j v * ·) (inner u j v)
        simp only [Finset.mul_sum, mul_zero] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have other : ∑ i, ∑ u, ∑ j, ∑ v, ∑ k, ∑ l, c i u j v k l * (p u * ξ i) * g j v * p k * p l = 0 := by
      rw [Finset.sum_comm, ← half ξ]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [h.one]
    simp only [Table.cost, relabel, mul_add, add_mul, Finset.sum_add_distrib]
    rw [half, other, add_zero]

/-- The ten entries of the rule with background M are the ten numbers M, whatever they are. -/
theorem bent_entries (M : Fin 4 → Fin 4 → ℝ) (hM : ∀ d e, M d e = M e d) :
    bentTable M 1 1 2 2 3 3 = M 0 0 ∧ bentTable M 0 0 2 2 3 3 = M 1 1 ∧ bentTable M 0 0 1 1 3 3 = M 2 2 ∧
    bentTable M 0 0 1 1 2 2 = M 3 3 ∧ bentTable M 2 2 3 3 0 1 = -M 0 1 ∧ bentTable M 1 1 3 3 0 2 = -M 0 2 ∧
    bentTable M 1 1 2 2 0 3 = -M 0 3 ∧ bentTable M 0 0 3 3 1 2 = -M 1 2 ∧ bentTable M 0 0 2 2 1 3 = -M 1 3 ∧
    bentTable M 0 0 1 1 2 3 = -M 2 3 := by
  have := hM 1 0; have := hM 2 0; have := hM 3 0; have := hM 2 1; have := hM 3 1; have := hM 3 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bentTable, Fin.sum_univ_four, order] <;> linarith

/-- **Every such rule is Einstein's for some flat background.** Symmetry, two differences and blindness to relabelling
    leave exactly ten numbers open, and they are the background geometry M. -/
theorem background_forced (c : Table) (hc : c.Fair) :
    ∃ M : Fin 4 → Fin 4 → ℝ, (∀ d e, M d e = M e d) ∧ c = bentTable M := by
  let M : Fin 4 → Fin 4 → ℝ := ![![c 1 1 2 2 3 3, -c 2 2 3 3 0 1, -c 1 1 3 3 0 2, -c 1 1 2 2 0 3],
    ![-c 2 2 3 3 0 1, c 0 0 2 2 3 3, -c 0 0 3 3 1 2, -c 0 0 2 2 1 3],
    ![-c 1 1 3 3 0 2, -c 0 0 3 3 1 2, c 0 0 1 1 3 3, -c 0 0 1 1 2 3],
    ![-c 1 1 2 2 0 3, -c 0 0 2 2 1 3, -c 0 0 1 1 2 3, c 0 0 1 1 2 2]]
  have hM : ∀ d e, M d e = M e d := by intro d e; fin_cases d <;> fin_cases e <;> rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := bent_entries M hM
  refine ⟨M, hM, ten_numbers_decide c _ hc (bent_closed M).fair ?_ ?_⟩
  · intro i j k h1' h2'
    fin_cases i <;> fin_cases j <;> try exact absurd h1' (by decide)
    all_goals fin_cases k <;> try exact absurd h2' (by decide)
    · exact h4.symm
    · exact h3.symm
    · exact h2.symm
    · exact h1.symm
  · intro i j k l a b e1 e2 e3 e4
    fin_cases i <;> fin_cases j <;> try exact absurd a (by decide)
    all_goals fin_cases k <;> fin_cases l <;> try first
      | exact absurd b (by decide) | exact absurd rfl e1 | exact absurd rfl e2 | exact absurd rfl e3 | exact absurd rfl e4
    · exact (neg_neg _).symm.trans h10.symm
    · exact (neg_neg _).symm.trans h9.symm
    · exact (neg_neg _).symm.trans h8.symm
    · exact (neg_neg _).symm.trans h7.symm
    · exact (neg_neg _).symm.trans h6.symm
    · exact (neg_neg _).symm.trans h5.symm

/-- **Invisibility and symmetry alone do not give Einstein's rule.** There is a symmetric rule with two differences
    that does not feel relabelling and is no multiple of Einstein's. So the geometry M of the truss has to be worked
    out, not assumed. -/
theorem background_is_open : ∃ c : Table, c.Fair ∧ ∀ s : ℝ, c ≠ fun i u j v k l => s * einsteinTable i u j v k l := by
  let M : Fin 4 → Fin 4 → ℝ := fun d e => if d = 3 ∧ e = 3 then 1 else 0
  obtain ⟨h1, -, -, h4, -⟩ := bent_entries M (fun d e => by simp only [M, and_comm])
  refine ⟨bentTable M, (bent_closed M).fair, fun s h => ?_⟩
  rw [h] at h1 h4
  simp [einsteinTable, eta, sgn, M] at h1 h4
  simp [h1] at h4
end TenNumbers

end NearFlat

end QTS

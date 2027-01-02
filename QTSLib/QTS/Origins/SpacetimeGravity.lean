/-
  QTS · Gravity with a direction of time
  The nonlinear equations of gravity on blocks that contain time.
  Section §100 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.TetrahedralU1Cell

open Real Filter Topology

namespace QTS

/-! ## §100 Gravity with a direction of time

§98 proved the full equations for blocks with ordinary angles. Here every block contains time.

* Around a triangle that contains time, walls turn by ordinary angles. Around a triangle in space they turn by boosts,
  which are changes of speed. One formula, `turn`, covers both, and both change at the same rate: `turn_moves`.
* In flat spacetime the boosts around a point add up to zero: `boosts_close`.
* So Schläfli's identity holds with time in it, and stationary action gives the full equations.

What is assumed. No wall or triangle lies exactly along light. A block has one direction of time: `room` < 0 alone would
also allow three, and `spatial` rules out every such block with an angle in it. Every triangle is compared with flat
spacetime, so the truss has no edge. Around a triangle in space, `missing` does not count how many light cones meet.
That angles around a triangle that contains time add up to a full turn in flat spacetime is the usual geometry of the
plane, used to define `whole` and not proved here. Stationary action and G are assumed as before. -/

namespace SpacetimeGravity
open FullGravity
section Turn

/-- How far one wall turns into the next. Where the plane between them holds no time this is an angle. Where it holds
    time it is a change of speed (a boost). Here w says how the walls meet, and p is the product of their sizes. -/
noncomputable def turn (p w : ℝ) : ℝ :=
  if p < 0 then arsinh (w / √|p|) else if w ^ 2 < p then π / 2 + arcsin (w / √|p|)
  else if 0 < w then arcosh (w / √|p|) else -arcosh (-(w / √|p|))

/-- **One rule for angles and boosts**: both change at the same rate. -/
theorem turn_moves (p w : ℝ → ℝ) (c' : ℝ) (hp : ContinuousAt p 0) (hw : ContinuousAt w 0) (p0 : p 0 ≠ 0)
    (pw : w 0 ^ 2 ≠ p 0) (dc : HasDerivAt (fun t => w t / √|p t|) c' 0) :
    HasDerivAt (fun t => turn (p t) (w t)) (√|p 0| / √|p 0 - w 0 ^ 2| * c') 0 := by
  have a0 : 0 < |p 0| := abs_pos.mpr p0
  have r0 : 0 < √|p 0| := Real.sqrt_pos.mpr a0
  have cs : (w 0 / √|p 0|) ^ 2 = w 0 ^ 2 / |p 0| := by rw [div_pow, Real.sq_sqrt a0.le]
  have inv : ∀ y, y = |p 0 - w 0 ^ 2| / |p 0| → (√y)⁻¹ = √|p 0| / √|p 0 - w 0 ^ 2| := fun y hy => by
    rw [hy, Real.sqrt_div (abs_nonneg _), inv_div]
  rcases lt_or_gt_of_ne p0 with neg | pos
  · have ev : (fun t => turn (p t) (w t)) =ᶠ[𝓝 0] fun t => arsinh (w t / √|p t|) := by
      filter_upwards [hp.eventually_lt continuousAt_const neg] with t ht
      simp [turn, ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ ev
    rw [← inv (1 + (w 0 / √|p 0|) ^ 2)]
    · exact (Real.hasDerivAt_arsinh _).comp (0 : ℝ) dc
    · rw [cs, abs_of_neg neg, abs_of_neg (by nlinarith [sq_nonneg (w 0)])]; field_simp; ring
  · have pa : |p 0| = p 0 := abs_of_pos pos
    have evp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < p t := continuousAt_const.eventually_lt hp pos
    rcases lt_or_gt_of_ne pw with lt | gt
    · have ev : (fun t => turn (p t) (w t)) =ᶠ[𝓝 0] fun t => π / 2 + arcsin (w t / √|p t|) := by
        filter_upwards [evp, (hw.pow 2).eventually_lt hp lt] with t h1 h2
        simp only [turn, not_lt.mpr h1.le, ite_false]; exact ite_eq_left h2
      refine HasDerivAt.congr_of_eventuallyEq ?_ ev
      have q : (w 0 / √|p 0|) ^ 2 < 1 := by rw [cs, pa, div_lt_one pos]; exact lt
      have b := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp q)
      rw [← inv (1 - (w 0 / √|p 0|) ^ 2), ← one_div]
      · exact ((Real.hasDerivAt_arcsin b.1.ne' b.2.ne).comp (0 : ℝ) dc).const_add _
      · rw [cs, pa, abs_of_pos (by linarith)]; field_simp
    · have big : 1 < (w 0 / √|p 0|) ^ 2 := by rw [cs, pa, one_lt_div pos]; exact gt
      have val : (w 0 / √|p 0|) ^ 2 - 1 = |p 0 - w 0 ^ 2| / |p 0| := by
        rw [cs, pa, abs_of_neg (by linarith)]; field_simp; ring
      have evw : ∀ᶠ t in 𝓝 (0 : ℝ), p t < w t ^ 2 := hp.eventually_lt (hw.pow 2) gt
      have w0 : w 0 ≠ 0 := fun h => by rw [h] at gt; simp at gt; linarith
      rcases lt_or_gt_of_ne w0 with wn | wp
      · have ev : (fun t => turn (p t) (w t)) =ᶠ[𝓝 0] fun t => -arcosh (-(w t / √|p t|)) := by
          filter_upwards [evp, evw, hw.eventually_lt continuousAt_const wn] with t h1 h2 h3
          simp only [turn, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le, ite_false]
        refine HasDerivAt.congr_of_eventuallyEq ?_ ev
        have q : 1 < -(w 0 / √|p 0|) := by
          have : w 0 / √|p 0| < 0 := div_neg_of_neg_of_pos wn r0
          nlinarith
        have d := (HasDerivAt.comp (h₂ := arcosh) (h := fun t => -(w t / √|p t|)) (0 : ℝ)
          (Real.hasDerivAt_arcosh q) dc.fun_neg).fun_neg
        have v : (-(w 0 / √|p 0|)) ^ 2 - 1 = |p 0 - w 0 ^ 2| / |p 0| := by rw [neg_sq]; exact val
        rw [← inv _ v]
        refine d.congr_deriv ?_
        ring
      · have ev : (fun t => turn (p t) (w t)) =ᶠ[𝓝 0] fun t => arcosh (w t / √|p t|) := by
          filter_upwards [evp, evw, continuousAt_const.eventually_lt hw wp] with t h1 h2 h3
          simp only [turn, not_lt.mpr h1.le, not_lt.mpr h2.le, h3, ite_false, ite_true]
        refine HasDerivAt.congr_of_eventuallyEq ?_ ev
        have q : 1 < w 0 / √|p 0| := by
          have : 0 < w 0 / √|p 0| := div_pos wp r0
          nlinarith
        rw [← inv _ val]
        exact HasDerivAt.comp (h₂ := arcosh) (h := fun t => w t / √|p t|) (0 : ℝ) (Real.hasDerivAt_arcosh q) dc

/-- **In flat spacetime a boost is a difference of speeds.** Two struts lie in a plane with one direction of time. In
    light coordinates u = x + t and v = x − t, each has the speed label ½ log |u/v|. Turning by less than half a
    circle from the first to the second costs exactly the difference of the labels. -/
theorem boost_is_difference (u₁ v₁ u₂ v₂ : ℝ) (h1 : u₁ ≠ 0) (h2 : v₁ ≠ 0) (h3 : u₂ ≠ 0) (h4 : v₂ ≠ 0)
    (wedge : u₁ * v₂ < u₂ * v₁) :
    turn ((u₁ * v₁) * (u₂ * v₂)) ((u₁ * v₂ + u₂ * v₁) / 2) = log |u₂ / v₂| / 2 - log |u₁ / v₁| / 2 := by
  set a := u₂ * v₁ with ha
  set b := u₁ * v₂ with hb
  have a0 : a ≠ 0 := mul_ne_zero h3 h2
  have b0 : b ≠ 0 := mul_ne_zero h1 h4
  have e : (u₁ * v₁) * (u₂ * v₂) = a * b := by rw [ha, hb]; ring
  have l : log |u₂ / v₂| / 2 - log |u₁ / v₁| / 2 = (log |a| - log |b|) / 2 := by
    simp only [Real.log_abs, ha, hb]
    rw [Real.log_div h3 h4, Real.log_div h1 h2, Real.log_mul h3 h2, Real.log_mul h1 h4]; ring
  rw [e, l]
  set x := (log |a| - log |b|) / 2 with hx
  have pa := abs_pos.mpr a0
  have pb := abs_pos.mpr b0
  have ex : exp x = √|a| / √|b| := by
    rw [hx, ← Real.log_div pa.ne' pb.ne', ← Real.log_sqrt (div_pos pa pb).le,
      Real.exp_log (Real.sqrt_pos.mpr (div_pos pa pb)), Real.sqrt_div pa.le]
  have sa := Real.sqrt_pos.mpr pa
  have sb := Real.sqrt_pos.mpr pb
  have qa := Real.sq_sqrt pa.le
  have qb := Real.sq_sqrt pb.le
  have sab : √|a * b| = √|a| * √|b| := by rw [abs_mul, Real.sqrt_mul pa.le]
  have ch : cosh x = (|a| + |b|) / 2 / √|a * b| := by
    rw [Real.cosh_eq, Real.exp_neg, ex, sab]; field_simp; rw [qa, qb]
  have sh : sinh x = (|a| - |b|) / 2 / √|a * b| := by
    rw [Real.sinh_eq, Real.exp_neg, ex, sab]; field_simp; rw [qa, qb]
  have sq : ¬ ((b + a) / 2) ^ 2 < a * b := by nlinarith [sq_nonneg (a - b)]
  rcases lt_or_gt_of_ne a0 with an | ap
  · have bn : b < 0 := lt_trans wedge an
    have p := mul_pos_of_neg_of_neg an bn
    have x0 : 0 ≤ -x := by
      rw [hx, abs_of_neg an, abs_of_neg bn]
      have := Real.log_le_log (by linarith : 0 < -a) (by linarith : -a ≤ -b); linarith
    have c : -((b + a) / 2 / √|a * b|) = cosh (-x) := by
      rw [Real.cosh_neg, ch, abs_of_neg an, abs_of_neg bn]; ring
    have n : ¬ (0 < (b + a) / 2) := by linarith
    rw [turn, ite_eq_right (not_lt.mpr p.le), ite_eq_right sq, ite_eq_right n, c, Real.arcosh_cosh x0, neg_neg]
  · rcases lt_or_gt_of_ne b0 with bn | bp
    · have p := mul_neg_of_pos_of_neg ap bn
      have c : (b + a) / 2 / √|a * b| = sinh x := by rw [sh, abs_of_pos ap, abs_of_neg bn]; ring
      rw [turn, ite_eq_left p, c, Real.arsinh_sinh]
    · have p := mul_pos ap bp
      have x0 : 0 ≤ x := by
        rw [hx, abs_of_pos ap, abs_of_pos bp]
        have := Real.log_le_log bp wedge.le; linarith
      have c : (b + a) / 2 / √|a * b| = cosh x := by rw [ch, abs_of_pos ap, abs_of_pos bp]; ring
      rw [turn, ite_eq_right (not_lt.mpr p.le), ite_eq_right sq, ite_eq_left (by linarith), c, Real.arcosh_cosh x0]

/-- **Flat spacetime has nothing missing around a point.** Once round, the boosts add up to zero, where ordinary
    angles add up to a full turn. -/
theorem boosts_close (n : ℕ) (u v : ZMod (n + 1) → ℝ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (wedge : ∀ i, u i * v (i + 1) < u (i + 1) * v i) :
    ∑ i, turn ((u i * v i) * (u (i + 1) * v (i + 1))) ((u i * v (i + 1) + u (i + 1) * v i) / 2) = 0 := by
  rw [Finset.sum_congr rfl fun i _ => boost_is_difference _ _ _ _ (hu i) (hv i) (hu _) (hv _) (wedge i),
    Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod (n + 1))) fun i => log |u i / v i| / 2
end Turn

section Block

/-- A block with nothing lying exactly along light: it has volume, and so do its walls and triangles. -/
structure SolidWith (v : ℝ) (w : Fin 5 → Fin 5 → ℝ) : Prop where
  volume : v < 0
  walls : ∀ a, w a a ≠ 0
  angles : ∀ a b, a ≠ b → w a b ^ 2 ≠ w a a * w b b
  /-- Where walls turn by an angle, the plane between them is space, not time. -/
  spatial : ∀ a b, a ≠ b → w a b ^ 2 < w a a * w b b → 0 < w a a

/-- A block of spacetime, from its signed squared lengths: plus along space, minus along time. Negative `room` and
    `spatial` leave one direction of time. -/
abbrev Solid (s : Fin 5 → Fin 5 → ℝ) : Prop := SolidWith (room s) (wall s)

/-- The turn inside a block between two of its walls. -/
noncomputable def angle (s : Fin 5 → Fin 5 → ℝ) (a b : Fin 5) : ℝ := turn (wall s a a * wall s b b) (wall s a b)

/-- How an angle or boost of a block changes. -/
theorem angle_moves (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b)
    (sol : Solid (s 0)) (a b : Fin 5) (hab : a ≠ b) :
    HasDerivAt (fun t => angle (s t) a b) (√|wall (s 0) a a * wall (s 0) b b| /
      √|wall (s 0) a a * wall (s 0) b b - wall (s 0) a b ^ 2| *
      deriv (fun t => wall (s t) a b / √|wall (s t) a a * wall (s t) b b|) 0) 0 := by
  have dw := fun a b => wall_smooth s h a b
  have p0 : wall (s 0) a a * wall (s 0) b b ≠ 0 := mul_ne_zero (sol.walls a) (sol.walls b)
  have dp := (dw a a 0).mul (dw b b 0)
  refine turn_moves (fun t => wall (s t) a a * wall (s t) b b) (fun t => wall (s t) a b) _ dp.continuousAt
    (dw a b 0).continuousAt p0 (sol.angles a b hab) (DifferentiableAt.hasDerivAt ?_)
  exact (dw a b 0).div ((dp.abs p0).sqrt (abs_pos.mpr p0).ne') (Real.sqrt_pos.mpr (abs_pos.mpr p0)).ne'

/-- **Schläfli's identity with time in it.** For one block of spacetime, the changes of all its angles and boosts,
    weighted by area, cancel. -/
theorem schlafli_block (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b)
    (sym : ∀ t a b, s t a b = s t b a) (sol : Solid (s 0)) :
    ∑ a, ∑ b, (if a = b then 0 else
      √|wall (s 0) a a * wall (s 0) b b - wall (s 0) a b ^ 2| * deriv (fun t => angle (s t) a b) 0) = 0 := by
  have dw := fun a b => wall_smooth s h a b
  let c : Fin 5 → Fin 5 → ℝ → ℝ := fun a b t => wall (s t) a b / √|wall (s t) a a * wall (s t) b b|
  let u : Fin 5 → ℝ → ℝ := fun a t => √|wall (s t) a a|
  have ne : ∀ a, ∀ᶠ t in 𝓝 (0 : ℝ), wall (s t) a a ≠ 0 := fun a =>
    (dw a a).continuous.continuousAt.eventually_ne (sol.walls a)
  have pr : ∀ t a b, √|wall (s t) a a * wall (s t) b b| = u a t * u b t := fun t a b => by
    simp only [u]; rw [abs_mul, Real.sqrt_mul (abs_nonneg _)]
  have p0 : ∀ a b, wall (s 0) a a * wall (s 0) b b ≠ 0 := fun a b => mul_ne_zero (sol.walls a) (sol.walls b)
  have dc : ∀ a b, DifferentiableAt ℝ (c a b) 0 := fun a b =>
    (dw a b 0).div ((((dw a a 0).mul (dw b b 0)).abs (p0 a b)).sqrt (abs_pos.mpr (p0 a b)).ne')
      (Real.sqrt_pos.mpr (abs_pos.mpr (p0 a b))).ne'
  have du : ∀ a, DifferentiableAt ℝ (u a) 0 := fun a =>
    ((dw a a 0).abs (sol.walls a)).sqrt (abs_pos.mpr (sol.walls a)).ne'
  have key := closing_costs_nothing c u (fun a b => deriv (c a b) 0) (fun a => deriv (u a) 0) 0
    (fun a b => by simp only [c]; rw [wall_symm _ (sym 0) a b, mul_comm (wall (s 0) a a)])
    (fun a => by
      filter_upwards [eventually_all.mpr ne] with t ht
      have u0 : ∀ b, u b t ≠ 0 := fun b => (Real.sqrt_pos.mpr (abs_pos.mpr (ht b))).ne'
      have e : ∀ b, c a b t * u b t = (u a t)⁻¹ * wall (s t) b a := fun b => by
        simp only [c]; rw [pr t a b, wall_symm _ (sym t) a b]
        have := u0 a; have := u0 b; field_simp
      simp only [e, ← Finset.mul_sum, walls_close, mul_zero])
    (fun a b => (dc a b).hasDerivAt) (fun a => (du a).hasDerivAt)
  refine Eq.trans ?_ key
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases e : a = b
  · subst e
    have con : ∀ᶠ t in 𝓝 (0 : ℝ), c a a t = SignType.sign (wall (s 0) a a) := by
      rcases lt_or_gt_of_ne (sol.walls a) with n | p
      · filter_upwards [(dw a a).continuous.continuousAt.eventually_lt continuousAt_const n] with t ht
        simp only [c]
        rw [abs_mul_self, Real.sqrt_mul_self_eq_abs, abs_of_neg ht, div_neg, div_self ht.ne, sign_neg n]; simp
      · filter_upwards [continuousAt_const.eventually_lt (dw a a).continuous.continuousAt p] with t ht
        simp only [c]
        rw [abs_mul_self, Real.sqrt_mul_self_eq_abs, abs_of_pos ht, div_self ht.ne', sign_pos p]; simp
    have con' : c a a =ᶠ[𝓝 0] fun _ => (SignType.sign (wall (s 0) a a) : ℝ) := con
    simp [con'.deriv_eq]
  · have r : √|wall (s 0) a a * wall (s 0) b b - wall (s 0) a b ^ 2| ≠ 0 :=
      (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (sol.angles a b e).symm))).ne'
    rw [ite_eq_right e, (angle_moves s h sol a b e).deriv, pr 0 a b]
    field_simp
    rfl
end Block

section Truss
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- Signed squared distance between two nodes. Each strut carries one number q: its squared length in space, or minus
    its squared duration in time. -/
def gap (q : Sym2 V → ℝ) (x y : V) : ℝ := if x = y then 0 else q s(x, y)

theorem gap_symm (q : Sym2 V → ℝ) (x y : V) : gap q x y = gap q y x := by
  simp only [gap, eq_comm (a := x), Sym2.eq_swap (a := x)]

/-- One block's table of signed squared lengths. -/
def block (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (a b : Fin 5) : ℝ := gap q (B c a) (B c b)

/-- Size of a triangle, whether it lies in space or contains time. -/
noncomputable def hingeArea (q : Sym2 V → ℝ) (t : Finset V) : ℝ := √|area16 (gap q) t| / 4

/-- What the turns around a triangle add up to in flat spacetime: a full turn around a triangle that contains time,
    and nothing around a triangle in space, where the turns are boosts (`boosts_close`). -/
noncomputable def whole (q : Sym2 V → ℝ) (t : Finset V) : ℝ := if area16 (gap q) t < 0 then 2 * π else 0

/-- What is missing around a triangle, compared with flat spacetime. -/
noncomputable def missing (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (t : Finset V) : ℝ :=
  whole q t - (∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = t then angle (block B q c) a b else 0) / 2

/-- Strut numbers that build real blocks of spacetime. -/
def Real31 (B : C → Fin 5 ↪ V) : Set (Sym2 V → ℝ) := {q | ∀ c, Solid (block B q c)}

theorem block_symm (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (a b : Fin 5) :
    block B q c a b = block B q c b a := gap_symm _ _ _

theorem block_diag (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (a : Fin 5) : block B q c a a = 0 := by
  simp [block, gap]

theorem tri_area (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (a b : Fin 5) :
    area16 (gap q) (tri B c a b) = area16 (block B q c) (Finset.univ \ {a, b}) := by
  simp only [area16, tri, Finset.sum_map, block]

/-- The turn between two walls is an angle exactly when the triangle they share contains time. -/
theorem tri_room (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (h : Solid (block B q c)) (a b : Fin 5)
    (hab : a ≠ b) : 4 * (wall (block B q c) a a * wall (block B q c) b b - wall (block B q c) a b ^ 2)
      = room (block B q c) * area16 (gap q) (tri B c a b) := by
  have v := h.volume
  rw [tri_area]
  rw [room_eq] at v ⊢
  exact hinge_area _ (block_symm B q c) (block_diag B q c) (fun e => by rw [e] at v; simp at v) a b hab

theorem tri_area_ne (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (h : Solid (block B q c)) (a b : Fin 5)
    (hab : a ≠ b) : area16 (gap q) (tri B c a b) ≠ 0 := fun z => by
  have e := tri_room B q c h a b hab
  rw [z, mul_zero] at e
  exact h.angles a b hab (by linarith)

theorem tri_hingeArea (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (h : Solid (block B q c)) (a b : Fin 5)
    (hab : a ≠ b) : hingeArea q (tri B c a b) = (2 * √|room (block B q c)|)⁻¹ *
      √|wall (block B q c) a a * wall (block B q c) b b - wall (block B q c) a b ^ 2| := by
  have e := tri_room B q c h a b hab
  have f : |wall (block B q c) a a * wall (block B q c) b b - wall (block B q c) a b ^ 2|
      = |room (block B q c)| * (|area16 (gap q) (tri B c a b)| / 2 ^ 2) := by
    rw [← mul_div_assoc, ← abs_mul, ← e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
  rw [f, Real.sqrt_mul (abs_nonneg _), Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num), hingeArea]
  have := (Real.sqrt_pos.mpr (abs_pos.mpr h.volume.ne)).ne'
  field_simp; norm_num

theorem gap_smooth (q : Sym2 V → ℝ) (k : Sym2 V) (x y : V) :
    Differentiable ℝ fun t : ℝ => gap (Function.update q k (q k + t)) x y := by
  by_cases h : x = y
  · simp [gap, h]
  · simp only [gap, h, ite_false]
    by_cases e : s(x, y) = k
    · subst e; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne e]; fun_prop

theorem area_smooth (q : Sym2 V → ℝ) (k : Sym2 V) (t : Finset V) :
    Differentiable ℝ fun r : ℝ => area16 (gap (Function.update q k (q k + r))) t := by
  simp only [area16]
  exact (((Differentiable.fun_sum fun x _ => Differentiable.fun_sum fun y _ =>
    (gap_smooth q k x y).div_const 2)).pow 2).sub
    (Differentiable.fun_sum fun x _ => Differentiable.fun_sum fun y _ => (gap_smooth q k x y).pow 2)

/-- Small changes of the struts keep blocks real. -/
theorem real31_open (B : C → Fin 5 ↪ V) : IsOpen (Real31 B) := by
  have cs : ∀ c a b, Continuous fun q : Sym2 V → ℝ => block B q c a b := fun c a b => by
    by_cases h : B c a = B c b
    · simp only [block, gap, h, ite_true]; exact continuous_const
    · simp only [block, gap, h, ite_false]; fun_prop
  have ct : ∀ c, Continuous fun q : Sym2 V → ℝ => table (block B q c) := fun c => by
    refine continuous_matrix fun i j => ?_
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact (cs c a b).neg.div_const 2
  have cw : ∀ c a b, Continuous fun q : Sym2 V → ℝ => wall (block B q c) a b := fun c a b => by
    simp only [wall]; exact (ct c).matrix_adjugate.matrix_elem _ _
  have cr : ∀ c, Continuous fun q : Sym2 V → ℝ => room (block B q c) := fun c => by
    simp only [room_eq]; exact (ct c).matrix_det.neg
  have e : Real31 B = ⋂ c, ({q | room (block B q c) < 0} ∩
      ((⋂ a, {q | wall (block B q c) a a ≠ 0}) ∩ ⋂ a, ⋂ b, ⋂ _ : a ≠ b,
        ({q | wall (block B q c) a b ^ 2 ≠ wall (block B q c) a a * wall (block B q c) b b} ∩
          ({q | wall (block B q c) a a * wall (block B q c) b b < wall (block B q c) a b ^ 2} ∪
            {q | 0 < wall (block B q c) a a})))) := by
    ext q
    simp only [Real31, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
    exact forall_congr' fun c => ⟨fun h => ⟨h.volume, h.walls, fun a b n => ⟨h.angles a b n,
      (h.angles a b n).lt_or_gt.symm.imp_right (h.spatial a b n)⟩⟩, fun h => ⟨h.1, h.2.1, fun a b n => (h.2.2 a b n).1,
      fun a b n l => (h.2.2 a b n).2.resolve_left l.not_gt⟩⟩
  rw [e]
  exact isOpen_iInter_of_finite fun c => (isOpen_lt (cr c) continuous_const).inter
    ((isOpen_iInter_of_finite fun a => isOpen_ne_fun (cw c a a) continuous_const).inter
      (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
        (isOpen_ne_fun ((cw c a b).pow 2) ((cw c a a).mul (cw c b b))).inter
          ((isOpen_lt ((cw c a a).mul (cw c b b)) ((cw c a b).pow 2)).union (isOpen_lt continuous_const (cw c a a)))))

theorem hingeArea_smooth (B : C → Fin 5 ↪ V) (h : Hinge B) (k : Sym2 V) (q : Sym2 V → ℝ) (hq : q ∈ Real31 B) :
    DifferentiableAt ℝ (fun t => hingeArea (Function.update q k (q k + t)) h.1) 0 := by
  obtain ⟨t, c, a, b, hab, rfl⟩ := h
  have p : area16 (gap (Function.update q k (q k + 0))) (tri B c a b) ≠ 0 := by
    simpa using tri_area_ne B q c (hq c) a b hab
  exact (((area_smooth q k (tri B c a b) 0).abs p).sqrt (abs_pos.mpr p).ne').div_const 4

theorem turn_changes (B : C → Fin 5 ↪ V) (k : Sym2 V) (q : Sym2 V → ℝ) (hq : q ∈ Real31 B) (c : C) (a b : Fin 5)
    (hab : a ≠ b) : DifferentiableAt ℝ (fun t => angle (block B (Function.update q k (q k + t)) c) a b) 0 :=
  (angle_moves (fun t => block B (Function.update q k (q k + t)) c) (fun _ _ => gap_smooth q k _ _)
    (by simpa using hq c) a b hab).differentiableAt

/-- How what is missing changes with a strut. -/
theorem missing_moves (B : C → Fin 5 ↪ V) (h : Hinge B) (k : Sym2 V) (q : Sym2 V → ℝ) (hq : q ∈ Real31 B) :
    HasDerivAt (fun r => missing B (Function.update q k (q k + r)) h.1)
      (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then
        deriv (fun r => angle (block B (Function.update q k (q k + r)) c) a b) 0 else 0) / 2) 0 := by
  have p : area16 (gap (Function.update q k (q k + 0))) h.1 ≠ 0 := by
    obtain ⟨t, c, a, b, hab, rfl⟩ := h
    simpa using tri_area_ne B q c (hq c) a b hab
  have ca := (area_smooth q k h.1).continuous.continuousAt (x := 0)
  have w : (fun r => whole (Function.update q k (q k + r)) h.1) =ᶠ[𝓝 0]
      fun _ => whole (Function.update q k (q k + 0)) h.1 := by
    rcases lt_or_gt_of_ne p with n | n
    · filter_upwards [ca.eventually_lt continuousAt_const n] with r hr
      simp only [whole, hr, n, ite_true]
    · filter_upwards [continuousAt_const.eventually_lt ca n] with r hr
      simp only [whole, not_lt.mpr hr.le, not_lt.mpr n.le, ite_false]
  have w' := (hasDerivAt_const (0 : ℝ) (whole (Function.update q k (q k + 0)) h.1)).congr_of_eventuallyEq w
  rw [neg_div, ← zero_sub]
  refine w'.fun_sub (HasDerivAt.div_const ?_ 2)
  refine HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  by_cases e : a ≠ b ∧ tri B c a b = h.1
  · simp only [ite_eq_left e]; exact (turn_changes B k q hq c a b e.1).hasDerivAt
  · simp only [ite_eq_right e]; exact hasDerivAt_const _ _

/-- **Schläfli's identity for a whole truss of spacetime.** -/
theorem schlafli_truss (B : C → Fin 5 ↪ V) (k : Sym2 V) (q : Sym2 V → ℝ) (hq : q ∈ Real31 B) :
    ∑ h : Hinge B, hingeArea q h.1 * (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then
        deriv (fun r => angle (block B (Function.update q k (q k + r)) c) a b) 0 else 0) / 2) = 0 := by
  set D : C → Fin 5 → Fin 5 → ℝ := fun c a b =>
    deriv (fun r => angle (block B (Function.update q k (q k + r)) c) a b) 0 with hD
  have one : ∀ c, ∑ a, ∑ b, (if a ≠ b then hingeArea q (tri B c a b) * D c a b else 0) = 0 := fun c => by
    have sol := hq c
    have z := schlafli_block (fun t => block B (Function.update q k (q k + t)) c)
      (fun _ _ => gap_smooth q k _ _) (fun _ _ _ => block_symm _ _ _ _ _) (by simpa using sol)
    simp only [add_zero, Function.update_eq_self] at z
    refine Eq.trans ?_ ((congrArg ((2 * √|room (block B q c)|)⁻¹ * ·) z).trans (mul_zero _))
    show _ = _ * _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases e : a = b
    · simp [e]
    · simp only [e, ne_eq, not_false_eq_true, ite_true, ite_false]
      rw [tri_hingeArea B q c sol a b e, mul_assoc]
  have pick : ∀ c a b, ∑ h : Hinge B, hingeArea q h.1 * (if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0)
      = if a ≠ b then hingeArea q (tri B c a b) * D c a b else 0 := fun c a b => by
    by_cases e : a = b
    · simp [e]
    · rw [Finset.sum_eq_single ⟨tri B c a b, c, a, b, e, rfl⟩]
      · simp [e]
      · intro h _ hne
        have : tri B c a b ≠ h.1 := fun q => hne (Subtype.ext q.symm)
        simp [this]
      · simp
  have sw : ∑ h : Hinge B, hingeArea q h.1 * (∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (one c)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => pick c a b
  have : ∀ h : Hinge B, hingeArea q h.1 * (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) / 2)
      = -(1 / 2) * (hingeArea q h.1 * ∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) :=
    fun h => by ring
  rw [Finset.sum_congr rfl fun h _ => this h, ← Finset.mul_sum, sw, mul_zero]

/-- **Gravity on any truss of spacetime**, with a direction of time in every block. -/
noncomputable def trussSpacetime (B : C → Fin 5 ↪ V) : Regge4 (Sym2 V) (Hinge B) where
  admissible := Real31 B
  admissible_open := real31_open B
  area h q := hingeArea q h.1
  dArea h k q := deriv (fun t => hingeArea (Function.update q k (q k + t)) h.1) 0
  δ h q := missing B q h.1
  dδ h k q := -(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then
    deriv (fun r => angle (block B (Function.update q k (q k + r)) c) a b) 0 else 0) / 2
  hasDerivArea h k q hq := (hingeArea_smooth B h k q hq).hasDerivAt
  hasDerivδ h k q hq := missing_moves B h k q hq
  schlafli k q hq := schlafli_truss B k q hq

/-- **The full law of gravity with time in it.** The total action is stationary exactly when, for every strut, what is
    missing around each triangle, weighted by how the strut changes its area, adds up to −8πG times the push of
    matter. Struts may run through space or through time. -/
theorem full_gravity_in_time (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (hq : q ∈ Real31 B) (G : ℝ) (hG : 0 < G)
    (Sm : (Sym2 V → ℝ) → ℝ) (T : Sym2 V → ℝ)
    (hm : ∀ k, HasDerivAt (fun t => Sm (Function.update q k (q k + t))) (T k) 0) :
    (∀ k, HasDerivAt (fun t => (trussSpacetime B).action (Function.update q k (q k + t)) / (8 * π * G) +
      Sm (Function.update q k (q k + t))) 0 0) ↔
    ∀ k, ∑ h : Hinge B, deriv (fun t => hingeArea (Function.update q k (q k + t)) h.1) 0 * missing B q h.1
      = -(8 * π * G) * T k :=
  forall_congr' fun k => regge_einstein (trussSpacetime B) q hq k G (T k) hG Sm (hm k)
end Truss

section Exists

/-- The rational table of a block with corners on two slices of time: struts within a slice are +1, struts between
    slices are −1. -/
def twoSlices (f : Fin 5 → Bool) : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  Fin.cases (Fin.cases 0 (fun _ => 1) j) (fun a => Fin.cases 1 (fun b =>
    if a = b then 0 else if f a = f b then -1 / 2 else 1 / 2) j) i

/-- How many corners share a corner's slice. -/
def mates (f : Fin 5 → Bool) (a : Fin 5) : ℕ := (Finset.univ.filter fun b => f b = f a).card

/-- Its minors. -/
def twoWalls (f : Fin 5 → Bool) : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  let side (a : Fin 5) : ℚ := (9 - 2 * mates f a) / 16
  let own (a : Fin 5) : ℚ := if mates f a = 4 then 1 else if mates f a = 1 then -1 / 2 else
    if mates f a = 3 then 3 / 2 else 1
  let near (a : Fin 5) : ℚ := if mates f a = 4 then -3 / 8 else if mates f a = 3 then -7 / 8 else -11 / 8
  Fin.cases (Fin.cases (-1 / 8) (fun b => side b) j) (fun a => Fin.cases (side a) (fun b =>
    if a = b then own a else if f a = f b then near a else 1 / 8) j) i

/-- Which slice a corner is on, as a sign. -/
def side (f : Fin 5 → Bool) (a : Fin 5) : ℚ := if f a then 1 else -1

theorem side_sq (f : Fin 5 → Bool) (a : Fin 5) : side f a * side f a = 1 := by unfold side; split_ifs <;> norm_num

/-- The corners' part of the table: half of (one less the table of sides). -/
def corners (f : Fin 5 → Bool) : Matrix (Fin 5) (Fin 5) ℚ := (2⁻¹ : ℚ) • (1 - Matrix.vecMulVec (side f) (side f))

theorem corners_det (f : Fin 5 → Bool) : (corners f).det = -1 / 8 := by
  have : (1 - Matrix.vecMulVec (side f) (side f)).det = 1 - dotProduct (side f) (side f) := by
    rw [sub_eq_add_neg, ← Matrix.neg_vecMulVec, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [sub_eq_add_neg]
  rw [corners, Matrix.det_smul, this, dotProduct, Finset.sum_congr rfl fun a _ => side_sq f a]
  norm_num

/-- Taking a mix of the other columns from the first one clears it, all but its top. -/
def clear (f : Fin 5 → Bool) (i : Fin 6) : ℚ :=
  Fin.cases 1 (fun a => -2 * (1 - side f a * (∑ b, side f b) / 4)) i

theorem slices_corner (f : Fin 5 → Bool) (a b : Fin 5) : twoSlices f a.succ b.succ = corners f a b := by
  by_cases e : a = b
  · subst e; simp [twoSlices, corners, Matrix.vecMulVec_apply, side_sq]
  · cases h : f a <;> cases h' : f b <;> simp [twoSlices, corners, Matrix.vecMulVec_apply, side, e, h, h'] <;> norm_num

open scoped Matrix in
theorem clear_works (f : Fin 5 → Bool) :
    twoSlices f *ᵥ clear f = Pi.single 0 (-2 * (5 - (∑ b, side f b) ^ 2 / 4)) := by
  have sq1 : ∀ b, side f b ^ 2 = 1 := fun b => by rw [pow_two, side_sq]
  ext i
  refine Fin.cases ?_ (fun a => ?_) i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 5), Pi.single_eq_same]
    simp [twoSlices, clear, Fin.sum_univ_succ]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 5), slices_corner]
    have h0 : twoSlices f a.succ 0 = 1 := rfl
    have hc : ∀ b : Fin 5, clear f b.succ = -2 * (1 - side f b * (∑ b, side f b) / 4) := fun _ => rfl
    have c0 : clear f 0 = 1 := rfl
    rw [h0, c0, Finset.sum_congr rfl fun b _ => show corners f a b * clear f b.succ
      = -(if a = b then 1 - side f b * (∑ b, side f b) / 4 else 0)
        + (side f a * side f b - side f a * (∑ b, side f b) / 4) by
      rw [hc, corners, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
      split_ifs <;> simp only [smul_eq_mul] <;> linear_combination -side f a * (∑ b, side f b) / 4 * side_sq f b]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
    ring

open scoped Matrix in
/-- If M sends a column with top 1 to a column with only a top, c, then det M is c times M's first minor. -/
theorem det_of_clear {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (v : Fin (n + 1) → ℚ) (c : ℚ) (v0 : v 0 = 1)
    (h : M *ᵥ v = Pi.single 0 c) : M.det = c * (M.submatrix Fin.succ Fin.succ).det := by
  have h := congrFun (congrArg (M.adjugate *ᵥ ·) h) 0
  have minor : M.adjugate 0 0 = (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]; simp [Fin.succAbove_zero]
  simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, v0, minor, mul_comm] using h

/-- The size of a block between two slices, for every way of sharing out its corners. -/
theorem two_slices_det_eq (f : Fin 5 → Bool) : (twoSlices f).det = (5 - (∑ b, side f b) ^ 2 / 4) / 4 := by
  have minor : (twoSlices f).submatrix Fin.succ Fin.succ = corners f := Matrix.ext fun a b => slices_corner f a b
  rw [det_of_clear (twoSlices f) (clear f) _ rfl (clear_works f), minor, corners_det]
  ring

theorem two_slices_mul : ∀ f : Fin 5 → Bool, (∃ a b, f a ≠ f b) → 0 < (5 - (∑ b, side f b) ^ 2 / 4) / 4 ∧
    ∀ i j, (twoSlices f * twoWalls f) i j = if i = j then (5 - (∑ b, side f b) ^ 2 / 4) / 4 else 0 := by
  decide +kernel

theorem two_slices_det (f : Fin 5 → Bool) (hf : ∃ a b, f a ≠ f b) :
    0 < (twoSlices f).det ∧ twoSlices f * twoWalls f = (twoSlices f).det • 1 := by
  rw [two_slices_det_eq]
  refine ⟨(two_slices_mul f hf).1, Matrix.ext fun i j => ?_⟩
  rw [(two_slices_mul f hf).2 i j, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem two_walls_solid : ∀ f : Fin 5 → Bool, (∃ a b, f a ≠ f b) → (∀ a : Fin 5, twoWalls f a.succ a.succ ≠ 0) ∧
    ∀ a b : Fin 5, a ≠ b → twoWalls f a.succ b.succ ^ 2 ≠ twoWalls f a.succ a.succ * twoWalls f b.succ b.succ ∧
      (twoWalls f a.succ b.succ ^ 2 < twoWalls f a.succ a.succ * twoWalls f b.succ b.succ →
        0 < twoWalls f a.succ a.succ) := by
  decide +kernel

/-- Blocks between two slices of time are real. -/
theorem two_slices_real (f : Fin 5 → Bool) (hf : ∃ a b, f a ≠ f b) :
    Solid fun a b => if a = b then 0 else if f a = f b then 1 else -1 := by
  set s : Fin 5 → Fin 5 → ℝ := fun a b => if a = b then 0 else if f a = f b then 1 else -1 with hs
  obtain ⟨dQ, mQ⟩ := two_slices_det f hf
  obtain ⟨w1, w2⟩ := two_walls_solid f hf
  have hQ : table s = (twoSlices f).map (Rat.castHom ℝ) := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [table, twoSlices]
    · simp [table, twoSlices]
    · simp [table, twoSlices]
    · show -s a b / 2 = ((if a = b then 0 else if f a = f b then -1 / 2 else 1 / 2 : ℚ) : ℝ)
      simp only [hs]; split_ifs <;> norm_num
  have aQ : (twoSlices f).adjugate = twoWalls f := by
    have h1 : (twoSlices f).adjugate * (twoSlices f * twoWalls f) = (twoSlices f).det • twoWalls f := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
    rw [mQ, Matrix.mul_smul, mul_one] at h1
    exact smul_right_injective _ dQ.ne' h1
  have w : ∀ a b, wall s a b = ((twoWalls f a.succ b.succ : ℚ) : ℝ) := fun a b => by
    rw [wall, hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, aQ]; rfl
  refine ⟨?_, fun a => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · rw [room_eq, hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simpa using dQ
  · rw [w]; exact_mod_cast w1 a
  · rw [w, w, w]; exact_mod_cast (w2 a b hab).1
  · rw [w, w, w]; exact_mod_cast (w2 a b hab).2

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- **Spacetimes with time exist.** Put the nodes on slices of time so that every block has corners on exactly two
    slices. Struts of squared length +1 within a slice and −1 between slices then build real blocks everywhere. These
    are the blocks of causal dynamical triangulations. -/
theorem sliced_truss_exists (B : C → Fin 5 ↪ V) (slice : V → ℤ)
    (two : ∀ c, ∃ m n, m ≠ n ∧ (∀ a, slice (B c a) = m ∨ slice (B c a) = n) ∧
      (∃ a, slice (B c a) = m) ∧ ∃ a, slice (B c a) = n) :
    (Sym2.lift ⟨fun x y => if slice x = slice y then 1 else -1, fun x y => by simp only [eq_comm]⟩)
      ∈ (trussSpacetime B).admissible := by
  intro c
  obtain ⟨m, n, hmn, all, ⟨a, ha⟩, b, hb⟩ := two c
  have g := two_slices_real (fun a => decide (slice (B c a) = m)) ⟨a, b, by simp [ha, hb, hmn.symm]⟩
  convert g using 1
  funext x y
  simp only [block, gap, Sym2.lift_mk, EmbeddingLike.apply_eq_iff_eq]
  by_cases e : x = y
  · simp [e]
  · rcases all x with h | h <;> rcases all y with h' | h' <;> simp [e, h, h', hmn, hmn.symm]
end Exists
end SpacetimeGravity

end QTS

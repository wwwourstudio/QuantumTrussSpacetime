/-
  QTS · Falling
  Gravity acts back on matter.
  Section §86 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.MatterGravity

open Real Filter Topology

namespace QTS

/-! ## §86 Matter falls

In §85 matter makes gravity. Here gravity acts back: matter keeps its wave rule, but runs it on the
stretched struts.

* Stretching changes how stiff each strut is for the wave (`stiffness`) and how much each cell counts
  (`cell`). Around a mass at rest only the tick struts and the cells change (`newton_stretch`).
* The push on matter is the slope of the potential, exactly, node by node (`gravity_pushes`).
  Matter at rest and light are pushed in the ratio 1 : 2 at equal energy.
* The tone of a wave in a potential follows from the rule (`tone_solves`).
* A packet moves as its tone says. Then it falls (`fall_law`): matter at rest with acceleration
  −λ φ′/(1 − λM/4) (`rest_matter_falls`) and light crossing the slope with twice −λ φ′, up to the same
  kind of correction (`light_falls_double`). Such packets exist (`packet_exists`). Here λ is c² in strut and tick units.
* So mass drops out, except for the truss correction λM/4 (`nearly_alike`): heavier waves fall very
  slightly faster.

**What is assumed.** Matter runs the same rule on the stretched struts, to first order in the
stretching, with the potential at rest. Packets follow the ray rule: position changes as tone over
phase step, phase step as minus tone over position. That is the usual limit of wide packets, and it is
not derived here. The correction is for one elementary wave, not for a body made of many. -/

section Falling

/-- Stiffness factor of the struts in direction k. -/
noncomputable def stiffness (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (k : Fin 4) (x : Node) : ℝ :=
  1 + total w h x / 2 - w k * backward k (h k k) x

/-- Size factor of a cell. -/
noncomputable def cell (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (x : Node) : ℝ :=
  1 + total w h x / 2

/-- The wave rule of matter on stretched struts. -/
def Feels (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (M : ℝ) (q : Node → ℝ) : Prop :=
  ∀ x, ∑ k, back k (fun y => w k * stiffness w h k y * ahead k q y) x = M * cell w h x * q x

/-- With no gravity it is the old rule. -/
theorem feels_nothing (w : Fin 4 → ℝ) (M : ℝ) (q : Node → ℝ) :
    Feels w (fun _ _ => 0) M q ↔ ∀ x, wave w q x = M * q x := by
  have t : total w (fun _ _ => 0) = 0 := by simp [total]
  refine forall_congr' fun x => ?_
  simp only [stiffness, cell, t, wave_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
    Pi.zero_apply, zero_div, add_zero, mul_zero, sub_zero, mul_one]
  rw [Finset.sum_congr rfl fun k _ => show back k (fun y => w k * ahead k q y) x
    = w k * backL k (aheadL k q) x by simp only [back, backL, aheadL, LinearMap.coe_mk, AddHom.coe_mk]; ring]

theorem newton_total (lam : ℝ) (hl : lam ≠ 0) (φ : Node → ℝ) (x : Node) :
    total (lightWeights lam) (newtonStruts lam φ) x = -4 * φ x := by
  simp only [total, newtonStruts, ite_true, map_smul, backward_onward, Fin.sum_univ_four,
    lightWeights]
  simp; field_simp; ring

/-- Around a mass at rest, only the tick struts and the cells change for a wave. -/
theorem newton_stretch (lam : ℝ) (hl : lam ≠ 0) (φ : Node → ℝ) (k : Fin 4) (x : Node) :
    stiffness (lightWeights lam) (newtonStruts lam φ) k x = (if k = 0 then 1 - 4 * φ x else 1)
      ∧ cell (lightWeights lam) (newtonStruts lam φ) x = 1 - 2 * φ x := by
  rw [stiffness, cell, newton_total lam hl]
  refine ⟨?_, by ring⟩
  simp only [newtonStruts, ite_true, map_smul, backward_onward, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [lightWeights] <;> field_simp <;> ring

/-- The rule of matter around a mass at rest. -/
theorem felt_rule (lam : ℝ) (hl : lam ≠ 0) (M : ℝ) (φ q : Node → ℝ)
    (still : ∀ x, φ (x + step 0) = φ x) :
    Feels (lightWeights lam) (newtonStruts lam φ) M q ↔ ∀ x, wave (lightWeights lam) q x
      = M * (1 - 2 * φ x) * q x - 4 * φ x * (lam⁻¹ * back 0 (ahead 0 q) x) := by
  refine forall_congr' fun x => ?_
  have s : φ (x - Pi.single 0 1) = φ x := by
    have := still (x - Pi.single 0 1); rwa [step, sub_add_cancel, eq_comm] at this
  simp only [(newton_stretch lam hl φ _ _).1, (newton_stretch lam hl φ 0 x).2, wave_eq,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  simp only [back, backL, aheadL, LinearMap.coe_mk, AddHom.coe_mk, s, lightWeights]
  simp
  constructor <;> intro h <;> linarith

/-! ### The push -/

/-- Whatever pushes a wave changes its energy and momentum like this. -/
theorem push_law (w : Fin 4 → ℝ) (g q : Node → ℝ) (rule : ∀ x, wave w q x = g x) (j : Fin 4)
    (x : Node) : ∑ i, w i * back i (matter q i j) x = q (x + step j) * g x - q x * g (x + step j) := by
  have r : ∀ y, ∑ i, w i * (q (y + step i) + q (y - step i)) = g y + 2 * (∑ i, w i) * q y := fun y => by
    have h := rule y
    rw [wave_eq] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← h, mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [backL, aheadL, LinearMap.coe_mk, AddHom.coe_mk, back, ahead, step, sub_add_cancel]
    ring
  have e : ∀ i, w i * back i (matter q i j) x
      = q (x + step j) * (w i * (q (x + step i) + q (x - step i)))
        - q x * (w i * (q (x + step j + step i) + q (x + step j - step i))) := fun i => by
    have h1 : x - Pi.single i 1 + step i = x := sub_add_cancel _ _
    have h2 : x - Pi.single i 1 + step j = x + step j - step i := by simp only [step]; abel
    simp only [back, matter, h1, h2, add_right_comm x (step i) (step j)]
    simp only [step]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, r]
  ring

/-- Gravity pushes on matter with the slope of the potential, exactly. Ω² = 2(1 − cos ω)/λ is the
    squared tone. At rest Ω² = M, which gives 2M; for light M = 0, which gives 4Ω², twice as much. -/
theorem gravity_pushes (lam : ℝ) (hl : lam ≠ 0) (M ω δ : ℝ) (φ f : Node → ℝ)
    (still : ∀ x, φ (x + step 0) = φ x) (rest : ∀ x, f (x + step 0) = f x)
    (rule : Feels (lightWeights lam) (newtonStruts lam φ) M fun y => cos (ω * y 0 + δ) * f y)
    (j : Fin 4) (x : Node) : let q := fun y : Node => cos (ω * y 0 + δ) * f y
    ∑ i, lightWeights lam i * back i (matter q i j) x
      = -(4 * (2 * (1 - cos ω) / lam) - 2 * M) * ahead j φ x * (q x * q (x + step j)) := by
  intro q
  have swing : ∀ y, back 0 (ahead 0 q) y = -(2 * (1 - cos ω)) * q y := fun y => by
    have r1 : f (y - Pi.single 0 1) = f y := by
      have := rest (y - Pi.single 0 1); rwa [step, sub_add_cancel, eq_comm] at this
    have r2 : f (y + Pi.single 0 1) = f y := rest y
    have c1 : ω * (((y + Pi.single 0 1 : Node) 0 : ℤ) : ℝ) + δ = (ω * y 0 + δ) + ω := by simp; ring
    have c2 : ω * (((y - Pi.single 0 1 : Node) 0 : ℤ) : ℝ) + δ = (ω * y 0 + δ) - ω := by simp; ring
    simp only [back, ahead, q, sub_add_cancel, r1, r2, c1, c2, cos_add _ ω, cos_sub _ ω]
    ring
  rw [push_law _ _ q ((felt_rule lam hl M φ q still).mp rule) j x]
  simp only [swing, ahead]
  simp only [step]
  field_simp
  ring

/-! ### The tone of a wave in a potential -/

/-- Share of the largest possible tone, in potential p. B is the bending across the slope, k the phase
    step along it. -/
noncomputable def toneShare (lam M B k p : ℝ) : ℝ :=
  lam * (B + 2 * (1 - cos k) + M * (1 - 2 * p)) / (4 * (1 - 4 * p))

/-- The tone: phase per tick. -/
noncomputable def tone (lam M B k p : ℝ) : ℝ := arccos (1 - 2 * toneShare lam M B k p)

/-- A plane wave with this tone obeys the rule of matter in a level potential p. -/
theorem tone_solves (lam : ℝ) (hl : lam ≠ 0) (M A δ p : ℝ) (hp : p ≠ 1 / 4) (θ : Fin 4 → ℝ)
    (h0 : 0 ≤ toneShare lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p)
    (h1 : toneShare lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p ≤ 1)
    (ht : θ 0 = tone lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p) :
    Feels (lightWeights lam) (newtonStruts lam fun _ => p) M (planeWave A δ θ) := by
  have hp' : 1 - 4 * p ≠ 0 := fun h => hp (by linarith)
  have hc : cos (θ 0) = 1 - 2 * toneShare lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p := by
    rw [ht, tone, cos_arccos (by linarith) (by linarith)]
  have dd : ∀ (i : Fin 4) (x : Node), back i (ahead i (planeWave A δ θ)) x
      = -(2 * (1 - cos (θ i))) * planeWave A δ θ x := fun i x => by
    have a := planeWave_step A δ θ x i
    have b := planeWave_step A δ θ (x - Pi.single i 1) i
    have c : planeWave A δ θ (x - Pi.single i 1) = A * cos (∑ k, θ k * x k + δ - θ i) := by
      have : ∑ k, θ k * (((x - Pi.single i 1 : Node) k : ℤ) : ℝ) = ∑ k, θ k * x k - θ i := by
        simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
      rw [planeWave, this]; congr 2; ring
    simp only [step] at a
    simp only [back, ahead, sub_add_cancel, a, c, cos_add _ (θ i), cos_sub _ (θ i)]
    rw [planeWave]
    ring
  rw [felt_rule lam hl M _ _ fun _ => rfl]
  intro x
  rw [wave_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  have key : 4 * (1 - 4 * p) * toneShare lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p
      = lam * (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3)) + 2 * (1 - cos (θ 1)) + M * (1 - 2 * p)) := by
    rw [toneShare]; field_simp
  generalize toneShare lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p = R at key hc
  simp only [backL, aheadL, LinearMap.coe_mk, AddHom.coe_mk, dd, hc, lightWeights]
  simp
  field_simp
  linear_combination planeWave A δ θ x * key

/-! ### Falling -/

theorem arccos_share (f : ℝ → ℝ) (f' x : ℝ) (d : HasDerivAt f f' x) (h0 : 0 < f x) (h1 : f x < 1) :
    HasDerivAt (fun y => arccos (1 - 2 * f y)) (f' / √(f x * (1 - f x))) x := by
  have hs : 0 < f x * (1 - f x) := mul_pos h0 (by linarith)
  have hq : √(1 - (1 - 2 * f x) ^ 2) = 2 * √(f x * (1 - f x)) := by
    rw [show 1 - (1 - 2 * f x) ^ 2 = 2 ^ 2 * (f x * (1 - f x)) by ring, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num)]
  have e : HasDerivAt (fun y => 1 - 2 * f y) (-(2 * f')) x := (d.const_mul 2).const_sub 1
  have a := HasDerivAt.comp (h₂ := arccos) (h := fun y => 1 - 2 * f y) x
    (hasDerivAt_arccos (by linarith) (by linarith)) e
  rw [hq] at a
  refine HasDerivAt.congr_deriv a ?_
  have := (sqrt_pos.mpr hs).ne'
  field_simp

/-- How the tone changes with the phase step: the speed of a packet. -/
theorem tone_speed (lam M B k p : ℝ) (h0 : 0 < toneShare lam M B k p)
    (h1 : toneShare lam M B k p < 1) :
    HasDerivAt (fun k => tone lam M B k p) (sin k * (lam / (2 * (1 - 4 * p)
      * √(toneShare lam M B k p * (1 - toneShare lam M B k p))))) k := by
  have c : HasDerivAt (fun k => B + 2 * (1 - cos k) + M * (1 - 2 * p)) (2 * sin k) k :=
    ((((hasDerivAt_cos k).const_sub 1).const_mul 2).const_add B |>.add_const _).congr_deriv (by ring)
  have d : HasDerivAt (fun k => toneShare lam M B k p) (lam * (2 * sin k) / (4 * (1 - 4 * p))) k :=
    (c.const_mul lam).div_const _
  refine (arccos_share _ _ k d h0 h1).congr_deriv ?_
  generalize √(toneShare lam M B k p * (1 - toneShare lam M B k p)) = r
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- How the tone changes with the potential, taken where the potential is zero. -/
theorem tone_slope (lam M B k : ℝ) (h0 : 0 < toneShare lam M B k 0) (h1 : toneShare lam M B k 0 < 1) :
    HasDerivAt (fun p => tone lam M B k p) ((4 * toneShare lam M B k 0 - lam * M / 2)
      / √(toneShare lam M B k 0 * (1 - toneShare lam M B k 0))) 0 := by
  have n : HasDerivAt (fun p => lam * (B + 2 * (1 - cos k) + M * (1 - 2 * p))) (-(2 * lam * M)) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 1).const_mul M |>.const_add _
      |>.const_mul lam).congr_deriv (by ring)
  have m : HasDerivAt (fun p : ℝ => 4 * (1 - 4 * p)) (-16) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul 4).const_sub 1 |>.const_mul 4).congr_deriv (by norm_num)
  have d : HasDerivAt (fun p => toneShare lam M B k p) (4 * toneShare lam M B k 0 - lam * M / 2) 0 :=
    (n.fun_div m (by norm_num)).congr_deriv (by rw [toneShare]; ring)
  exact arccos_share _ _ 0 d h0 h1

/-- A packet near time t: place X along the slope and phase step K, moving as its tone says in the
    potential φ. -/
structure Packet (lam M B : ℝ) (φ : ℝ → ℝ) (X K : ℝ → ℝ) (t : ℝ) : Prop where
  move : ∀ᶠ u in 𝓝 t, HasDerivAt X (deriv (fun k => tone lam M B k (φ (X u))) (K u)) u
  turn : ∀ᶠ u in 𝓝 t, HasDerivAt K (-deriv (fun x => tone lam M B (K u) (φ x)) (X u)) u

/-- Falling packets exist: on an even slope s, a wave can start from rest at zero potential. -/
theorem packet_exists (lam M B s t : ℝ) (h0 : 0 < lam * (B + M) / 4) (h1 : lam * (B + M) / 4 < 1) :
    ∃ X K, Packet lam M B (fun x => s * x) X K t ∧ X t = 0 ∧ K t = 0 := by
  let F : ℝ × ℝ → ℝ := fun y => tone lam M B y.2 (s * y.1)
  have hR : toneShare lam M B 0 (s * 0) = lam * (B + M) / 4 := by rw [toneShare, cos_zero]; ring
  have cF : ContDiffAt ℝ 2 F (0, 0) := by
    have n : ContDiffAt ℝ 2 (fun y : ℝ × ℝ =>
        lam * (B + 2 * (1 - cos y.2) + M * (1 - 2 * (s * y.1)))) (0, 0) := by fun_prop
    have m : ContDiffAt ℝ 2 (fun y : ℝ × ℝ => 4 * (1 - 4 * (s * y.1))) (0, 0) := by fun_prop
    have sh : ContDiffAt ℝ 2 (fun y : ℝ × ℝ => 1 - 2 * toneShare lam M B y.2 (s * y.1)) (0, 0) :=
      contDiffAt_const.sub (contDiffAt_const.mul (n.fun_div m (by norm_num)))
    refine ContDiffAt.comp (g := arccos) (0, 0) (contDiffAt_arccos ?_ ?_) sh
    · simp only [hR]; linarith
    · simp only [hR]; linarith
  let V : ℝ × ℝ → ℝ × ℝ := fun y => (fderiv ℝ F y (0, 1), -fderiv ℝ F y (1, 0))
  have cV : ContDiffAt ℝ 1 V (0, 0) := by
    have d : ContDiffAt ℝ 1 (fderiv ℝ F) (0, 0) := cF.fderiv_right (by norm_num)
    exact (d.clm_apply contDiffAt_const).prodMk (d.clm_apply contDiffAt_const).neg
  obtain ⟨α, hα, ε, hε, h⟩ := cV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  have near : ∀ᶠ u in 𝓝 t, HasDerivAt α (V (α u)) u :=
    Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) h
  have good : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ F (α u) := by
    have e := (cF.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
    rw [← hα] at e
    exact near.self_of_nhds.continuousAt.eventually e
  refine ⟨fun u => (α u).1, fun u => (α u).2, ⟨?_, ?_⟩, by simp [hα], by simp [hα]⟩
  · filter_upwards [near, good] with u a b
    have p : HasDerivAt (fun k => F ((α u).1, k)) (fderiv ℝ F (α u) (0, 1)) (α u).2 :=
      HasFDerivAt.comp_hasDerivAt (f := fun k => ((α u).1, k)) _ b.hasFDerivAt
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    exact (hasFDerivAt_fst.comp_hasDerivAt u a).congr_deriv p.deriv.symm
  · filter_upwards [near, good] with u a b
    have p : HasDerivAt (fun x => F (x, (α u).2)) (fderiv ℝ F (α u) (1, 0)) (α u).1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun x => (x, (α u).2)) _ b.hasFDerivAt
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    exact (hasFDerivAt_snd.comp_hasDerivAt u a).congr_deriv (congrArg Neg.neg p.deriv.symm)

/-- **Falling.** When a packet is not moving along the slope, its acceleration is the slope times
    λ (2 − (λM/4)/R)/(1 − R), downhill, where R is its share of the largest tone. -/
theorem fall_law (lam M B : ℝ) (φ X K : ℝ → ℝ) (t : ℝ) (P : Packet lam M B φ X K t) (s : ℝ)
    (slope : HasDerivAt φ s (X t)) (level : φ (X t) = 0) (turning : K t = 0)
    (h0 : 0 < lam * (B + M) / 4) (h1 : lam * (B + M) / 4 < 1) :
    HasDerivAt (deriv X) (-(lam * s) * (2 - lam * M / 4 / (lam * (B + M) / 4))
      / (1 - lam * (B + M) / 4)) t := by
  have hR : toneShare lam M B (K t) (φ (X t)) = lam * (B + M) / 4 := by
    rw [turning, level, toneShare, cos_zero]; ring
  set R := lam * (B + M) / 4 with hRdef
  have hs : 0 < R * (1 - R) := mul_pos h0 (by linarith)
  have dφ : HasDerivAt (fun u => φ (X u)) (s * _) t := slope.comp t P.move.self_of_nhds
  have dK := P.turn.self_of_nhds
  have kick : deriv (fun x => tone lam M B (K t) (φ x)) (X t) = (4 * R - lam * M / 2) / √(R * (1 - R)) * s := by
    have h := hR; rw [level] at h
    have a := tone_slope lam M B (K t) (by rw [h]; exact h0) (by rw [h]; exact h1)
    rw [h, ← level] at a
    exact (a.comp (X t) slope).deriv
  rw [kick] at dK
  have dS : DifferentiableAt ℝ (fun u => toneShare lam M B (K u) (φ (X u))) t := by
    have d1 := dφ.differentiableAt
    have d2 := dK.differentiableAt
    have n : DifferentiableAt ℝ (fun u => lam * (B + 2 * (1 - cos (K u)) + M * (1 - 2 * φ (X u)))) t :=
      ((((d2.cos.const_sub 1).const_mul 2).const_add B).fun_add
        (((d1.const_mul 2).const_sub 1).const_mul M)).const_mul lam
    have m : DifferentiableAt ℝ (fun u => 4 * (1 - 4 * φ (X u))) t :=
      ((d1.const_mul 4).const_sub 1).const_mul 4
    exact n.fun_div m (by rw [level]; norm_num)
  have near0 : ∀ᶠ u in 𝓝 t, 0 < toneShare lam M B (K u) (φ (X u)) :=
    dS.continuousAt.eventually (lt_mem_nhds (by simpa only [hR] using h0))
  have near1 : ∀ᶠ u in 𝓝 t, toneShare lam M B (K u) (φ (X u)) < 1 :=
    dS.continuousAt.eventually (gt_mem_nhds (by simpa only [hR] using h1))
  have speed : deriv X =ᶠ[𝓝 t] fun u => sin (K u) * (lam / (2 * (1 - 4 * φ (X u))
      * √(toneShare lam M B (K u) (φ (X u)) * (1 - toneShare lam M B (K u) (φ (X u)))))) := by
    filter_upwards [P.move, near0, near1] with u m a b
    rw [m.deriv, (tone_speed lam M B (K u) (φ (X u)) a b).deriv]
  have dG : DifferentiableAt ℝ (fun u => lam / (2 * (1 - 4 * φ (X u))
      * √(toneShare lam M B (K u) (φ (X u)) * (1 - toneShare lam M B (K u) (φ (X u)))))) t := by
    have d1 := dφ.differentiableAt
    have d3 : DifferentiableAt ℝ (fun u => √(toneShare lam M B (K u) (φ (X u))
        * (1 - toneShare lam M B (K u) (φ (X u))))) t :=
      (dS.fun_mul (dS.const_sub 1)).sqrt (by simp only [hR]; exact hs.ne')
    have d4 : DifferentiableAt ℝ (fun u => 2 * (1 - 4 * φ (X u))) t :=
      ((d1.const_mul 4).const_sub 1).const_mul 2
    refine (differentiableAt_const lam).fun_div (d4.fun_mul d3) ?_
    rw [hR, level]
    have := (sqrt_pos.mpr hs).ne'
    simpa using this
  refine HasDerivAt.congr_of_eventuallyEq ?_ speed
  refine ((dK.sin).mul dG.hasDerivAt).congr_deriv ?_
  have hR0 := hR
  rw [turning, level] at hR0
  rw [turning, sin_zero, cos_zero, level, hR0]
  have q : √(R * (1 - R)) * √(R * (1 - R)) = R * (1 - R) := mul_self_sqrt hs.le
  have n := (sqrt_pos.mpr hs).ne'
  have r1 : 1 - R ≠ 0 := by linarith
  have r0 := h0.ne'
  rw [zero_mul, add_zero, one_mul, mul_zero, sub_zero, mul_one]
  calc _ = -(lam * s) * (2 * R - lam * M / 4) / (√(R * (1 - R)) * √(R * (1 - R))) := by
        field_simp; ring
    _ = _ := by rw [q]; field_simp

/-- Matter at rest falls with the slope of the potential. Its mass enters only through the truss
    correction λM/4. -/
theorem rest_matter_falls (lam M : ℝ) (φ X K : ℝ → ℝ) (t : ℝ) (P : Packet lam M 0 φ X K t) (s : ℝ)
    (slope : HasDerivAt φ s (X t)) (level : φ (X t) = 0) (turning : K t = 0)
    (h0 : 0 < lam * M / 4) (h1 : lam * M / 4 < 1) :
    HasDerivAt (deriv X) (-(lam * s) / (1 - lam * M / 4)) t := by
  have := fall_law lam M 0 φ X K t P s slope level turning (by rwa [zero_add]) (by rwa [zero_add])
  rw [zero_add, div_self h0.ne'] at this
  exact this.congr_deriv (by ring)

/-- Light crossing the slope falls twice as fast, up to its own truss correction. -/
theorem light_falls_double (lam B : ℝ) (φ X K : ℝ → ℝ) (t : ℝ) (P : Packet lam 0 B φ X K t) (s : ℝ)
    (slope : HasDerivAt φ s (X t)) (level : φ (X t) = 0) (turning : K t = 0)
    (h0 : 0 < lam * B / 4) (h1 : lam * B / 4 < 1) :
    HasDerivAt (deriv X) (-(2 * (lam * s)) / (1 - lam * B / 4)) t := by
  have := fall_law lam 0 B φ X K t P s slope level turning (by rwa [add_zero]) (by rwa [add_zero])
  rw [add_zero] at this
  exact this.congr_deriv (by ring)

/-- Everything falls alike, up to twice the truss correction. -/
theorem nearly_alike (a μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1 / 2) : |a / (1 - μ) - a| ≤ 2 * μ * |a| := by
  have hp : 0 < 1 - μ := by linarith
  have e : a / (1 - μ) - a = a * (μ / (1 - μ)) := by field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (div_nonneg h0 hp.le), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg a)
  rw [div_le_iff₀ hp]; nlinarith

end Falling

end QTS

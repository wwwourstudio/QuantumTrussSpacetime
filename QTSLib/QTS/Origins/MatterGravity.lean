/-
  QTS · MatterGravity
  The energy and momentum of matter on the truss are the source of gravity.
  Section §85 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.Electromagnetism

open Real Filter Topology

namespace QTS

/-! ## §85 Matter makes gravity

§69 showed that gravity accepts only a source that is conserved. This section finds one: matter
itself. Everything is exact on the truss, with ticks and struts, not only for long waves.

**Matter.** Let q be any wave on the truss, with or without mass. Its energy and momentum are
S(i, j) = q(x+i) q(x+j) − q(x) q(x+i+j).

* S is symmetric (`matter_symm`) and exactly conserved (`matter_conserved`).
* A plane wave has S = A² sin θᵢ sin θⱼ (`matter_plane_wave`): energy and momentum, with the sines
  that a truss brings. Its energy is never negative (`plane_wave_energy`).
* Matter at rest has energy and no momentum (`matter_at_rest`).

**Gravity.** `bend` is Einstein's linear rule written with differences along struts.

* Relabelling changes nothing (`relabelling_invisible`).
* It is conserved whatever the strut lengths do (`bend_conserved`). So it can only answer to a
  conserved source (`only_conserved_sources`), and matter is one.
* A field at rest gives Newton's law on the struts (`newton_on_truss`), and the energy of matter at
  rest is what pulls (`energy_attracts`).

**What is assumed.** Gravity couples to S and nothing else, with a strength κ that is not predicted.
S is fixed only up to terms that are conserved by themselves. Gravity does not act back on matter
here, and gravity's own energy is left out, so this is still weak gravity. For matter at rest only
the time part of the law is compared with Newton; its internal stresses are not solved for. -/

section MatterGravity

/-- One strut onward in direction i. -/
def step (i : Fin 4) : Node := Pi.single i 1

/-- Differences as linear maps. -/
def aheadL (i : Fin 4) : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) where
  toFun := ahead i
  map_add' f g := by funext x; simp only [ahead, Pi.add_apply]; ring
  map_smul' c f := by funext x; simp only [ahead, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def backL (i : Fin 4) : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) where
  toFun := back i
  map_add' f g := by funext x; simp only [back, Pi.add_apply]; ring
  map_smul' c f := by funext x; simp only [back, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Moving a field by one strut, either way. -/
def onward (i : Fin 4) : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) where
  toFun f x := f (x + step i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def backward (i : Fin 4) : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) where
  toFun f x := f (x - step i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem aheadL_comm (i j : Fin 4) (f : Node → ℝ) : aheadL i (aheadL j f) = aheadL j (aheadL i f) :=
  funext (ahead_comm i j f)
theorem backL_aheadL (i j : Fin 4) (f : Node → ℝ) : backL i (aheadL j f) = aheadL j (backL i f) :=
  funext (back_ahead i j f)
theorem backL_comm (i j : Fin 4) (f : Node → ℝ) : backL i (backL j f) = backL j (backL i f) :=
  funext (back_comm i j f)
theorem backL_onward (i : Fin 4) (f : Node → ℝ) : backL i (onward i f) = aheadL i f := by
  funext x; simp [backL, back, onward, aheadL, ahead, step]
theorem backward_aheadL (i : Fin 4) (f : Node → ℝ) : backward i (aheadL i f) = backL i f := by
  funext x; simp [backL, back, backward, aheadL, ahead, step]
theorem backward_onward (i : Fin 4) (f : Node → ℝ) : backward i (onward i f) = f := by
  funext x; simp [backward, onward]

/-- The wave rule as a map: weighted double differences. Light has w = (−1/λ, 1, 1, 1). -/
def wave (w : Fin 4 → ℝ) : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) := ∑ k, w k • (backL k ∘ₗ aheadL k)

theorem wave_eq (w : Fin 4 → ℝ) (f : Node → ℝ) : wave w f = ∑ k, w k • backL k (aheadL k f) := by
  simp [wave, Fin.sum_univ_four]

theorem wave_aheadL (w : Fin 4 → ℝ) (i : Fin 4) (f : Node → ℝ) :
    wave w (aheadL i f) = aheadL i (wave w f) := by
  simp only [wave_eq, map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [aheadL_comm k i, backL_aheadL]

theorem wave_backL (w : Fin 4 → ℝ) (i : Fin 4) (f : Node → ℝ) :
    wave w (backL i f) = backL i (wave w f) := by
  simp only [wave_eq, map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [← backL_aheadL, backL_comm]

/-! ### Matter -/

/-- Energy and momentum of a wave on the truss. -/
def matter (q : Node → ℝ) (i j : Fin 4) (x : Node) : ℝ :=
  q (x + step i) * q (x + step j) - q x * q (x + step i + step j)

theorem matter_symm (q : Node → ℝ) (i j : Fin 4) (x : Node) : matter q i j x = matter q j i x := by
  simp only [matter, add_right_comm x (step i) (step j)]; ring

/-- The energy and momentum of matter are conserved exactly, for any weights and any mass. -/
theorem matter_conserved (w : Fin 4 → ℝ) (M : ℝ) (q : Node → ℝ)
    (rule : ∀ x, wave w q x = M * q x) (j : Fin 4) (x : Node) :
    ∑ i, w i * back i (matter q i j) x = 0 := by
  have r : ∀ y, ∑ i, w i * (q (y + step i) + q (y - step i)) = (M + 2 * ∑ i, w i) * q y := fun y => by
    have h := rule y
    rw [wave_eq] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [add_mul, ← h, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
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

/-- A plane wave of height A with phase steps θ. -/
noncomputable def planeWave (A δ : ℝ) (θ : Fin 4 → ℝ) (x : Node) : ℝ := A * cos (∑ k, θ k * x k + δ)

theorem planeWave_step (A δ : ℝ) (θ : Fin 4 → ℝ) (x : Node) (i : Fin 4) :
    planeWave A δ θ (x + step i) = A * cos (∑ k, θ k * x k + δ + θ i) := by
  have : ∑ k, θ k * ((x + step i) k : ℝ) = ∑ k, θ k * x k + θ i := by
    simp [step, mul_add, Finset.sum_add_distrib, Pi.single_apply]
  rw [planeWave, this]; congr 2; ring

/-- A plane wave carries energy and momentum A² sin θᵢ sin θⱼ, the same everywhere. -/
theorem matter_plane_wave (A δ : ℝ) (θ : Fin 4 → ℝ) (i j : Fin 4) (x : Node) :
    matter (planeWave A δ θ) i j x = A ^ 2 * (sin (θ i) * sin (θ j)) := by
  have two : planeWave A δ θ (x + step i + step j)
      = A * cos (∑ k, θ k * x k + δ + θ i + θ j) := by
    have : ∑ k, θ k * ((x + step i + step j) k : ℝ) = ∑ k, θ k * x k + θ i + θ j := by
      simp [step, mul_add, Finset.sum_add_distrib, Pi.single_apply]
    rw [planeWave, this]; congr 2; ring
  rw [matter, two, planeWave_step, planeWave_step, planeWave]
  set a := ∑ k, θ k * (x k : ℝ) + δ
  rw [cos_add (a + θ i), cos_add a (θ i), cos_add a (θ j), sin_add a (θ i)]
  linear_combination A ^ 2 * (sin (θ i) * sin (θ j)) * sin_sq_add_cos_sq a

/-- The energy of a plane wave is never negative. -/
theorem plane_wave_energy (A δ : ℝ) (θ : Fin 4 → ℝ) (x : Node) :
    0 ≤ matter (planeWave A δ θ) 0 0 x := by
  rw [matter_plane_wave]; nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg (sin (θ 0)))]

/-- Matter at rest, swinging with phase ω per tick in the shape f, has energy sin²ω · f² and no
    momentum. -/
theorem matter_at_rest (ω δ : ℝ) (f : Node → ℝ) (still : ∀ x, f (x + step 0) = f x) (x : Node) :
    let q := fun y : Node => cos (ω * y 0 + δ) * f y
    matter q 0 0 x = sin ω ^ 2 * f x ^ 2 ∧ ∀ j, j ≠ 0 → matter q 0 j x = 0 := by
  have t1 : ((x + step 0) 0 : ℝ) = x 0 + 1 := by simp [step]
  have a1 : ω * ((x 0 : ℝ) + 1) + δ = (ω * x 0 + δ) + ω := by ring
  refine ⟨?_, fun j hj => ?_⟩
  · have t2 : ((x + step 0 + step 0) 0 : ℝ) = x 0 + 1 + 1 := by simp [step]
    have a2 : ω * ((x 0 : ℝ) + 1 + 1) + δ = (ω * x 0 + δ) + ω + ω := by ring
    simp only [matter, still, t1, t2, a1, a2]
    rw [cos_add (ω * x 0 + δ + ω) ω, cos_add (ω * x 0 + δ) ω, sin_add (ω * x 0 + δ) ω]
    linear_combination sin ω ^ 2 * f x ^ 2 * sin_sq_add_cos_sq (ω * x 0 + δ)
  · have t3 : ((x + step j) 0 : ℝ) = x 0 := by simp [step, hj.symm]
    have t4 : ((x + step 0 + step j) 0 : ℝ) = x 0 + 1 := by simp [step, hj.symm]
    have s : f (x + step 0 + step j) = f (x + step j) := by rw [add_right_comm, still]
    simp only [matter, still, s, t1, t3, t4]; ring

/-! ### Gravity on the struts -/

/-- Net difference of the strut field, and its trace. -/
def netFlow (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (j : Fin 4) : Node → ℝ :=
  ∑ k, w k • backL k (h k j)

def total (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) : Node → ℝ :=
  ∑ k, w k • backward k (h k k)

/-- Curvature left at a node. -/
def knot (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) : Node → ℝ :=
  (∑ k, w k • backL k (netFlow w h k)) - wave w (total w h)

/-- Einstein's linear rule, written with differences along struts. -/
noncomputable def bend (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (i j : Fin 4) : Node → ℝ :=
  wave w (h i j) - aheadL i (netFlow w h j) - aheadL j (netFlow w h i) + aheadL i (aheadL j (total w h))
    + if i = j then (w i)⁻¹ • onward i (knot w h) else 0

/-- Moving nodes changes strut lengths and no curvature. -/
theorem relabelling_invisible (w : Fin 4 → ℝ) (ξ : Fin 4 → Node → ℝ) (i j : Fin 4) :
    bend w (fun i j => aheadL i (ξ j) + aheadL j (ξ i)) i j = 0 := by
  set d : Node → ℝ := ∑ k, w k • backL k (ξ k) with hd
  have flow : ∀ j, netFlow w (fun i j => aheadL i (ξ j) + aheadL j (ξ i)) j
      = wave w (ξ j) + aheadL j d := fun j => by
    simp only [netFlow, map_add, smul_add, Finset.sum_add_distrib, wave_eq, hd, map_sum, map_smul,
      backL_aheadL _ j]
  have tot : total w (fun i j => aheadL i (ξ j) + aheadL j (ξ i)) = d + d := by
    simp only [total, map_add, smul_add, Finset.sum_add_distrib, backward_aheadL, hd]
  have kn : knot w (fun i j => aheadL i (ξ j) + aheadL j (ξ i)) = 0 := by
    have e : ∑ k, w k • backL k (wave w (ξ k)) = wave w d := by
      simp only [hd, map_sum, map_smul, wave_backL]
    simp only [knot, flow, tot, map_add, smul_add, Finset.sum_add_distrib, e, ← wave_eq]
    abel
  simp only [bend, flow, tot, kn, map_add, map_zero, smul_zero, ite_self, add_zero, wave_aheadL,
    aheadL_comm j i]
  abel

/-- The rule is conserved whatever the strut lengths do. -/
theorem bend_conserved (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (h : Fin 4 → Fin 4 → Node → ℝ)
    (j : Fin 4) : ∑ i, w i • backL i (bend w h i j) = 0 := by
  have e1 : ∑ i, w i • backL i (wave w (h i j)) = wave w (netFlow w h j) := by
    simp only [netFlow, map_sum, map_smul, wave_backL]
  have e3 : ∑ i, w i • backL i (aheadL j (netFlow w h i))
      = aheadL j (∑ i, w i • backL i (netFlow w h i)) := by
    simp only [map_sum, map_smul, backL_aheadL]
  have e5 : ∑ i, w i • backL i (if i = j then (w i)⁻¹ • onward i (knot w h) else 0)
      = aheadL j (knot w h) := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp [smul_smul, hw j, backL_onward]
  simp only [bend, map_add, map_sub, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, e1, e3, e5, ← wave_eq, wave_aheadL]
  simp only [knot, map_sub]
  abel

/-- Gravity can only answer to a conserved source. -/
theorem only_conserved_sources (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (κ : ℝ) (hκ : κ ≠ 0)
    (h S : Fin 4 → Fin 4 → Node → ℝ) (law : ∀ i j, bend w h i j = κ • S i j) (j : Fin 4) :
    ∑ i, w i • backL i (S i j) = 0 := by
  have := bend_conserved w hw h j
  simp only [law, map_smul, smul_comm _ κ, ← Finset.smul_sum] at this
  exact (smul_eq_zero.mp this).resolve_left hκ

/-- Weights of light with tick number lam. -/
noncomputable def lightWeights (lam : ℝ) : Fin 4 → ℝ := ![-lam⁻¹, 1, 1, 1]

/-- Strut lengths around a mass at rest with potential φ. -/
noncomputable def newtonStruts (lam : ℝ) (φ : Node → ℝ) (i j : Fin 4) : Node → ℝ :=
  if i = j then (-2 * (if i = 0 then lam else 1)) • onward i φ else 0

/-- Newton's law on the struts: a potential at rest bends only the time part, by its double
    differences in space. -/
theorem newton_on_truss (lam : ℝ) (hl : lam ≠ 0) (φ : Node → ℝ) (still : aheadL 0 φ = 0)
    (i j : Fin 4) : bend (lightWeights lam) (newtonStruts lam φ) i j
      = if i = 0 ∧ j = 0 then (-4 * lam) • ∑ k : Fin 3, backL k.succ (aheadL k.succ φ) else 0 := by
  set L : Node → ℝ := ∑ k : Fin 3, backL k.succ (aheadL k.succ φ) with hL
  have still' : ∀ k, aheadL 0 (aheadL k φ) = 0 := fun k => by rw [aheadL_comm, still, map_zero]
  have wv : wave (lightWeights lam) φ = L := by
    rw [wave_eq, Fin.sum_univ_succ, still]; simp [lightWeights, hL, Fin.sum_univ_three]
  have flow : ∀ j, netFlow (lightWeights lam) (newtonStruts lam φ) j
      = (if j = 0 then (2 : ℝ) else -2) • aheadL j φ := fun j => by
    rw [netFlow, Finset.sum_eq_single j (fun k _ hk => by simp [newtonStruts, hk]) (by simp)]
    fin_cases j <;> simp [newtonStruts, lightWeights, backL_onward, smul_smul, still]
  have tot : total (lightWeights lam) (newtonStruts lam φ) = (-4 : ℝ) • φ := by
    simp only [total, newtonStruts, ite_true, map_smul, backward_onward, Fin.sum_univ_four,
      lightWeights]
    funext x; simp; field_simp; ring
  have kn : knot (lightWeights lam) (newtonStruts lam φ) = (2 : ℝ) • L := by
    have : ∑ k, lightWeights lam k • backL k (netFlow (lightWeights lam) (newtonStruts lam φ) k)
        = (-2 : ℝ) • L := by
      simp only [flow, Fin.sum_univ_four, hL, Fin.sum_univ_three]
      simp [still, lightWeights, smul_add]
    rw [knot, this, tot, map_smul, wv]; module
  have onL : ∀ f : Node → ℝ, aheadL 0 f = 0 → onward 0 f = f := fun f hf => by
    funext x; have := congrFun hf x
    simp only [aheadL, LinearMap.coe_mk, AddHom.coe_mk, ahead, Pi.zero_apply] at this
    simp only [onward, LinearMap.coe_mk, AddHom.coe_mk, step]; linarith
  have stL : aheadL 0 L = 0 := by
    simp only [hL, map_sum, ← backL_aheadL, still', map_zero, Finset.sum_const_zero]
  have wo : ∀ i, wave (lightWeights lam) (onward i φ) = onward i L := fun i => by
    have : onward i φ = aheadL i φ + φ := by funext x; simp [onward, aheadL, ahead, step]
    rw [this, map_add, wave_aheadL, wv]; funext x; simp [onward, aheadL, ahead, step]
  by_cases hij : i = j
  · subst hij
    simp only [bend, flow, tot, kn, newtonStruts, ite_true, map_smul, wo, and_self]
    by_cases h0 : i = 0
    · subst h0
      simp only [still, map_zero, ite_true, onL L stL]
      simp [lightWeights]; module
    · have hw : lightWeights lam i = 1 := by fin_cases i <;> simp_all [lightWeights]
      simp only [h0, ite_false, hw]; module
  · have hc : ¬(i = 0 ∧ j = 0) := fun h => hij (h.1.trans h.2.symm)
    simp only [bend, flow, tot, newtonStruts, hij, hc, ite_false, map_smul, map_zero, aheadL_comm j i]
    by_cases h0 : i = 0
    · subst h0; simp [still']
    · by_cases h1 : j = 0
      · subst h1; simp [aheadL_comm i 0, still']
      · simp only [h0, h1, ite_false]; module

/-- The energy of matter at rest is what pulls. The time part of gravity's law, with strength
    κ = 4 lam g, is Poisson's law with the energy sin²ω · f² as its source. -/
theorem energy_attracts (lam : ℝ) (hl : lam ≠ 0) (g ω δ : ℝ) (φ f : Node → ℝ)
    (still : aheadL 0 φ = 0) (rest : ∀ x, f (x + step 0) = f x) (x : Node) :
    bend (lightWeights lam) (newtonStruts lam φ) 0 0 x
        = -(4 * lam * g) * matter (fun y => cos (ω * y 0 + δ) * f y) 0 0 x
      ↔ ∑ k : Fin 3, backL k.succ (aheadL k.succ φ) x = g * (sin ω ^ 2 * f x ^ 2) := by
  rw [newton_on_truss lam hl φ still, (matter_at_rest ω δ f rest x).1]
  simp only [and_self, ite_true, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  constructor
  · intro h
    have : (4 * lam) * (∑ k : Fin 3, backL k.succ (aheadL k.succ φ) x)
        = (4 * lam) * (g * (sin ω ^ 2 * f x ^ 2)) := by linarith
    exact mul_left_cancel₀ (by simpa using hl) this
  · intro h; rw [h]; ring

end MatterGravity

end QTS

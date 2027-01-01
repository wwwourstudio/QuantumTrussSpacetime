/-
  QTS · ReggeDynamics
  Regge4 model, equations of motion, discrete Einstein equation.
  Sections §18 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Cosmology.Friedmann

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §18 Regge dynamics in 3+1D: discrete Einstein equations

Gravity that changes over time. The truss is a 3+1D simplicial complex: edge lengths ℓ are
the variables (timelike edges carry evolution between spatial slices), curvature sits on
triangles h (the hinges), and S_Regge = (1/8πG) Σ_h A_h δ_h. The 3D reduction takes hinges =
edges and A_h = ℓ_h.

**Schläfli's identity** Σ_h A_h ∂δ_h/∂ℓ_k = 0 (Schläfli 1858; Regge 1961) is a classical theorem of
polyhedral geometry that Mathlib does not yet have. Here it enters as a structure field. §98 proves it
in four dimensions and builds the structure for any truss.

**Domain.** Edge lengths must satisfy the (generalised) triangle inequalities. At the edge of
that region areas are not differentiable (`heron_no_global_derivative`), so derivatives and
Schläfli's identity are required only on an open set `admissible` of edge lengths, and every
equation of motion is stated at an admissible point. -/

structure Regge4 (Ed H : Type*) [Fintype Ed] [Fintype H] [DecidableEq Ed] where
  /-- Edge lengths of nondegenerate geometries. -/
  admissible : Set (Ed → ℝ)
  admissible_open : IsOpen admissible
  area : H → (Ed → ℝ) → ℝ
  dArea : H → Ed → (Ed → ℝ) → ℝ
  δ : H → (Ed → ℝ) → ℝ
  dδ : H → Ed → (Ed → ℝ) → ℝ
  hasDerivArea : ∀ h k, ∀ ℓ ∈ admissible,
    HasDerivAt (fun t => area h (Function.update ℓ k (ℓ k + t))) (dArea h k ℓ) 0
  hasDerivδ : ∀ h k, ∀ ℓ ∈ admissible,
    HasDerivAt (fun t => δ h (Function.update ℓ k (ℓ k + t))) (dδ h k ℓ) 0
  schlafli : ∀ k, ∀ ℓ ∈ admissible, ∑ h, area h ℓ * dδ h k ℓ = 0

section ReggeDyn
variable {Ed H : Type*} [Fintype Ed] [Fintype H] [DecidableEq Ed]

noncomputable def Regge4.action (R : Regge4 Ed H) (ℓ : Ed → ℝ) : ℝ :=
  ∑ h, R.area h ℓ * R.δ h ℓ

/-- Regge equation of motion: ∂S/∂ℓ_k = Σ_h (∂A_h/∂ℓ_k) δ_h. Only the area derivatives survive;
    Schläfli cancels every deficit-angle derivative. -/
theorem regge_eom (R : Regge4 Ed H) (ℓ : Ed → ℝ) (hℓ : ℓ ∈ R.admissible) (k : Ed) :
    HasDerivAt (fun t => R.action (Function.update ℓ k (ℓ k + t)))
      (∑ h, R.dArea h k ℓ * R.δ h ℓ) 0 := by
  unfold Regge4.action
  have hterm : ∀ h ∈ (Finset.univ : Finset H), HasDerivAt
      (fun t => R.area h (Function.update ℓ k (ℓ k + t)) *
        R.δ h (Function.update ℓ k (ℓ k + t)))
      (R.dArea h k ℓ * R.δ h ℓ + R.area h ℓ * R.dδ h k ℓ) 0 := by
    intro h _
    have := (R.hasDerivArea h k ℓ hℓ).mul (R.hasDerivδ h k ℓ hℓ)
    simp only [add_zero, Function.update_eq_self] at this
    convert this using 1
  have := HasDerivAt.sum hterm
  rw [Finset.sum_add_distrib, R.schlafli k ℓ hℓ, add_zero] at this
  convert this using 1; funext t; simp [Finset.sum_apply]

/-- Vacuum: a flat truss (all deficits zero) is a solution, the discrete R_μν = 0. -/
theorem regge_flat_stationary (R : Regge4 Ed H) (ℓ : Ed → ℝ) (hℓ : ℓ ∈ R.admissible)
    (hflat : ∀ h, R.δ h ℓ = 0)
    (k : Ed) : HasDerivAt (fun t => R.action (Function.update ℓ k (ℓ k + t))) 0 0 := by
  simpa [hflat] using regge_eom R ℓ hℓ k

/-- Einstein equation with matter: S_R/(8πG) + S_m is stationary along edge k iff
    Σ_h (∂A_h/∂ℓ_k) δ_h = −8πG T_k. The matter action S_m is a function of the whole edge
    configuration, varied along the same edge as the geometry; T_k = ∂S_m/∂ℓ_k. -/
theorem regge_einstein (R : Regge4 Ed H) (ℓ : Ed → ℝ) (hℓ : ℓ ∈ R.admissible) (k : Ed) (G T : ℝ) (hG : 0 < G)
    (Sm : (Ed → ℝ) → ℝ)
    (hm : HasDerivAt (fun t => Sm (Function.update ℓ k (ℓ k + t))) T 0) :
    HasDerivAt (fun t => R.action (Function.update ℓ k (ℓ k + t)) / (8 * π * G) +
      Sm (Function.update ℓ k (ℓ k + t))) 0 0 ↔
      ∑ h, R.dArea h k ℓ * R.δ h ℓ = -(8 * π * G) * T := by
  have hd := ((regge_eom R ℓ hℓ k).div_const (8 * π * G)).add hm
  have h8 : 8 * π * G ≠ 0 := by have := Real.pi_pos; positivity
  set X := ∑ h, R.dArea h k ℓ * R.δ h ℓ
  constructor
  · intro hs
    have h0 : X / (8 * π * G) + T = 0 := hd.unique hs
    have : X = -(8 * π * G) * T := by
      field_simp at h0; linarith
    exact this
  · intro he
    have : X / (8 * π * G) + T = 0 := by rw [he]; field_simp; ring
    rwa [this] at hd

end ReggeDyn

/-! ### Areas of real triangles

Heron's formula is differentiable exactly where `Regge4` now asks for it, and cannot be where
the earlier, unrestricted definition asked for it. -/

/-- 16·(area)² of a triangle with side lengths ℓ. -/
def heronSq (ℓ : Fin 3 → ℝ) : ℝ :=
  2 * (ℓ 0 ^ 2 * ℓ 1 ^ 2 + ℓ 1 ^ 2 * ℓ 2 ^ 2 + ℓ 2 ^ 2 * ℓ 0 ^ 2)
    - (ℓ 0 ^ 4 + ℓ 1 ^ 4 + ℓ 2 ^ 4)

/-- Heron's formula. -/
noncomputable def heronArea (ℓ : Fin 3 → ℝ) : ℝ := Real.sqrt (heronSq ℓ) / 4

/-- Side lengths of nondegenerate triangles: the three strict triangle inequalities. -/
def triangleLengths : Set (Fin 3 → ℝ) :=
  {ℓ | ℓ 0 < ℓ 1 + ℓ 2 ∧ ℓ 1 < ℓ 2 + ℓ 0 ∧ ℓ 2 < ℓ 0 + ℓ 1}

theorem triangleLengths_open : IsOpen triangleLengths := by
  have h : ∀ i j k : Fin 3, IsOpen {ℓ : Fin 3 → ℝ | ℓ i < ℓ j + ℓ k} := fun i j k =>
    isOpen_lt (continuous_apply i) ((continuous_apply j).add (continuous_apply k))
  exact (h 0 1 2).inter ((h 1 2 0).inter (h 2 0 1))

theorem heronSq_pos {ℓ : Fin 3 → ℝ} (h : ℓ ∈ triangleLengths) : 0 < heronSq ℓ := by
  obtain ⟨h0, h1, h2⟩ := h
  have e : heronSq ℓ = (ℓ 0 + ℓ 1 + ℓ 2) * (ℓ 1 + ℓ 2 - ℓ 0) * (ℓ 2 + ℓ 0 - ℓ 1)
      * (ℓ 0 + ℓ 1 - ℓ 2) := by unfold heronSq; ring
  rw [e]
  have a0 : 0 < ℓ 1 + ℓ 2 - ℓ 0 := by linarith
  have a1 : 0 < ℓ 2 + ℓ 0 - ℓ 1 := by linarith
  have a2 : 0 < ℓ 0 + ℓ 1 - ℓ 2 := by linarith
  have a3 : 0 < ℓ 0 + ℓ 1 + ℓ 2 := by linarith
  positivity

/-- ∂A/∂ℓ_k = ℓ_k (|ℓ|² − 2ℓ_k²) / (2√(16A²)). -/
noncomputable def dHeronArea (k : Fin 3) (ℓ : Fin 3 → ℝ) : ℝ :=
  ℓ k * (ℓ 0 ^ 2 + ℓ 1 ^ 2 + ℓ 2 ^ 2 - 2 * ℓ k ^ 2) / (2 * Real.sqrt (heronSq ℓ))

/-- On nondegenerate triangles the area is differentiable in every edge length. -/
theorem hasDerivAt_heronArea (k : Fin 3) (ℓ : Fin 3 → ℝ) (h : ℓ ∈ triangleLengths) :
    HasDerivAt (fun t => heronArea (Function.update ℓ k (ℓ k + t))) (dHeronArea k ℓ) 0 := by
  have hpos := heronSq_pos h
  have hsq : HasDerivAt (fun t => heronSq (Function.update ℓ k (ℓ k + t)))
      (4 * ℓ k * (ℓ 0 ^ 2 + ℓ 1 ^ 2 + ℓ 2 ^ 2 - 2 * ℓ k ^ 2)) 0 := by
    have key : ∀ x S P : ℝ, HasDerivAt
        (fun t : ℝ => 2 * ((x + t) ^ 2 * S + P) - ((x + t) ^ 4 + (S ^ 2 - 2 * P)))
        (4 * x * (S - x ^ 2)) 0 := by
      intro x S P
      have hx : HasDerivAt (fun t : ℝ => x + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add x
      have := ((((hx.pow 2).mul_const S).add_const P).const_mul 2).sub
        ((hx.pow 4).add_const (S ^ 2 - 2 * P))
      convert this using 1
      norm_num; ring
    fin_cases k
    · convert key (ℓ 0) (ℓ 1 ^ 2 + ℓ 2 ^ 2) (ℓ 1 ^ 2 * ℓ 2 ^ 2) using 1
      · funext t; simp [heronSq]; ring
      · simp only [Fin.zero_eta]; ring
    · convert key (ℓ 1) (ℓ 2 ^ 2 + ℓ 0 ^ 2) (ℓ 2 ^ 2 * ℓ 0 ^ 2) using 1
      · funext t; simp [heronSq]; ring
      · simp only [Fin.mk_one]; ring
    · convert key (ℓ 2) (ℓ 0 ^ 2 + ℓ 1 ^ 2) (ℓ 0 ^ 2 * ℓ 1 ^ 2) using 1
      · funext t; simp [heronSq]; ring
      · simp only [Fin.reduceFinMk]; ring
  have h0 : heronSq (Function.update ℓ k (ℓ k + 0)) = heronSq ℓ := by simp
  have := (hsq.sqrt (by rw [h0]; exact hpos.ne')).div_const 4
  unfold heronArea
  convert this using 1
  rw [h0]; unfold dHeronArea
  have hs : Real.sqrt (heronSq ℓ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp

/-- Why `Regge4` needs `admissible`: no function that gives the correct area on nondegenerate
    triangles is differentiable at every edge-length assignment. It already fails for sides
    1, 1, c as c → 2, where the slope of the area is infinite. -/
theorem heron_no_global_derivative :
    ¬ ∃ A : (Fin 3 → ℝ) → ℝ, (∀ ℓ ∈ triangleLengths, A ℓ = heronArea ℓ) ∧
      ∀ k ℓ, DifferentiableAt ℝ (fun t => A (Function.update ℓ k (ℓ k + t))) 0 := by
  rintro ⟨A, hA, hd⟩
  set f : ℝ → ℝ := fun t => A (Function.update ![1, 1, 2] 2 ((![1, 1, 2] : Fin 3 → ℝ) 2 + t))
    with hf
  have hfd : DifferentiableAt ℝ f 0 := hd 2 ![1, 1, 2]
  set g : ℝ → ℝ := fun t => -(t * ((2 + t) ^ 2 * (4 + t))) / 16 with hg
  have hev : (fun t => f t ^ 2) =ᶠ[𝓝[<] 0] g := by
    have : Set.Ioo (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with t ht
    obtain ⟨h1, h2⟩ := ht
    have hmem : Function.update ![1, 1, 2] 2 ((![1, 1, 2] : Fin 3 → ℝ) 2 + t)
        ∈ triangleLengths := by
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
    have hp := heronSq_pos hmem
    simp only [hf, hg]
    rw [hA _ hmem, heronArea, div_pow, Real.sq_sqrt hp.le]
    simp [heronSq]; ring
  have hgd : HasDerivAt g (-1) 0 := by
    have hx : HasDerivAt (fun t : ℝ => 2 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 2
    have hy : HasDerivAt (fun t : ℝ => 4 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 4
    have := (((hasDerivAt_id' (0 : ℝ)).mul ((hx.pow 2).mul hy)).neg).div_const 16
    convert this using 1
    norm_num
  have hf0 : f 0 ^ 2 = g 0 := by
    have l1 : Tendsto (fun t => f t ^ 2) (𝓝[<] 0) (𝓝 (f 0 ^ 2)) :=
      (hfd.continuousAt.pow 2).tendsto.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto g (𝓝[<] 0) (𝓝 (g 0)) :=
      hgd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (l1.congr' hev) l2
  have hf00 : f 0 = 0 := by
    have : f 0 ^ 2 = 0 := by rw [hf0]; simp [hg]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have h1 : HasDerivWithinAt (fun t => f t ^ 2) 0 (Set.Iio 0) 0 := by
    have := (hfd.hasDerivAt.pow 2).hasDerivWithinAt (s := Set.Iio 0)
    convert this using 1
    simp [hf00]
  have h2 : HasDerivWithinAt (fun t => f t ^ 2) (-1) (Set.Iio 0) 0 :=
    hgd.hasDerivWithinAt.congr_of_eventuallyEq hev hf0
  have := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ h1 h2
  norm_num at this

end QTS

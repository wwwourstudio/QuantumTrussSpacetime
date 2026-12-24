/-
  QTS · Consistency
  Witness models: SI constants, tetrahedron, Regge models, Dirac solution.
  Sections §27 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Quantum.Schrodinger

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §27 Consistency: every structure has a model

A theorem whose hypotheses can never hold is vacuously true. These instances show that each
QTS structure can be satisfied, so the theorems above say something. -/

/-- Real SI constants satisfy `Consts`. -/
noncomputable def SI : Consts :=
  ⟨299792458, 6.67430e-11, 1.054571817e-34, by norm_num, by norm_num, by norm_num⟩

/-- The surface of a regular tetrahedron: 4 vertices, 4 equilateral faces (angles π/3);
    face f has the three vertices other than f. -/
noncomputable def tetSurface : FlatTriangulation (Fin 4) (Fin 4) where
  corner f i := f.succAbove i
  angle _ _ := π / 3
  angle_sum _ := by simp; ring

/-- Discrete Gauss–Bonnet on an actual surface: the tetrahedron's total curvature is
    4π = 2π·χ(sphere). -/
theorem tetSurface_total_curvature : ∑ v, tetSurface.deficit v = 4 * π := by
  rw [tetSurface.gauss_bonnet 6 (by simp)]
  simp; ring

/-- A curved 3+1D Regge model satisfying Schläfli: one edge, one hinge, area = ℓ, constant
    deficit δ₀ ≠ 0. -/
noncomputable def toyRegge (δ₀ : ℝ) : Regge4 (Fin 1) (Fin 1) where
  admissible := Set.univ
  admissible_open := isOpen_univ
  area _ ℓ := ℓ 0
  dArea _ _ _ := 1
  δ _ _ := δ₀
  dδ _ _ _ := 0
  hasDerivArea h k ℓ _ := by
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    simp only [Function.update_self]
    exact (hasDerivAt_id' 0).const_add _
  hasDerivδ _ _ _ _ := hasDerivAt_const _ _
  schlafli _ _ _ := by simp

/-- The Regge equation of motion is non-vacuous: in the toy model ∂S/∂ℓ = δ₀. -/
theorem toyRegge_eom (δ₀ : ℝ) (ℓ : Fin 1 → ℝ) :
    HasDerivAt (fun t => (toyRegge δ₀).action (Function.update ℓ 0 (ℓ 0 + t))) δ₀ 0 := by
  have := regge_eom (toyRegge δ₀) ℓ (Set.mem_univ _) 0
  simpa [toyRegge] using this

open Matrix in
/-- The Dirac equation has nonzero solutions: E = m = 1, p = 0, u = (1, 1). -/
theorem dirac_solution_exists :
    ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ ((1 : ℝ) • γ0 - (0 : ℝ) • γ1) *ᵥ u = (1 : ℝ) • u := by
  refine ⟨![1, 1], ?_, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  · ext i; fin_cases i <;> simp [γ0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]


/-- A Regge model with 3 edges and 2 hinges in which Schläfli's identity holds by genuine
    cancellation between hinges (equal areas, opposite deficit variations), unlike `toyRegge`
    where it holds for a single term. Non-vacuity only: not a triangulation of anything. -/
noncomputable def multiRegge (δ₀ δ₁ : ℝ) : Regge4 (Fin 3) (Fin 2) where
  admissible := Set.univ
  admissible_open := isOpen_univ
  area _ ℓ := ℓ 0 + ℓ 1
  dArea _ k _ := if k = 0 ∨ k = 1 then 1 else 0
  δ h ℓ := if h = 0 then δ₀ + (ℓ 0 - ℓ 1) else δ₁ - (ℓ 0 - ℓ 1)
  dδ h k _ := if h = 0 then (if k = 0 then 1 else if k = 1 then -1 else 0)
    else (if k = 0 then -1 else if k = 1 then 1 else 0)
  hasDerivArea _ k ℓ _ := by
    fin_cases k
    · have h1 : HasDerivAt (fun t : ℝ => (ℓ 0 + t) + ℓ 1) (1 + 0) 0 :=
        ((hasDerivAt_id' (0:ℝ)).const_add (ℓ 0)).add (hasDerivAt_const (0:ℝ) (ℓ 1))
      convert h1 using 1
      · funext t; simp
      · simp
    · have h1 : HasDerivAt (fun t : ℝ => ℓ 0 + (ℓ 1 + t)) (0 + 1) 0 :=
        (hasDerivAt_const (0:ℝ) (ℓ 0)).add ((hasDerivAt_id' (0:ℝ)).const_add (ℓ 1))
      convert h1 using 1
      · funext t; simp
      · simp
    · convert hasDerivAt_const (0:ℝ) (ℓ 0 + ℓ 1) using 1
      · funext t; simp
      · simp
  hasDerivδ h k ℓ _ := by
    fin_cases h <;> fin_cases k
    · have h1 : HasDerivAt (fun t : ℝ => δ₀ + ((ℓ 0 + t) - ℓ 1)) (0 + (1 - 0)) 0 :=
        (hasDerivAt_const (0:ℝ) δ₀).add (((hasDerivAt_id' (0:ℝ)).const_add (ℓ 0)).sub (hasDerivAt_const (0:ℝ) (ℓ 1)))
      convert h1 using 1
      · funext t; simp
      · simp
    · have h1 : HasDerivAt (fun t : ℝ => δ₀ + (ℓ 0 - (ℓ 1 + t))) (0 + (0 - 1)) 0 :=
        (hasDerivAt_const (0:ℝ) δ₀).add ((hasDerivAt_const (0:ℝ) (ℓ 0)).sub ((hasDerivAt_id' (0:ℝ)).const_add (ℓ 1)))
      convert h1 using 1
      · funext t; simp
      · simp
    · convert hasDerivAt_const (0:ℝ) (δ₀ + (ℓ 0 - ℓ 1)) using 1
      · funext t; simp
      · simp
    · have h1 : HasDerivAt (fun t : ℝ => δ₁ - ((ℓ 0 + t) - ℓ 1)) (0 - (1 - 0)) 0 :=
        (hasDerivAt_const (0:ℝ) δ₁).sub (((hasDerivAt_id' (0:ℝ)).const_add (ℓ 0)).sub (hasDerivAt_const (0:ℝ) (ℓ 1)))
      convert h1 using 1
      · funext t; simp
      · simp
    · have h1 : HasDerivAt (fun t : ℝ => δ₁ - (ℓ 0 - (ℓ 1 + t))) (0 - (0 - 1)) 0 :=
        (hasDerivAt_const (0:ℝ) δ₁).sub ((hasDerivAt_const (0:ℝ) (ℓ 0)).sub ((hasDerivAt_id' (0:ℝ)).const_add (ℓ 1)))
      convert h1 using 1
      · funext t; simp
      · simp
    · convert hasDerivAt_const (0:ℝ) (δ₁ - (ℓ 0 - ℓ 1)) using 1
      · funext t; simp
      · simp
  schlafli k ℓ _ := by
    fin_cases k <;> simp [Fin.sum_univ_two]

/-- Edge 2 touches no hinge, so the action does not change when it is varied. (Varying edge 0
    instead picks up both hinges' deficits, which sum to δ₀ + δ₁.) -/
theorem multiRegge_edge2_decouples (δ₀ δ₁ : ℝ) (ℓ : Fin 3 → ℝ) :
    HasDerivAt (fun t => (multiRegge δ₀ δ₁).action (Function.update ℓ 2 (ℓ 2 + t))) 0 0 := by
  have := regge_eom (multiRegge δ₀ δ₁) ℓ (Set.mem_univ _) 2
  convert this using 1
  simp [multiRegge]

/-- A Regge model whose hinge is a real triangle: three edges, area by Heron's formula, defined
    on exactly the nondegenerate triangles. The deficit is a constant δ₀, so Schläfli is
    immediate; a full triangulation with varying deficits still needs the 3D/4D identity. -/
noncomputable def heronRegge (δ₀ : ℝ) : Regge4 (Fin 3) (Fin 1) where
  admissible := triangleLengths
  admissible_open := triangleLengths_open
  area _ ℓ := heronArea ℓ
  dArea _ k ℓ := dHeronArea k ℓ
  δ _ _ := δ₀
  dδ _ _ _ := 0
  hasDerivArea _ k ℓ hℓ := hasDerivAt_heronArea k ℓ hℓ
  hasDerivδ _ _ _ _ := hasDerivAt_const _ _
  schlafli _ _ _ := by simp

/-- The equation of motion on a real triangle: ∂S/∂ℓ_k = (∂A/∂ℓ_k) δ₀. -/
theorem heronRegge_eom (δ₀ : ℝ) (ℓ : Fin 3 → ℝ) (hℓ : ℓ ∈ triangleLengths) (k : Fin 3) :
    HasDerivAt (fun t => (heronRegge δ₀).action (Function.update ℓ k (ℓ k + t)))
      (dHeronArea k ℓ * δ₀) 0 := by
  have := regge_eom (heronRegge δ₀) ℓ hℓ k
  simpa [heronRegge] using this

/-- The domain is not empty: the equilateral triangle is admissible. -/
theorem equilateral_admissible : (fun _ => 1 : Fin 3 → ℝ) ∈ triangleLengths := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end QTS

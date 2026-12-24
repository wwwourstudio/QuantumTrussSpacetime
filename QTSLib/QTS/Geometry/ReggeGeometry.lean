/-
  QTS · ReggeGeometry
  2D Gauss–Bonnet, tetrahedral and 4-simplex frustration.
  Sections §2 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Foundations.Units

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §2 Regge geometry

Curvature lives on hinges as deficit angles δ_h = 2π − Σθ. Deficits may be negative
(hyperbolic hinges); the original file's `deficit_nonneg` field was removed. -/

/-- A closed triangulated surface with flat triangles: each face has three corners, each
    corner sits at a vertex and carries an interior angle; angles in a face sum to π. -/
structure FlatTriangulation (Vt Fc : Type*) [Fintype Vt] [Fintype Fc] [DecidableEq Vt] where
  corner : Fc → Fin 3 → Vt
  angle : Fc → Fin 3 → ℝ
  angle_sum : ∀ f, ∑ i, angle f i = π

section Regge2D
variable {Vt Fc : Type*} [Fintype Vt] [Fintype Fc] [DecidableEq Vt]

/-- Deficit angle at a vertex. -/
noncomputable def FlatTriangulation.deficit (T : FlatTriangulation Vt Fc) (v : Vt) : ℝ :=
  2 * π - ∑ f, ∑ i, if T.corner f i = v then T.angle f i else 0

/-- Descartes: Σ_v δ_v = 2π·V − π·F. -/
theorem FlatTriangulation.sum_deficit (T : FlatTriangulation Vt Fc) :
    ∑ v, T.deficit v = 2 * π * Fintype.card Vt - π * Fintype.card Fc := by
  unfold FlatTriangulation.deficit
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have : ∀ f, ∑ v, ∑ i, (if T.corner f i = v then T.angle f i else 0) = π := by
    intro f
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact T.angle_sum f
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Discrete Gauss–Bonnet: if every edge borders two faces (2E = 3F),
    total deficit = 2π χ with χ = V − E + F. -/
theorem FlatTriangulation.gauss_bonnet (T : FlatTriangulation Vt Fc) (E : ℕ)
    (hE : 2 * E = 3 * Fintype.card Fc) :
    ∑ v, T.deficit v =
      2 * π * ((Fintype.card Vt : ℝ) - E + Fintype.card Fc) := by
  rw [T.sum_deficit]
  have h2 : (2 : ℝ) * E = 3 * Fintype.card Fc := by exact_mod_cast hE
  have h3 : (E : ℝ) = 3 / 2 * Fintype.card Fc := by linarith
  rw [h3]; ring

/-- Consequence: the 2D Regge term κ·Σδ is fixed by topology, so it cannot drive dynamics.
    A dynamical QTS needs hinges of dimension d − 2 ≥ 1, i.e. d ≥ 3. -/
theorem regge2D_topological (T T' : FlatTriangulation Vt Fc) (E : ℕ)
    (hE : 2 * E = 3 * Fintype.card Fc) (κ : ℝ) :
    κ * ∑ v, T.deficit v = κ * ∑ v, T'.deficit v := by
  rw [T.gauss_bonnet E hE, T'.gauss_bonnet E hE]

end Regge2D

/-- Dihedral angle of the regular tetrahedron, arccos(1/3) ≈ 70.53°. -/
noncomputable def θtet : ℝ := Real.arccos (1 / 3)

/-- Deficit when N regular tetrahedra share an edge (3D hinge). -/
noncomputable def tetDeficit (N : ℕ) : ℝ := 2 * π - N * θtet

lemma cos_two_pi_div_five : Real.cos (2 * π / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

theorem θtet_lt : θtet < 2 * π / 5 := by
  have hs : Real.sqrt 5 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have key : Real.arccos (1 / 3) < Real.arccos (Real.cos (2 * π / 5)) := by
    rw [cos_two_pi_div_five]
    exact Real.arccos_lt_arccos (by linarith) (by linarith) (by norm_num)
  rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at key
  exact key

theorem θtet_gt : π / 3 < θtet := by
  have key : Real.arccos (Real.cos (π / 3)) < Real.arccos (1 / 3) := by
    rw [Real.cos_pi_div_three]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at key

/-- N = 5: positive deficit (spherical, ≈ +7.356°). -/
theorem tetDeficit_five_pos : 0 < tetDeficit 5 := by
  unfold tetDeficit; push_cast; linarith [θtet_lt]

/-- N = 6: negative deficit (hyperbolic). -/
theorem tetDeficit_six_neg : tetDeficit 6 < 0 := by
  unfold tetDeficit; push_cast; linarith [θtet_gt]

/-- Geometric frustration: no number of regular tetrahedra closes flat around an edge,
    and N = 5 is the largest with positive deficit. -/
theorem tet_frustration (N : ℕ) :
    tetDeficit N ≠ 0 ∧ (0 < tetDeficit N ↔ N ≤ 5) := by
  have hθ : 0 < θtet := by linarith [θtet_gt, Real.pi_pos]
  unfold tetDeficit
  rcases le_or_gt N 5 with h | h
  · have : (N : ℝ) ≤ 5 := by exact_mod_cast h
    have : (N : ℝ) * θtet ≤ 5 * θtet := by nlinarith
    have := θtet_lt
    refine ⟨by intro h0; linarith, ⟨fun _ => h, fun _ => by linarith⟩⟩
  · have : (6 : ℝ) ≤ N := by exact_mod_cast h
    have : 6 * θtet ≤ (N : ℝ) * θtet := by nlinarith
    have := θtet_gt
    refine ⟨by intro h0; linarith, ⟨fun h1 => by linarith, fun h1 => by omega⟩⟩

/-! ### 3+1D: the 4-simplex

In 4D the building block is the regular 4-simplex, whose dihedral angle is arccos(1/4)
≈ 75.52°. Around a triangle hinge, 4 simplices leave a positive gap (≈ +1.011 rad) and 5
overshoot (≈ −0.307 rad). The near-flat packing in 4D therefore has *negative* deficit, the
opposite sign from the 3D N = 5 case. -/

noncomputable def θ4 : ℝ := Real.arccos (1 / 4)

noncomputable def simplexDeficit (N : ℕ) : ℝ := 2 * π - N * θ4

theorem θ4_gt : 2 * π / 5 < θ4 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have key : Real.arccos (Real.cos (2 * π / 5)) < Real.arccos (1 / 4) := by
    rw [cos_two_pi_div_five]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by nlinarith)
  rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at key

theorem θ4_lt : θ4 < π / 2 := by
  have := Real.arccos_lt_arccos (x := 0) (y := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  rwa [Real.arccos_zero] at this

theorem simplex4_four_pos : 0 < simplexDeficit 4 := by
  unfold simplexDeficit; push_cast; linarith [θ4_lt]

theorem simplex4_five_neg : simplexDeficit 5 < 0 := by
  unfold simplexDeficit; push_cast; linarith [θ4_gt]

end QTS

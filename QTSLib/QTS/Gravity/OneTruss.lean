/-
  QTS · OneTruss
  QTSTruss: gravity, entanglement and mass on one graph; Regge–Newton bridge.
  Sections §28 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Models.Consistency

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §28 One truss: gravity, entanglement and mass on a single object

Every earlier section used its own variables. `QTSTruss` bundles one set of joints, one
symmetric strut-weight field, one potential and one mass density, tied by Poisson's
equation. Every gravity and entanglement theorem below is about the same object. -/

structure QTSTruss (V : Type*) [Fintype V] [DecidableEq V] where
  G : ℝ
  G_pos : 0 < G
  w : V → V → ℝ
  w_symm : ∀ x y, w x y = w y x
  w_nonneg : ∀ x y, 0 ≤ w x y
  φ : V → ℝ
  ρ : V → ℝ
  poisson : ∀ x, lap w φ x = 4 * π * G * ρ x

namespace QTSTruss
variable {V : Type*} [Fintype V] [DecidableEq V] (T : QTSTruss V)

noncomputable def entropy (A : Finset V) : ℝ := cutEntropy T.w A
def mass (A : Finset V) : ℝ := ∑ x ∈ A, T.ρ x

theorem gauss (A : Finset V) : boundaryFlux T.w T.φ A = 4 * π * T.G * T.mass A :=
  gauss_law T.G T.w T.w_symm T.φ T.ρ T.poisson A

theorem neutral : T.mass Finset.univ = 0 := by
  unfold mass
  simpa using closed_truss_neutral T.G T.G_pos.ne' T.w T.w_symm T.φ T.ρ T.poisson

/-- What a region holds, its complement owes: M(Aᶜ) = −M(A). -/
theorem mass_compl (A : Finset V) : T.mass Aᶜ = -T.mass A := by
  have h := Finset.sum_add_sum_compl A T.ρ
  have h0 := T.neutral
  unfold mass at *
  linarith

theorem entropy_symm (A : Finset V) : T.entropy Aᶜ = T.entropy A :=
  cut_compl T.w T.w_symm A

theorem entropy_subadd (A B : Finset V) : T.entropy (A ∪ B) ≤ T.entropy A + T.entropy B :=
  cut_subadditive T.w T.w_nonneg A B

theorem mass_bound (A : Finset V) (D : ℝ) (hD : ∀ x y, |T.φ y - T.φ x| ≤ D) :
    |T.mass A| ≤ D * T.entropy A / (4 * π * T.G) :=
  mass_le_entropy T.G T.G_pos T.w T.w_symm T.w_nonneg T.φ T.ρ T.poisson A D hD

/-- The Regge–Newton bridge. Weak-field GR (the Hamiltonian constraint ∫R dV = 16πGM/c²)
    says the Regge curvature Σ_{h∈A} ℓ_h δ_h of a region counts its mass: 8πG·M(A)/c².
    It is taken from GR, not derived from strut mechanics. Given the law, Regge curvature in a region equals 2/c² times the Newtonian flux out of
    it. The law is a hypothesis here, not a Lean proof. -/
theorem regge_newton_bridge (c : ℝ) (curv : Finset V → ℝ)
    (hbridge : ∀ A, curv A = 8 * π * T.G * T.mass A / c ^ 2) (A : Finset V) :
    curv A = 2 * boundaryFlux T.w T.φ A / c ^ 2 := by
  rw [hbridge, T.gauss]; ring

/-- On a closed Newtonian truss, the bridge forces the total Regge curvature to vanish.
    Gauss–Bonnet says a closed 2-sphere carries 4π, so a closed universe cannot be globally
    Newtonian: the weak-field bridge is local, as in GR. -/
theorem bridge_closed_total (c : ℝ) (curv : Finset V → ℝ)
    (hbridge : ∀ A, curv A = 8 * π * T.G * T.mass A / c ^ 2) : curv Finset.univ = 0 := by
  rw [hbridge, T.neutral]; ring

end QTSTruss

/-- A concrete truss: two joints, one strut of weight 1, potentials 0 and 1, G = 1. -/
noncomputable def twoJoint : QTSTruss (Fin 2) where
  G := 1
  G_pos := one_pos
  w _ _ := 1
  w_symm _ _ := rfl
  w_nonneg _ _ := zero_le_one
  φ := ![0, 1]
  ρ := ![1 / (4 * π), -1 / (4 * π)]
  poisson x := by
    have := Real.pi_pos
    fin_cases x <;> simp [lap, Fin.sum_univ_two] <;> field_simp; norm_num

end QTS

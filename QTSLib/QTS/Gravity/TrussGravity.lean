/-
  QTS · TrussGravity
  Graph Laplacian, divergence theorem, Gauss's law, flux and mass bounds.
  Sections §9b of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Entanglement.CutEntropy

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §9b Gravity on the truss: Gauss's law

The Newtonian limit of QTS. Joints carry a potential φ, struts carry conductances w
(symmetric, ≥ 0), and the graph Laplacian is (Lφ)(x) = Σ_y w x y (φ y − φ x). Discrete Poisson:
Lφ = 4πG ρ. Theorem: the flux of ∇φ out of any joint set A equals 4πG × (mass in A). Struts
inside A cancel in pairs, so only struts that cross ∂A contribute. These are the same
boundary struts that carry the cut entropy in §9. -/

section Gravity
variable {V : Type*} [Fintype V] [DecidableEq V]

def lap (w : V → V → ℝ) (φ : V → ℝ) (x : V) : ℝ := ∑ y, w x y * (φ y - φ x)

/-- Flux of the gravitational field through the boundary of A. -/
def boundaryFlux (w : V → V → ℝ) (φ : V → ℝ) (A : Finset V) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * (φ y - φ x)

/-- Discrete divergence theorem: Σ_{x∈A} (Lφ)(x) = boundary flux. -/
theorem divergence_theorem (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (φ : V → ℝ) (A : Finset V) :
    ∑ x ∈ A, lap w φ x = boundaryFlux w φ A := by
  unfold lap boundaryFlux
  have split : ∀ x, ∑ y, w x y * (φ y - φ x) =
      ∑ y ∈ A, w x y * (φ y - φ x) + ∑ y ∈ Aᶜ, w x y * (φ y - φ x) := by
    intro x; rw [Finset.sum_add_sum_compl A]
  simp only [split, Finset.sum_add_distrib]
  have interior : ∑ x ∈ A, ∑ y ∈ A, w x y * (φ y - φ x) = 0 := by
    have h := Finset.sum_comm (s := A) (t := A) (f := fun x y => w x y * (φ y - φ x))
    have h2 : ∑ y ∈ A, ∑ x ∈ A, w x y * (φ y - φ x) =
        -∑ x ∈ A, ∑ y ∈ A, w x y * (φ y - φ x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hw]; ring
    linarith
  rw [interior, zero_add]

/-- Gauss's law on the truss. -/
theorem gauss_law (G : ℝ) (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (φ ρ : V → ℝ) (poisson : ∀ x, lap w φ x = 4 * π * G * ρ x) (A : Finset V) :
    boundaryFlux w φ A = 4 * π * G * ∑ x ∈ A, ρ x := by
  rw [← divergence_theorem w hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => poisson x

/-- Vacuum check: with no mass anywhere, the net flux out of every region is zero. -/
theorem vacuum_no_flux (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (φ : V → ℝ) (poisson : ∀ x, lap w φ x = 0) (A : Finset V) :
    boundaryFlux w φ A = 0 := by
  rw [← divergence_theorem w hw]; simp [poisson]

/-- Crossing-strut weight equals cut entropy. -/
lemma cut_eq (w : V → V → ℝ) (A : Finset V) :
    cutEntropy w A = ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y := by
  unfold cutEntropy
  calc ∑ x, ∑ y, (if x ∈ A ∧ y ∉ A then w x y else 0)
      = ∑ x, if x ∈ A then ∑ y ∈ Aᶜ, w x y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ A
        · simp only [hx, true_and, ite_true]
          rw [← Finset.sum_filter]
          congr 1; ext y; simp
        · simp [hx]
    _ = ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y := by rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The QTS thesis in one theorem: gravitational flux through any surface is bounded by its
    entanglement entropy times the largest potential difference. Gravity runs through the
    same struts that carry entanglement; cut the entanglement and the gravity goes with it. -/
theorem flux_le_entropy (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) (A : Finset V)
    (D : ℝ) (hD : ∀ x y, |φ y - φ x| ≤ D) :
    |boundaryFlux w φ A| ≤ D * cutEntropy w A := by
  rw [cut_eq, Finset.mul_sum]
  unfold boundaryFlux
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw x y)]
  nlinarith [hD x y, hw x y]

/-- Entanglement bounds mass. Gauss's law plus the flux bound: the mass inside any region is
    at most (largest potential difference) × (entanglement entropy of its boundary) / (4πG).
    A region with no entanglement across its boundary can hold no net mass. -/
theorem mass_le_entropy (G : ℝ) (hG : 0 < G) (w : V → V → ℝ) (hsym : ∀ x y, w x y = w y x)
    (hpos : ∀ x y, 0 ≤ w x y) (φ ρ : V → ℝ) (poisson : ∀ x, lap w φ x = 4 * π * G * ρ x)
    (A : Finset V) (D : ℝ) (hD : ∀ x y, |φ y - φ x| ≤ D) :
    |∑ x ∈ A, ρ x| ≤ D * cutEntropy w A / (4 * π * G) := by
  have hb := flux_le_entropy w hpos φ A D hD
  rw [gauss_law G w hsym φ ρ poisson A, abs_mul,
    abs_of_pos (by have := Real.pi_pos; positivity : (0 : ℝ) < 4 * π * G)] at hb
  rw [le_div_iff₀ (by have := Real.pi_pos; positivity)]
  linarith

end Gravity

/-- Inverse-square law. Under spherical symmetry the flux is spread evenly over a sphere of
    area 4πr², so the field strength is g = GM/r². -/
theorem inverse_square (G M r g : ℝ) (hr : 0 < r)
    (flux : 4 * π * r ^ 2 * g = 4 * π * G * M) : g = G * M / r ^ 2 := by
  have := Real.pi_pos
  rw [eq_div_iff (by positivity)]
  have h4 : (4 * π) ≠ 0 := by positivity
  have h5 : 4 * π * (r ^ 2 * g) = 4 * π * (G * M) := by linarith [flux]
  have := mul_left_cancel₀ h4 h5
  linarith

end QTS

/-
  QTS · Dirac2D
  1+1D lattice Dirac: Clifford algebra, doublers, Wilson mass.
  Sections §19 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Geometry.ReggeDynamics

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §19 Matter: lattice Dirac fermions on the truss (1+1D)

Real (Majorana) gamma matrices. The Clifford algebra makes the Dirac operator square to the
mass shell, so Dirac matter obeys E² = p² + m² and therefore v ≤ c (§11). On the lattice the
naive derivative produces a spurious "doubler" mode, removed by a Wilson term. Hopping
across a strut picks up the strut's U(1) phase, gauge-invariantly. -/

def γ0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def γ1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

theorem clifford_algebra :
    γ0 * γ0 = 1 ∧ γ1 * γ1 = -1 ∧ γ0 * γ1 + γ1 * γ0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [γ0, γ1, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Dirac operator squares to the mass shell: (Eγ⁰ − pγ¹)² = (E² − p²)·1. -/
theorem dirac_square (E p : ℝ) :
    (E • γ0 - p • γ1) * (E • γ0 - p • γ1) = (E ^ 2 - p ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [γ0, γ1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

open Matrix in
/-- Every nonzero solution of the Dirac equation (Eγ⁰ − pγ¹)u = m u is on shell: E² = p² + m². -/
theorem dirac_on_shell (E p m : ℝ) (u : Fin 2 → ℝ) (hu : u ≠ 0)
    (hD : (E • γ0 - p • γ1) *ᵥ u = m • u) : E ^ 2 = p ^ 2 + m ^ 2 := by
  have h2 : (E • γ0 - p • γ1) *ᵥ ((E • γ0 - p • γ1) *ᵥ u) = (m ^ 2) • u := by
    rw [hD, Matrix.mulVec_smul, hD, smul_smul, sq]
  rw [Matrix.mulVec_mulVec, dirac_square, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  have h3 : (E ^ 2 - p ^ 2 - m ^ 2) • u = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h | h
  · linarith
  · exact absurd h hu

/-- Fermion doubling: the naive lattice momentum sin(ka)/a vanishes at the zone edge ka = π,
    so the naive lattice fermion has a second massless particle. -/
theorem naive_fermion_doubler (a : ℝ) : Real.sin π / a = 0 := by simp

/-- Wilson's fix: adding (r/a)(1 − cos ka) to the mass leaves the physical mode (ka = 0)
    untouched and gives the doubler mass m + 2r/a, which diverges as a → 0. -/
theorem wilson_mass (m r a : ℝ) :
    m + r / a * (1 - Real.cos 0) = m ∧ m + r / a * (1 - Real.cos π) = m + 2 * r / a := by
  constructor
  · simp
  · rw [Real.cos_pi]; ring

/-- Gauge-covariant hopping: ψ̄_x U_xy ψ_y carries phase −φ_x + a_xy + φ_y. A gauge
    transformation φ ↦ φ + θ, a_xy ↦ a_xy + θ_x − θ_y leaves it unchanged, so matter couples
    to the strut field of §15 consistently. -/
theorem hopping_gauge_invariant (φx φy axy θx θy : ℝ) :
    -(φx + θx) + (axy + θx - θy) + (φy + θy) = -φx + axy + φy := by ring

end QTS

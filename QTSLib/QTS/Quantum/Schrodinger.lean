/-
  QTS · Schrodinger
  exp(−iHt) unitary; probability and energy conserved.
  Sections §26 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Quantum.QuantumTruss

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §26 Schrödinger dynamics, derived

§20 and §25 took a unitary U as given. Here it is derived: for any Hermitian truss
Hamiltonian H, the evolution U(t) = exp(−iHt) is unitary and commutes with H. So probability
and energy are conserved for all t. Nothing is assumed beyond Hermiticity. -/

section Schrodinger
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Time evolution U(t) = exp(−iHt). -/
noncomputable def evolve (t : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp ((-(t : ℂ) * Complex.I) • H)

/-- U(t) is unitary for every Hermitian H and every t. -/
theorem evolve_unitary (t : ℝ) (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    (evolve t H)ᴴ * evolve t H = 1 := by
  unfold evolve
  set A := (-(t : ℂ) * Complex.I) • H with hAdef
  have hA : Aᴴ = -A := by
    rw [hAdef, Matrix.conjTranspose_smul, hH.eq, ← neg_smul]
    congr 1
    apply Complex.ext <;> simp
  rw [← Matrix.exp_conjTranspose, hA,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl A).neg_left), neg_add_cancel,
    NormedSpace.exp_zero]

/-- U(t) commutes with H. -/
theorem evolve_commute (t : ℝ) (H : Matrix n n ℂ) : Commute H (evolve t H) :=
  ((Commute.refl H).smul_right _).exp_right

/-- Probability is conserved: tr(U ρ U†) = tr ρ. -/
theorem schrodinger_probability (t : ℝ) (H ρ : Matrix n n ℂ) (hH : H.IsHermitian) :
    (evolve t H * ρ * (evolve t H)ᴴ).trace = ρ.trace :=
  unitary_preserves_trace _ _ (evolve_unitary t H hH)

/-- Energy is conserved: tr(U ρ U† H) = tr(ρ H) for all t. -/
theorem schrodinger_energy (t : ℝ) (H ρ : Matrix n n ℂ) (hH : H.IsHermitian) :
    (evolve t H * ρ * (evolve t H)ᴴ * H).trace = (ρ * H).trace :=
  truss_energy_conserved _ _ _ (evolve_unitary t H hH) (evolve_commute t H).eq.symm

end Schrodinger

end QTS

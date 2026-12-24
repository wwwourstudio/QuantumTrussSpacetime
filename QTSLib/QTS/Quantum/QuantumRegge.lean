/-
  QTS · QuantumRegge
  Quantum Regge Hamiltonian; classical limit.
  Sections §29 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Gravity.OneTruss

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §29 Quantum Regge geometry: §18 and §26 coupled

Basis states |c⟩ are whole truss geometries ℓ(c). The geometry Hamiltonian is diagonal, and
its eigenvalue on |c⟩ is the classical Regge action of that geometry. So the quantum
geometry is Hermitian, its time evolution conserves the Regge action, and a sharp-geometry
state returns the classical action exactly (the classical limit). -/

section QuantumRegge
open Matrix
variable {Ed H Conf : Type*} [Fintype Ed] [Fintype H] [DecidableEq Ed]
  [Fintype Conf] [DecidableEq Conf]

noncomputable def reggeHamiltonian (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) :
    Matrix Conf Conf ℂ :=
  Matrix.diagonal fun c => (R.action (ℓ c) : ℂ)

omit [Fintype Conf] in
theorem reggeHamiltonian_hermitian (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) :
    (reggeHamiltonian R ℓ).IsHermitian := by
  unfold reggeHamiltonian Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose]
  congr 1

/-- Classical limit: in the sharp-geometry state |c⟩⟨c| the energy is the Regge action. -/
theorem regge_classical_limit (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) (c : Conf) :
    (Matrix.single c c (1 : ℂ) * reggeHamiltonian R ℓ).trace = R.action (ℓ c) := by
  simp [reggeHamiltonian, Matrix.trace, Matrix.mul_apply, Matrix.single_apply,
    Matrix.diagonal_apply]

/-- Quantum geometry conserves the Regge action under exp(−iHt), for all t. -/
theorem quantum_regge_conserved (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) (t : ℝ)
    (ρ : Matrix Conf Conf ℂ) :
    (evolve t (reggeHamiltonian R ℓ) * ρ * (evolve t (reggeHamiltonian R ℓ))ᴴ *
      reggeHamiltonian R ℓ).trace = (ρ * reggeHamiltonian R ℓ).trace :=
  schrodinger_energy t _ ρ (reggeHamiltonian_hermitian R ℓ)

end QuantumRegge

end QTS

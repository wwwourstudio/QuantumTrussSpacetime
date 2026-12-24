/-
  QTS · QuantumTrussModel
  One quantum model for geometry, gauge and matter; Regge limit.
  Sections §44 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Assumptions.Assumptions

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §44 The quantum truss: one model for geometry, gauge and matter

A single finite-dimensional quantum model. Its Hilbert space carries the truss's geometry,
gauge and matter degrees of freedom; its Hamiltonian is the sum of a geometry, a gauge and a
matter part, each Hermitian. From that alone: the total Hamiltonian is Hermitian, evolution
exp(−iHt) is unitary, probability and energy are conserved for every t. The geometry-only
instance built from a Regge model has the Regge action as the energy of every sharp geometry,
so classical Regge gravity (§18, with its discrete Einstein equations) is the sharp-geometry
limit of the quantum truss. What is not shown: which Hamiltonian nature uses. -/

section QuantumTrussModelSec
open Matrix

structure QuantumTrussModel (n : Type*) [Fintype n] [DecidableEq n] where
  Hgeo : Matrix n n ℂ
  Hgauge : Matrix n n ℂ
  Hmat : Matrix n n ℂ
  geo_herm : Hgeo.IsHermitian
  gauge_herm : Hgauge.IsHermitian
  mat_herm : Hmat.IsHermitian

namespace QuantumTrussModel
variable {n : Type*} [Fintype n] [DecidableEq n] (Q : QuantumTrussModel n)

/-- The total Hamiltonian. -/
def H : Matrix n n ℂ := Q.Hgeo + Q.Hgauge + Q.Hmat

theorem H_hermitian : Q.H.IsHermitian :=
  truss_hamiltonian_hermitian _ _ _ Q.geo_herm Q.gauge_herm Q.mat_herm

theorem evolution_unitary (t : ℝ) : (evolve t Q.H)ᴴ * evolve t Q.H = 1 :=
  evolve_unitary t Q.H Q.H_hermitian

theorem probability_conserved (t : ℝ) (ρ : Matrix n n ℂ) :
    (evolve t Q.H * ρ * (evolve t Q.H)ᴴ).trace = ρ.trace :=
  schrodinger_probability t Q.H ρ Q.H_hermitian

theorem energy_conserved (t : ℝ) (ρ : Matrix n n ℂ) :
    (evolve t Q.H * ρ * (evolve t Q.H)ᴴ * Q.H).trace = (ρ * Q.H).trace :=
  schrodinger_energy t Q.H ρ Q.H_hermitian

end QuantumTrussModel

variable {Ed Hh Conf : Type*} [Fintype Ed] [Fintype Hh] [DecidableEq Ed]
  [Fintype Conf] [DecidableEq Conf]

/-- The geometry-only quantum truss of a Regge model: basis states are whole geometries ℓ(c). -/
noncomputable def QuantumTrussModel.ofRegge (R : Regge4 Ed Hh) (ℓ : Conf → Ed → ℝ) :
    QuantumTrussModel Conf where
  Hgeo := reggeHamiltonian R ℓ
  Hgauge := 0
  Hmat := 0
  geo_herm := reggeHamiltonian_hermitian R ℓ
  gauge_herm := Matrix.isHermitian_zero
  mat_herm := Matrix.isHermitian_zero

/-- Classical limit: the energy of a sharp geometry |c⟩⟨c| is its Regge action. -/
theorem QuantumTrussModel.ofRegge_sharp (R : Regge4 Ed Hh) (ℓ : Conf → Ed → ℝ) (c : Conf) :
    (Matrix.single c c (1 : ℂ) * (QuantumTrussModel.ofRegge R ℓ).H).trace = R.action (ℓ c) := by
  have : (QuantumTrussModel.ofRegge R ℓ).H = reggeHamiltonian R ℓ := by
    simp [QuantumTrussModel.H, QuantumTrussModel.ofRegge]
  rw [this]; exact regge_classical_limit R ℓ c

end QuantumTrussModelSec

end QTS

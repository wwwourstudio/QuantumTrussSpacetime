/-
  QTS · QuantumTrussModel
  One quantum model for geometry, gauge and matter; Regge instance.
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
instance is built from a Regge model and a Hermitian matrix T of moves between geometries (§29).
Its sharp geometries have the Regge action as energy by construction, and they evolve when T
connects them. What is not shown: which T nature uses, or that classical Regge gravity (§18)
emerges as a limit of this evolution. -/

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

/-- The geometry-only quantum truss of a Regge model: basis states are whole geometries ℓ(c),
    and T holds the amplitudes for moves between them. -/
noncomputable def QuantumTrussModel.ofRegge (R : Regge4 Ed Hh) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) :
    QuantumTrussModel Conf where
  Hgeo := reggeMoveHamiltonian R ℓ T
  Hgauge := 0
  Hmat := 0
  geo_herm := reggeMoveHamiltonian_hermitian R ℓ T hT
  gauge_herm := Matrix.isHermitian_zero
  mat_herm := Matrix.isHermitian_zero

theorem QuantumTrussModel.ofRegge_H (R : Regge4 Ed Hh) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) :
    (QuantumTrussModel.ofRegge R ℓ T hT).H = reggeMoveHamiltonian R ℓ T := by
  simp [QuantumTrussModel.H, QuantumTrussModel.ofRegge]

/-- The energy of a sharp geometry |c⟩⟨c| is its Regge action (by construction, §29). -/
theorem QuantumTrussModel.ofRegge_sharp (R : Regge4 Ed Hh) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) (c : Conf) (hc : T c c = 0) :
    (Matrix.single c c (1 : ℂ) * (QuantumTrussModel.ofRegge R ℓ T hT).H).trace =
      R.action (ℓ c) := by
  rw [QuantumTrussModel.ofRegge_H]; exact regge_sharp_energy R ℓ T c hc

/-- Geometry evolves in the quantum truss whenever T connects c to another geometry. -/
theorem QuantumTrussModel.ofRegge_moves (R : Regge4 Ed Hh) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) (c d : Conf) (hcd : d ≠ c)
    (hmove : T d c ≠ 0) :
    ∃ t : ℝ, evolve t (QuantumTrussModel.ofRegge R ℓ T hT).H * Matrix.single c c (1 : ℂ) *
      (evolve t (QuantumTrussModel.ofRegge R ℓ T hT).H)ᴴ ≠ Matrix.single c c 1 := by
  rw [QuantumTrussModel.ofRegge_H]; exact regge_geometry_moves R ℓ T hT c d hcd hmove

end QuantumTrussModelSec

end QTS

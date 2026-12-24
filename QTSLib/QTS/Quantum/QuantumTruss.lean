/-
  QTS · QuantumTruss
  Total Hamiltonian Hermitian, energy conservation, state-space size.
  Sections §25 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Gravity.Stars

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §25 The quantum truss: one Hamiltonian for geometry, gauge and matter

The bridge from quantum theory to QTS. The full state of a finite truss is one vector in one
Hilbert space: strut qubits (§23) ⊗ Planck-triangle labels (§22) ⊗ gauge and matter modes.
It evolves under H = H_geometry + H_gauge + H_matter. Each piece is Hermitian, so H is too.
Evolution is unitary, so probability is conserved (§20). If the evolution commutes with H,
energy is conserved. And the state space grows exponentially with the truss. -/

section QuantumTruss
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- The total truss Hamiltonian is Hermitian whenever its parts are. -/
theorem truss_hamiltonian_hermitian (Hgeo Hgauge Hmat : Matrix n n ℂ)
    (h1 : Hgeo.IsHermitian) (h2 : Hgauge.IsHermitian) (h3 : Hmat.IsHermitian) :
    (Hgeo + Hgauge + Hmat).IsHermitian :=
  (h1.add h2).add h3

/-- Energy conservation. If the evolution U is unitary and commutes with H, the expected
    energy tr(ρH) is unchanged by ρ ↦ UρU†. -/
theorem truss_energy_conserved (U H ρ : Matrix n n ℂ) (hU : Uᴴ * U = 1)
    (hc : U * H = H * U) : (U * ρ * Uᴴ * H).trace = (ρ * H).trace := by
  have hconj : Uᴴ * H * U = H := by
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  calc (U * ρ * Uᴴ * H).trace = (U * (ρ * Uᴴ * H)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (ρ * Uᴴ * H * U).trace := by
        rw [Matrix.trace_mul_comm]
    _ = (ρ * (Uᴴ * H * U)).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * H).trace := by rw [hconj]

end QuantumTruss

/-- State-space size: E strut qubits and H triangles with N area labels each give a basis of
    2^E · N^H states, so a classical description needs exponentially many amplitudes. -/
theorem twin_state_space_size (E H N : ℕ) :
    Fintype.card ((Fin E → Fin 2) × (Fin H → Fin N)) = 2 ^ E * N ^ H := by
  simp [Fintype.card_prod]

set_option exponentiation.threshold 400 in
theorem qubits_outgrow_atoms : (10 : ℕ) ^ 80 < 2 ^ 300 := by norm_num

end QTS

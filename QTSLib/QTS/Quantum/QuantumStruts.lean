/-
  QTS · QuantumStruts
  Strut qubits: projector, flip, Hermitian strut Hamiltonian.
  Sections §23 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Quantum.PlanckTriangles

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §23 Quantum struts (quantum graphity)

Each strut is a qubit: |0⟩ absent, |1⟩ present. The strut-number operator N̂ = |1⟩⟨1| is the
quantum version of the page's indicator s_e (N̂² = N̂ replaces s² = s). A flip operator X̂
creates and destroys struts, and H_e = ε N̂ + g X̂ is a Hermitian strut Hamiltonian: struts
appear and disappear by dynamics, not by hand. Compare Konopka–Markopoulou–Smolin. -/

def strutN : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
def strutX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- N̂ is a Hermitian projector: the quantum strut indicator, N̂² = N̂. -/
theorem strutN_projector : strutN * strutN = strutN ∧ strutN.IsHermitian := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [strutN, Matrix.mul_apply, Fin.sum_univ_two]
  · unfold Matrix.IsHermitian
    ext i j; fin_cases i <;> fin_cases j <;> simp [strutN, Matrix.conjTranspose_apply]

/-- X̂ swaps present and absent: X̂ N̂ X̂ = 1 − N̂. -/
theorem strut_flip : strutX * strutN * strutX = 1 - strutN := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [strutX, strutN, Matrix.mul_apply, Fin.sum_univ_two]

/-- The strut Hamiltonian ε N̂ + g X̂ is Hermitian for real ε, g. -/
theorem strut_hamiltonian_hermitian (ε g : ℝ) :
    ((ε : ℂ) • strutN + (g : ℂ) • strutX).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [strutN, strutX, Matrix.conjTranspose_apply]

/-- The plaquette energy vanishes exactly on flat panels (cos Φ = 1). -/
theorem ks_energy_zero_iff (Φ : ℝ) : ksEnergy Φ = 0 ↔ Real.cos Φ = 1 := by
  unfold ksEnergy; constructor <;> intro h <;> linarith

end QTS

/-
  QTS · QuantumStates
  Density matrices, Hermitian observables, no-signaling, no-cloning.
  Sections §20 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Matter.Dirac2D

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §20 Quantum states and operators

States are density matrices ρ on a finite Hilbert space (a truncated truss), and observables
are Hermitian operators. Unitary evolution preserves probability, and expectation values are
real. The Kogut–Susskind plaquette operator 2 − W − W† is a genuine observable. Local
operations on one end of an entangled strut cannot change the other end's state: ER=EPR
bridges carry no signal. Unknown states cannot be copied. -/

section QuantumStates
open Matrix

/-- Unitary evolution preserves total probability. -/
theorem unitary_preserves_trace {n : Type*} [Fintype n] [DecidableEq n]
    (U ρ : Matrix n n ℂ) (hU : Uᴴ * U = 1) : (U * ρ * Uᴴ).trace = ρ.trace := by
  rw [Matrix.trace_mul_cycle, hU, one_mul]

/-- Expectation values tr(ρH) of observables in Hermitian states are real. -/
theorem expectation_real {n : Type*} [Fintype n] (ρ H : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) (hH : H.IsHermitian) : star (ρ * H).trace = (ρ * H).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, hH.eq,
    Matrix.trace_mul_comm]

/-- The Kogut–Susskind plaquette operator 2 − W − W† is Hermitian for any W. -/
theorem ks_operator_hermitian {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    (1 + 1 - W - Wᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose]
  abel

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

/-- Bob's reduced state: partial trace over Alice. -/
def reducedB (ρ : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ a, ρ (a, b) (a, b')

/-- Alice applies a unitary U to her end only: ρ ↦ (U ⊗ 1) ρ (U ⊗ 1)†. -/
def localA (U : Matrix A A ℂ) (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun x y => ∑ a1, ∑ a2, U x.1 a1 * ρ (a1, x.2) (a2, y.2) * star (U y.1 a2)

omit [Fintype B] in
/-- No-signaling: nothing Alice does locally changes Bob's state. Entanglement across a
    strut (an ER=EPR bridge) cannot carry a message; a classical channel is required. -/
theorem no_signaling (U : Matrix A A ℂ) (hU : Uᴴ * U = 1) (ρ : Matrix (A × B) (A × B) ℂ) :
    reducedB (localA U ρ) = reducedB ρ := by
  ext b b'
  simp only [reducedB, localA]
  have hcol : ∀ a1 a2 : A, ∑ a, U a a1 * star (U a a2) = if a2 = a1 then 1 else 0 := by
    intro a1 a2
    have := congrFun (congrFun hU a2) a1
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  calc ∑ a, ∑ a1, ∑ a2, U a a1 * ρ (a1, b) (a2, b') * star (U a a2)
      = ∑ a1, ∑ a2, (∑ a, U a a1 * star (U a a2)) * ρ (a1, b) (a2, b') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a1, ρ (a1, b) (a1, b') := by
        refine Finset.sum_congr rfl fun a1 _ => ?_
        simp_rw [hcol, ite_mul, one_mul, zero_mul]
        simp

/-- No-cloning core: a cloner must preserve overlaps and square them, ⟨ψ|φ⟩ = ⟨ψ|φ⟩², so it
    can only copy states that are identical or orthogonal. -/
theorem no_cloning (z : ℂ) (h : z = z ^ 2) : z = 0 ∨ z = 1 := by
  have : z * (1 - z) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · right; linear_combination -h1

end QuantumStates

end QTS

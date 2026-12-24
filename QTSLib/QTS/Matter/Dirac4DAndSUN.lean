/-
  QTS · Dirac4DAndSUN
  3+1D Dirac; non-abelian Wilson loops.
  Sections §31 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Geometry.Schlafli2D

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §31 Matter in 3+1D and non-abelian gauge fields

Weyl-representation gamma matrices: the 3+1D Dirac operator squares to the mass shell, so
3+1D Dirac matter obeys E² = |p|² + m². Struts may carry any matrix group (SU(2), SU(3) for
the weak and strong forces): the Wilson loop around a plaquette transforms by conjugation,
so its trace is gauge invariant. -/

def g0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
def g1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
def g2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0]
def g3 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

/-- 3+1D Dirac operator squares to the mass shell: (Eγ⁰ − p·γ)² = (E² − |p|²)·1. -/
theorem dirac_square_4d (E px py pz : ℂ) :
    (E • g0 - px • g1 - py • g2 - pz • g3) * (E • g0 - px • g1 - py • g2 - pz • g3) =
      (E ^ 2 - px ^ 2 - py ^ 2 - pz ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g0, g1, g2, g3, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Non-abelian holonomy: under joint transformations g_x (with g_x⁻¹ g_x = 1), the plaquette
    Wilson loop U₀₁U₁₂U₂₃U₃₀ is conjugated by g₀. -/
theorem holonomy_conjugates {N : Type*} [Fintype N] [DecidableEq N]
    (g gi : Fin 4 → Matrix N N ℂ) (hinv : ∀ i, gi i * g i = 1)
    (U01 U12 U23 U30 : Matrix N N ℂ) :
    (g 0 * U01 * gi 1) * (g 1 * U12 * gi 2) * (g 2 * U23 * gi 3) * (g 3 * U30 * gi 0) =
      g 0 * (U01 * U12 * U23 * U30) * gi 0 := by
  have h : ∀ i X, gi i * (g i * X) = X := fun i X => by
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  simp only [Matrix.mul_assoc, h]

/-- …so the Wilson-loop trace, the non-abelian plaquette energy, is gauge invariant. -/
theorem wilson_loop_invariant {N : Type*} [Fintype N] [DecidableEq N]
    (W g ginv : Matrix N N ℂ) (hg : ginv * g = 1) : (g * W * ginv).trace = W.trace := by
  rw [Matrix.trace_mul_cycle, hg, Matrix.one_mul]

end QTS

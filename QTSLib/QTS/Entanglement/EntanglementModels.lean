/-
  QTS · EntanglementModels
  Maximally entangled state; every potential is a truss.
  Sections §39 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Calibration.LambdaAndThroats

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §39 Entanglement computed, not assumed; every potential is a truss

The maximally entangled state of two d-level joints has reduced state 1/d · 1, computed
from the state, so its Schmidt weights are 1/d and its entropy is log d (§15). And for any
symmetric strut weights and any potential there is a truss realising them. -/

/-- |Φ⟩⟨Φ| for the maximally entangled state (1/√d) Σ_a |a a⟩. -/
noncomputable def maxEnt (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then (1 / d : ℂ) else 0

theorem maxEnt_reduced (d : ℕ) :
    reducedB (maxEnt d) = (1 / d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext b b'
  simp only [reducedB, maxEnt, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : b = b'
  · subst h; simp [Finset.sum_ite_eq']
  · simp only [h, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with hh
    · exact absurd (hh.1.symm.trans hh.2) h
    · rfl

/-- Every symmetric, nonnegative strut field and every potential define a truss. -/
noncomputable def QTSTruss.ofPotential {V : Type*} [Fintype V] [DecidableEq V] (G : ℝ)
    (hG : 0 < G) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hn : ∀ x y, 0 ≤ w x y)
    (φ : V → ℝ) : QTSTruss V where
  G := G
  G_pos := hG
  w := w
  w_symm := hs
  w_nonneg := hn
  φ := φ
  ρ := fun x => lap w φ x / (4 * π * G)
  poisson x := by have := Real.pi_pos; field_simp

end QTS

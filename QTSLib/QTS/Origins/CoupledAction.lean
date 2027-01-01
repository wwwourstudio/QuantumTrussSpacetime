/-
Author: Uncle Ted.
Preliminary coupled-action algebra; no claim of nonlinear Einstein recovery.
-/
import QTS.Origins.Falling

namespace QTS

/-! ## §97 Coupled sources

What a correction to the matter source of §85 must do once matter no longer follows its free wave rule.
Preliminary algebra: nothing here recovers the nonlinear equations of general relativity. -/

namespace CoupledAction

/-- The free matter equation residual controls the exact source divergence. -/
theorem residual_identity (w : Fin 4 → ℝ) (M : ℝ) (q r : Node → ℝ)
    (rule : ∀ x, wave w q x = M * q x + r x) (j : Fin 4) (x : Node) :
    ∑ i, w i * back i (matter q i j) x =
      q (x + step j) * r x - q x * r (x + step j) := by
  rw [push_law w (fun y => M * q y + r y) q rule j x]
  ring

/-- A correction to the matter source must carry the opposite divergence.
    This is a necessary condition, not an existence theorem. -/
theorem correction_required (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0)
    (κ : ℝ) (hκ : κ ≠ 0) (h C : Fin 4 → Fin 4 → Node → ℝ)
    (q : Node → ℝ)
    (law : ∀ i j, bend w h i j = κ • (matter q i j + C i j))
    (j : Fin 4) :
    (∑ i, w i • backL i (C i j)) =
      -(∑ i, w i • backL i (matter q i j)) := by
  have e := only_conserved_sources w hw κ hκ h
    (fun i j => matter q i j + C i j) law j
  simp only [map_add, smul_add, Finset.sum_add_distrib] at e
  exact eq_neg_of_add_eq_zero_right e

/-- A scalar interaction prototype: exact mixed finite variation. -/
noncomputable def interaction (c h q : ℝ) : ℝ := c * h * q ^ 2

theorem mixed_variation (c h q u v : ℝ) :
    interaction c (h + u) (q + v) - interaction c (h + u) q -
      interaction c h (q + v) + interaction c h q =
      c * u * (2 * q * v + v ^ 2) := by
  unfold interaction
  ring

end CoupledAction
end QTS

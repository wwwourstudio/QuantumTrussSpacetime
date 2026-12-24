/-
  QTS · SpecialRelativity
  Boosts, rapidity addition, light cone, v ≤ c.
  Sections §11 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Quantum.QuantumTimeBudget

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §11 Special relativity: time as a real dimension

A boost with rapidity η mixes ct and x. It preserves the interval (ct)² − x², composes by
adding rapidities, maps light rays to light rays, and no particle outruns c. -/

/-- Boosts preserve the Minkowski interval. -/
theorem boost_preserves_interval (η ct x : ℝ) :
    (Real.cosh η * ct - Real.sinh η * x) ^ 2 - (Real.cosh η * x - Real.sinh η * ct) ^ 2
      = ct ^ 2 - x ^ 2 := by
  linear_combination (ct ^ 2 - x ^ 2) * Real.cosh_sq_sub_sinh_sq η

/-- Boosts compose by adding rapidities (time coordinate). -/
theorem boost_compose_time (η₁ η₂ ct x : ℝ) :
    Real.cosh η₂ * (Real.cosh η₁ * ct - Real.sinh η₁ * x)
      - Real.sinh η₂ * (Real.cosh η₁ * x - Real.sinh η₁ * ct)
      = Real.cosh (η₁ + η₂) * ct - Real.sinh (η₁ + η₂) * x := by
  rw [Real.cosh_add, Real.sinh_add]; ring

/-- Boosts compose by adding rapidities (space coordinate). -/
theorem boost_compose_space (η₁ η₂ ct x : ℝ) :
    Real.cosh η₂ * (Real.cosh η₁ * x - Real.sinh η₁ * ct)
      - Real.sinh η₂ * (Real.cosh η₁ * ct - Real.sinh η₁ * x)
      = Real.cosh (η₁ + η₂) * x - Real.sinh (η₁ + η₂) * ct := by
  rw [Real.cosh_add, Real.sinh_add]; ring

/-- Light rays are null in every frame: if (ct)² = x² then (ct′)² = x′². -/
theorem light_cone_invariant (η ct x : ℝ) (hnull : ct ^ 2 = x ^ 2) :
    (Real.cosh η * ct - Real.sinh η * x) ^ 2 = (Real.cosh η * x - Real.sinh η * ct) ^ 2 := by
  have := boost_preserves_interval η ct x
  linarith

/-- No particle outruns light. For E² = p²c² + m²c⁴ the group velocity pc²/E never exceeds c,
    at any momentum. -/
theorem group_velocity_le_c (c p m E : ℝ) (hE : 0 < E)
    (hdisp : E ^ 2 = p ^ 2 * c ^ 2 + m ^ 2 * c ^ 4) :
    (p * c ^ 2 / E) ^ 2 ≤ c ^ 2 := by
  rw [div_pow, div_le_iff₀ (by positivity), hdisp]
  nlinarith [sq_nonneg (m * c ^ 3), sq_nonneg c]

end QTS

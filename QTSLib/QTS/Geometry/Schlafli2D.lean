/-
  QTS · Schlafli2D
  Schläfli's identity in 2D.
  Sections §30 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Quantum.QuantumRegge

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §30 Schläfli's identity, proved in 2D

In 2D the hinges are vertices (volume 1), and Schläfli says the angle variations sum to
zero. Here that follows from Euclid: along any smooth deformation of a nondegenerate triangle
in the plane, the three angles always sum to π, so their derivatives sum to 0. The 3D and
4D cases remain the structure field of `Regge4`. -/

open EuclideanGeometry in
theorem schlafli_2d (p q r : ℝ → EuclideanSpace ℝ (Fin 2)) (hq : ∀ t, q t ≠ p t)
    (t₀ d₁ d₂ d₃ : ℝ)
    (h₁ : HasDerivAt (fun t => ∠ (p t) (q t) (r t)) d₁ t₀)
    (h₂ : HasDerivAt (fun t => ∠ (q t) (r t) (p t)) d₂ t₀)
    (h₃ : HasDerivAt (fun t => ∠ (r t) (p t) (q t)) d₃ t₀) : d₁ + d₂ + d₃ = 0 := by
  have hsum := (h₁.add h₂).add h₃
  have hπ : HasDerivAt (fun _ : ℝ => π) (d₁ + d₂ + d₃) t₀ := by
    convert hsum using 1
    funext t; simp only [Pi.add_apply]
    exact (angle_add_angle_add_angle_eq_pi (r t) (hq t)).symm
  exact hπ.unique (hasDerivAt_const t₀ π)

end QTS

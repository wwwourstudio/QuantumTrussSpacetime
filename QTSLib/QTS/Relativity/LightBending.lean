/-
  QTS · LightBending
  GR's isotropic optical index.
  Sections §37 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Relativity.LorentzianHingesAndWaves

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §37 Light bending: GR's isotropic optical index

In isotropic coordinates with u = GM/(2rc²) the Schwarzschild metric has spatial factor
ψ = 1 + u and lapse N = (1 − u)/(1 + u) (both taken from GR). The optical index from the
spatial factor alone is ψ² = 1 + 2u + u²; with the lapse it is ψ²/N = 1 + 4u + u²(7 + u)/(1 − u).
The first-order term, which sets light deflection, doubles. -/

theorem optical_index_spatial (u : ℝ) : (1 + u) ^ 2 = 1 + 2 * u + u ^ 2 := by ring

theorem optical_index_full (u : ℝ) (hu : u ≠ 1) :
    (1 + u) ^ 3 / (1 - u) = 1 + 4 * u + u ^ 2 * (7 + u) / (1 - u) := by
  have : (1 : ℝ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  field_simp; ring

end QTS

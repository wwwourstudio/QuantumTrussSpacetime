/-
  QTS · ClosedTrussAndOrbits
  Closed truss is neutral; Kepler's third law.
  Sections §13, §14 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Gravity.BlackHoles

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §13 Closed truss: mass must be compaction excess

On a closed (finite, boundaryless) truss, summing Gauss's law over every joint leaves no
boundary. So Poisson's equation is solvable only if total source mass is zero. That is why
QTS sources gravity with excess compaction m⋆(n − n̄), whose total vanishes, while c_L
(§5) uses total density m⋆n. -/

section Closed
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem closed_truss_neutral (G : ℝ) (hG : G ≠ 0) (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (φ ρ : V → ℝ) (poisson : ∀ x, lap w φ x = 4 * π * G * ρ x) :
    ∑ x, ρ x = 0 := by
  have h := gauss_law G w hw φ ρ poisson Finset.univ
  have h0 : boundaryFlux w φ Finset.univ = 0 := by simp [boundaryFlux]
  rw [h0] at h
  have hc : 4 * π * G ≠ 0 := by have := Real.pi_pos; positivity
  exact (mul_eq_zero.mp h.symm).resolve_left hc

omit [DecidableEq V] in
/-- Compaction excess sums to zero whenever n̄ is the mean joint density. -/
theorem compaction_excess_neutral (mstar : ℝ) (n : V → ℝ) (hV : 0 < Fintype.card V) :
    ∑ x, mstar * (n x - (∑ y, n y) / Fintype.card V) = 0 := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  right; field_simp; ring

end Closed
/-! ## §14 Orbits from truss gravity -/

/-- Kepler's third law for circular orbits: from g = GM/r² (§9b) and centripetal balance
    v²/r = g, the period T = 2πr/v satisfies T² = 4π²r³/(GM). -/
theorem kepler_third (G M r v : ℝ) (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) (_hv : 0 < v)
    (balance : v ^ 2 / r = G * M / r ^ 2) :
    (2 * π * r / v) ^ 2 = 4 * π ^ 2 * r ^ 3 / (G * M) := by
  have hv2 : v ^ 2 = G * M / r := by
    field_simp at balance ⊢; nlinarith [balance]
  rw [div_pow, hv2]; field_simp; ring

end QTS

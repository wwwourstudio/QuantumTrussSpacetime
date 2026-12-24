/-
  QTS · U1Gauge
  Kogut–Susskind U(1): gauge invariance, energy bounds, EPR entropy.
  Sections §15 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Gravity.ClosedTrussAndOrbits

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §15 Quantum gauge sector (Kogut–Susskind, U(1))

Each strut carries a phase a_xy. A gauge transformation at joints is a ↦ a + θ_x − θ_y. The
plaquette holonomy Φ is the sum of phases around a panel, and the magnetic energy is
−(W + W† − 2) = 2 − 2cos Φ. Read Φ as the panel's deficit angle and the quantum curvature
energy reduces to the Regge term at small curvature. -/

/-- Holonomy around a 4-joint panel x₁→x₂→x₃→x₄→x₁. -/
def holonomy (a : Fin 4 → Fin 4 → ℝ) : ℝ := a 0 1 + a 1 2 + a 2 3 + a 3 0

/-- Gauge invariance: the holonomy does not change under any joint phases θ. -/
theorem holonomy_gauge_invariant (a : Fin 4 → Fin 4 → ℝ) (θ : Fin 4 → ℝ) :
    holonomy (fun x y => a x y + θ x - θ y) = holonomy a := by
  unfold holonomy; ring

/-- Kogut–Susskind plaquette energy for U(1). -/
noncomputable def ksEnergy (Φ : ℝ) : ℝ := 2 - 2 * Real.cos Φ

/-- The plaquette energy is nonnegative, vanishes for flat panels, and is at most Φ². The
    small-curvature limit is the Regge/Einstein–Hilbert form. -/
theorem ks_energy_bounds (Φ : ℝ) : 0 ≤ ksEnergy Φ ∧ ksEnergy Φ ≤ Φ ^ 2 := by
  unfold ksEnergy
  refine ⟨by linarith [Real.cos_le_one Φ], ?_⟩
  linarith [Real.one_sub_sq_div_two_le_cos (x := Φ)]

theorem ks_energy_flat : ksEnergy 0 = 0 := by simp [ksEnergy]

/-- An EPR strut of local dimension d (Schmidt weights 1/d) has entanglement entropy log d.
    This is the strut strength S_e in γ_S Σ S_e. It is a number computed from the state, not a
    linear operator; the operator form is the modular Hamiltonian −log ρ_A. -/
theorem epr_strut_entropy (d : ℕ) (hd : 0 < d) :
    ∑ _i : Fin d, Real.negMulLog (1 / (d : ℝ)) = Real.log d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.negMulLog, one_div, Real.log_inv]
  field_simp

/-- Entropy of any probability weight is nonnegative. -/
theorem entropy_term_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ Real.negMulLog p :=
  Real.negMulLog_nonneg h0 h1

end QTS

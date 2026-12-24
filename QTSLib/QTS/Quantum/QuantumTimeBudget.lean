/-
  QTS · QuantumTimeBudget
  Margolus–Levitin: Zeno supertasks need unbounded energy.
  Sections §10 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Gravity.TrussGravity

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §10 Quantum time budget: one ħ/E law

Two uses of the same energy–time scale:
* Ford–Roman (§6): negative energy over time τ ≤ ħ/τ.
* Margolus–Levitin: an orthogonal state change takes at least πħ/(2E). -/

/-- Minimum energy to complete one step in time t (Margolus–Levitin). -/
noncomputable def mlEnergy (t : ℝ) : ℝ := π * K.ħ / (2 * t)

/-- Zeno supertasks are physically impossible: the k-th step takes t₀/2^k, so it needs
    energy ≥ πħ 2^k/(2t₀), which beats any finite budget. This replaces the original
    `oracle` definition, which said nothing about physics. -/
theorem zeno_unbounded_energy (t₀ Emax : ℝ) (ht : 0 < t₀) :
    ∃ k : ℕ, Emax < mlEnergy K (t₀ / 2 ^ k) := by
  have hħ := K.ħ_pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Emax * (2 * t₀) / (π * K.ħ)) one_lt_two
  refine ⟨k, ?_⟩
  unfold mlEnergy
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_lt_iff₀ (by positivity)] at hk
  rw [lt_div_iff₀ (by positivity)]
  have : Emax * (2 * (t₀ / 2 ^ k)) * 2 ^ k = Emax * (2 * t₀) := by field_simp
  nlinarith [this, Real.pi_pos]

end QTS

/-
  QTS · LambdaAndThroats
  Λ against the Planck scale; DC-1 with O(1) factors.
  Sections §38 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Relativity.LightBending

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §38 Calibration and explicit uncertainty

Λ expressed against the Planck scale is ρ_Λ/ρ_P = Λℓ_p²/(8π); with Λ = 1.1056e-52 m⁻² (Planck
2018) it lies between 10⁻¹²⁴ and 10⁻¹²²: the cosmological-constant problem, quantified, not
explained. DC-1 with explicit O(1) factors α, β, γ gives r² ≤ (β/(αγ)) ℓ_p². -/

theorem cc_ratio (Λ : ℝ) :
    (Λ * K.c ^ 2 / (8 * π * K.G)) / (K.c ^ 5 / (K.ħ * K.G ^ 2)) = Λ * lp2 K / (8 * π) := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos; have := Real.pi_pos
  unfold lp2; field_simp

theorem lambda_hierarchy :
    (1e-124 : ℝ) < 1.1056e-52 * lp2 SI / (8 * π) ∧ 1.1056e-52 * lp2 SI / (8 * π) < 1e-122 := by
  obtain ⟨h1, h2⟩ := SI_planck_area
  have p3 := Real.pi_gt_three; have p4 := Real.pi_le_four
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- DC-1 with explicit O(1) factors: α c⁴ r/G ≤ β ħ /(γ r/c) ⇒ r² ≤ (β/(αγ)) ℓ_p². -/
theorem dc1_general (r α β γ : ℝ) (hr : 0 < r) (hα : 0 < α) (_hβ : 0 < β) (hγ : 0 < γ)
    (h : α * K.c ^ 4 * r / K.G ≤ β * K.ħ / (γ * r / K.c)) :
    r ^ 2 ≤ β / (α * γ) * lp2 K := by
  have hc := K.c_pos; have hG := K.G_pos; have hħ := K.ħ_pos
  rw [div_le_div_iff₀ hG (by positivity)] at h
  have e : α * K.c ^ 4 * r * (γ * r / K.c) = α * γ * K.c ^ 3 * r ^ 2 := by field_simp
  rw [e] at h
  unfold lp2
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  nlinarith [h]

end QTS

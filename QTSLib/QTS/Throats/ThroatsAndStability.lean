/-
  QTS · ThroatsAndStability
  DC-1 throat bound, snap-through, RG irrelevance of Lorentz violation.
  Sections §6, §7, §8 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Waves.LatticeWaves

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §6 DC-1: traversable throats are Planck-sized

Assumptions, stated explicitly:
* Morris–Thorne requirement: exotic energy needed for a throat of radius r is c⁴r/G.
* Ford–Roman inequality: negative energy available over sampling time τ is at most ħ/τ.
* Sampling time = light-crossing time of the throat, τ = r/c.
These are order-of-magnitude scalings; O(1) factors are dropped. -/

theorem dc1_throat_bound (r : ℝ) (hr : 0 < r)
    (h : K.c ^ 4 * r / K.G ≤ K.ħ / (r / K.c)) : r ≤ lp K := by
  have hc := K.c_pos; have hG := K.G_pos; have hħ := K.ħ_pos
  rw [div_div_eq_mul_div, div_le_div_iff₀ hG hr] at h
  have h2 : r ^ 2 ≤ lp2 K := by
    unfold lp2
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [lp, Real.le_sqrt hr.le (lp2_pos K).le]
  exact h2

/-- At r = ℓ_p the requirement equals the Planck energy (≈ 1.956 × 10⁹ J in SI). -/
theorem dc1_saturation : K.c ^ 4 * lp K / K.G = Ep K := rfl
/-! ## §7 ULS-2 snap-through -/

noncomputable def Veff (A k r₀ r : ℝ) : ℝ := -A * r⁻¹ + k / 2 * (r - r₀) ^ 2
noncomputable def dVeff (A k r₀ r : ℝ) : ℝ := A / r ^ 2 + k * (r - r₀)
noncomputable def d2Veff (A k r : ℝ) : ℝ := -2 * A / r ^ 3 + k

theorem hasDerivAt_Veff (A k r₀ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (Veff A k r₀) (dVeff A k r₀ r) r := by
  have h1 := (hasDerivAt_inv hr).const_mul (-A)
  have h2 := ((hasDerivAt_id r).sub_const r₀).pow 2 |>.const_mul (k / 2)
  have := h1.add h2
  unfold Veff dVeff
  convert this using 1
  · ext y; simp only [Pi.add_apply, Pi.pow_apply, id]
  · simp only [id]; norm_num; field_simp

theorem hasDerivAt_dVeff (A k r₀ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (dVeff A k r₀) (d2Veff A k r) r := by
  have h1 : HasDerivAt (fun x : ℝ => A * (x ^ 2)⁻¹) (A * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    have := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul A
    convert this using 2; simp
  have h2 := ((hasDerivAt_id r).sub_const r₀).const_mul k
  have := h1.add h2
  unfold dVeff d2Veff
  convert this using 1
  · ext x; simp [div_eq_mul_inv]
  · field_simp

/-- Limit point: V′ = 0 and V″ = 0 at r > 0 iff r = 2r₀/3 and k = 27A/(4r₀³). -/
theorem snap_through (A k r₀ r : ℝ) (hA : 0 < A) (hr : 0 < r) (hr₀ : 0 < r₀) :
    (dVeff A k r₀ r = 0 ∧ d2Veff A k r = 0) ↔
      (r = 2 * r₀ / 3 ∧ k = 27 * A / (4 * r₀ ^ 3)) := by
  unfold dVeff d2Veff
  have hr' := hr.ne'
  constructor
  · rintro ⟨h1, h2⟩
    have hk : k = 2 * A / r ^ 3 := by
      have : -2 * A / r ^ 3 = -(2 * A / r ^ 3) := by ring
      linarith
    subst hk
    have hAm : A * (3 * r - 2 * r₀) = 0 := by
      field_simp at h1; linarith
    rcases mul_eq_zero.mp hAm with hA0 | hr3
    · exact absurd hA0 hA.ne'
    · have hrc : r = 2 * r₀ / 3 := by linarith
      refine ⟨hrc, ?_⟩
      rw [hrc]; field_simp; ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring
/-! ## §8 C-4: RG flow makes Lorentz violation irrelevant

μ dΔ/dμ = bΔ. In t = ln μ this is dΔ/dt = bΔ, solved by Δ = Δ₀ e^{bt}. -/

theorem rg_solution (Δ₀ b t : ℝ) :
    HasDerivAt (fun t => Δ₀ * Real.exp (b * t)) (b * (Δ₀ * Real.exp (b * t))) t := by
  have := ((hasDerivAt_id' t).const_mul b).exp.const_mul Δ₀
  convert this using 1; ring

/-- For b > 0, Δ → 0 as μ → 0 (t → −∞): emergent Lorentz invariance in the infrared. -/
theorem rg_irrelevant (Δ₀ b : ℝ) (hb : 0 < b) :
    Tendsto (fun t => Δ₀ * Real.exp (b * t)) atBot (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hb)
  simpa using h.const_mul Δ₀

end QTS

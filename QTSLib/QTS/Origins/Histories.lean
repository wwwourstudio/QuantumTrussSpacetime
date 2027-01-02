/-
  QTS · Towards stationary action
  Two steps towards stationary action, from adding up histories.
  Section §102 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.SmoothLimit

open Real Filter Topology

namespace QTS

/-! ## §102 Towards stationary action

Stationary action is assumed in §98 and §100. This section takes two steps towards it from a simpler rule, Feynman's:
every history counts, and each carries an arrow that turns with its action.

* Add up Regge's equation with matter over all lengths of one strut, each history with its arrow. The sum is exactly ħ
  times a sum over the slope of the weight φ: `gravity_over_histories`.
* Where the action is never stationary, the whole sum is at most ħ times a fixed number: `others_cancel`.

What is not proved. That only histories near a stationary action survive when ħ is small: this also needs them to add up
to more than order ħ, which is the standard conclusion. The sums are not divided by the total weight, so they are not yet
averages. That nature adds up histories is assumed, and G is not predicted. -/

namespace Histories
open MeasureTheory

/-- The weight of a history with action s: a turning arrow of length one. -/
noncomputable def arrow (ħ s : ℝ) : ℂ := Complex.exp ((s / ħ : ℝ) * Complex.I)

theorem arrow_norm (ħ s : ℝ) : ‖arrow ħ s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem arrow_moves (ħ : ℝ) (A : ℝ → ℝ) (A' t : ℝ) (h : HasDerivAt A A' t) :
    HasDerivAt (fun t => arrow ħ (A t)) (arrow ħ (A t) * ((A' / ħ : ℝ) * Complex.I)) t :=
  ((h.div_const ħ).ofReal_comp.mul_const Complex.I).cexp

/-- The sum over histories, when the slope of the action is known wherever the weight φ is not zero. -/
theorem histories_core (ħ : ℝ) (hħ : ħ ≠ 0) (A L φ φ' : ℝ → ℝ)
    (d : ∀ t, HasDerivAt (fun t => (φ t : ℂ) * arrow ħ (A t))
      ((φ' t : ℂ) * arrow ħ (A t) + (Complex.I / ħ) * (((φ t * L t : ℝ) : ℂ) * arrow ħ (A t))) t)
    (i0 : Integrable fun t => (φ t : ℂ) * arrow ħ (A t)) (i1 : Integrable fun t => (φ' t : ℂ) * arrow ħ (A t))
    (i2 : Integrable fun t => ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t)) :
    ∫ t, ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t) = Complex.I * ħ * ∫ t, (φ' t : ℂ) * arrow ħ (A t) := by
  have k := integral_eq_zero_of_hasDerivAt_of_integrable d (i1.add (i2.const_mul _)) i0
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at k
  have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have e : (Complex.I * ħ) * ((Complex.I / ħ) * ∫ t, ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t))
      = -∫ t, ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t) := by
    field_simp; rw [Complex.I_sq]; ring
  rw [eq_neg_of_add_eq_zero_right k] at e
  linear_combination e

theorem arrow_integrable (ħ : ℝ) (A φ : ℝ → ℝ) (hA : Continuous A) (hφ : Integrable φ) :
    Integrable fun t => (φ t : ℂ) * arrow ħ (A t) := by
  have c : Continuous fun t => arrow ħ (A t) := by unfold arrow; fun_prop
  refine hφ.norm.mono' (hφ.ofReal.aestronglyMeasurable.mul c.aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [norm_mul, arrow_norm, mul_one, Complex.norm_real]

/-- **Where no action is stationary, histories nearly cancel.** Where the slope L of the action is never zero, all the arrows
    together are no longer than ħ times a fixed number. So when ħ is small, they add up to little. -/
theorem others_cancel (ħ : ℝ) (hħ : 0 < ħ) (A L φ ψ' : ℝ → ℝ) (hA : ∀ t, HasDerivAt A (L t) t)
    (slope : ∀ t, L t ≠ 0) (hψ : ∀ t, HasDerivAt (fun t => φ t / L t) (ψ' t) t)
    (i0 : Integrable φ) (i1 : Integrable fun t => φ t / L t) (i2 : Integrable ψ') :
    ‖∫ t, (φ t : ℂ) * arrow ħ (A t)‖ ≤ ħ * ∫ t, |ψ' t| := by
  have cA : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have back : ∀ t, φ t / L t * L t = φ t := fun t => div_mul_cancel₀ _ (slope t)
  have k := histories_core ħ hħ.ne' A L (fun t => φ t / L t) ψ' (fun t => by
      refine ((hψ t).ofReal_comp.mul (arrow_moves ħ A _ t (hA t))).congr_deriv ?_
      push_cast; ring) (arrow_integrable ħ A _ cA i1) (arrow_integrable ħ A _ cA i2)
      (by simp only [back]; exact arrow_integrable ħ A φ cA i0)
  simp only [back] at k
  rw [k, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hħ.le]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) hħ.le
  exact integral_congr_ae (.of_forall fun t => by simp [arrow_norm])

/-- **The law of gravity, summed over histories.** On any truss, add up every length t of a strut k, each history
    with its arrow. Regge's equation with matter, summed like this, is then ħ times a sum over the slope
    of the weight φ. No stationary action is assumed. φ says which lengths are counted, all of them real geometries. -/
theorem gravity_over_histories {Ed H : Type*} [Fintype Ed] [Fintype H] [DecidableEq Ed] (R : Regge4 Ed H)
    (ℓ : Ed → ℝ) (k : Ed) (G ħ : ℝ) (hħ : ħ ≠ 0) (Sm : (Ed → ℝ) → ℝ) (T φ φ' : ℝ → ℝ)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (real : ∀ t ∈ tsupport φ, Function.update ℓ k t ∈ R.admissible)
    (push : ∀ t ∈ tsupport φ, HasDerivAt (fun t => Sm (Function.update ℓ k t)) (T t) t) :
    let A := fun t => R.action (Function.update ℓ k t) / (8 * π * G) + Sm (Function.update ℓ k t)
    let L := fun t => (∑ h, R.dArea h k (Function.update ℓ k t) * R.δ h (Function.update ℓ k t)) / (8 * π * G) + T t
    (Integrable fun t => (φ t : ℂ) * arrow ħ (A t)) → (Integrable fun t => (φ' t : ℂ) * arrow ħ (A t)) →
    (Integrable fun t => ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t)) →
    ∫ t, ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t) = Complex.I * ħ * ∫ t, (φ' t : ℂ) * arrow ħ (A t) := by
  intro A L i0 i1 i2
  refine histories_core ħ hħ A L φ φ' (fun t => ?_) i0 i1 i2
  by_cases s : t ∈ tsupport φ
  · have e := regge_eom R (Function.update ℓ k t) (real t s) k
    simp only [Function.update_idem, Function.update_self] at e
    have e' : HasDerivAt (fun r => R.action (Function.update ℓ k r))
        (∑ h, R.dArea h k (Function.update ℓ k t) * R.δ h (Function.update ℓ k t)) t := by
      have q := HasDerivAt.comp_sub_const (x := t) (a := t) (by simpa using e)
      simpa using q
    have hA : HasDerivAt A (L t) t := (e'.div_const _).add (push t s)
    refine ((hφ t).ofReal_comp.mul (arrow_moves ħ A _ t hA)).congr_deriv ?_
    push_cast; ring
  · have z : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp s
    have z0 : φ t = 0 := z.self_of_nhds
    have z1 : φ' t = 0 := (hφ t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq z)
    have f0 : (fun t => (φ t : ℂ) * arrow ħ (A t)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [z] with r hr
      simp [show φ r = 0 from hr]
    simpa [z0, z1] using (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq f0

/-- **What dropping two things together measures.** If bodies 1 and 2 feel gravity with strengths 1 + ε₁ and 1 + ε₂,
    the difference in their fall gives the difference in their coupling, exactly. -/
theorem falling_measures_coupling (g ε₁ ε₂ : ℝ) (hg : g ≠ 0) (h1 : -1 < ε₁) (h2 : -1 < ε₂) :
    ε₁ - ε₂ = 2 * (g * (1 + ε₁) - g * (1 + ε₂)) / (g * (1 + ε₁) + g * (1 + ε₂)) * (1 + (ε₁ + ε₂) / 2) := by
  have s : 1 + ε₁ + (1 + ε₂) ≠ 0 := by linarith
  rw [← mul_add, ← mul_sub, mul_left_comm, mul_div_mul_left _ _ hg, div_mul_eq_mul_div, eq_div_iff s]
  ring
end Histories

end QTS

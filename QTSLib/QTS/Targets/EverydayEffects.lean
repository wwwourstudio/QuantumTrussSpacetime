/-
  QTS · EverydayEffects
  Why short struts do not by themselves hide the preferred frame.
  Sections §76 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.OnePrinciple

open Real Filter Topology

namespace QTS

/-! ## §76 The everyday-effects problem

Real struts are never at rest: quantum theory gives each a zero-point stretch. If strut energy is not
exactly quadratic, say d²/2 + g·d⁴/4, that jitter stiffens the strut and raises the speed of the
waves on it.

* On a chain the mean square stretch is 2/π in strut units, **whatever the strut length**
  (`jitter_any_spacing`). Shorter struts do not make the effect smaller. That is the heart of the
  objection by Collins and others.
* In the simplest (mean-field) estimate the squared speed becomes 1 + 6g/π (`speedSq`).
* Two kinds of wave whose speeds agree to within δ must have g equal to within πδ/6 (`tuning`). For
  δ = 10⁻¹⁵ the couplings must match to about 5 parts in 10¹⁶.

So the objection stands, in a sharper form: QTS needs a reason for all matter and light to share the
same coupling, such as a symmetry. Nothing in the truss provides one yet.

**Assumed:** one dimension, smooth time, and the mean-field rule stiffness = 1 + 3g⟨d²⟩. -/

section EverydayEffects

/-- Mean square zero-point stretch of a strut of length a (ħ = c = 1, in strut units): each wave of
    frequency ω adds ω/2, with ω = 2 sin(ka/2), averaged over one period of k. -/
noncomputable def jitter (a : ℝ) : ℝ := a / (2 * π) * ∫ k in (0 : ℝ)..(2 * π / a), Real.sin (k * a / 2)

/-- The jitter is 2/π for every strut length. -/
theorem jitter_any_spacing (a : ℝ) (ha : 0 < a) : jitter a = 2 / π := by
  have pi0 := Real.pi_pos
  have h : ∫ k in (0 : ℝ)..(2 * π / a), Real.sin (k * a / 2) = 4 / a := by
    have e : (fun k : ℝ => Real.sin (k * a / 2)) = fun k => Real.sin (k * (a / 2)) := by
      funext k; congr 1; ring
    rw [e, intervalIntegral.integral_comp_mul_right (fun x => Real.sin x) (by positivity),
      integral_sin, show 2 * π / a * (a / 2) = π by field_simp]
    simp; field_simp; norm_num
  unfold jitter
  rw [h]; field_simp; norm_num

/-- Squared wave speed when struts have a quartic term g, in the mean-field estimate. -/
noncomputable def speedSq (a g : ℝ) : ℝ := 1 + 3 * g * jitter a

/-- Equal speeds to within δ force equal couplings to within πδ/6, at any strut length. -/
theorem tuning (a g₁ g₂ δ : ℝ) (ha : 0 < a) (h : |speedSq a g₁ - speedSq a g₂| ≤ δ) :
    |g₁ - g₂| ≤ π * δ / 6 := by
  have pi0 := Real.pi_pos
  have e : speedSq a g₁ - speedSq a g₂ = 6 / π * (g₁ - g₂) := by
    unfold speedSq; rw [jitter_any_spacing a ha]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity)] at h
  rw [le_div_iff₀ (by norm_num)]
  have := mul_le_mul_of_nonneg_left h pi0.le
  have e2 : π * (6 / π * |g₁ - g₂|) = |g₁ - g₂| * 6 := by field_simp
  linarith

end EverydayEffects

end QTS

/-
  QTS · CosmicRayTest
  Whether Planck-length struts survive ultra-high-energy cosmic rays, and what that asks of matter.
  Sections §59 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.SpaceTravel

open Real Filter Topology

namespace QTS

/-! ## §59 The cosmic-ray test

Can Planck-length struts survive the arrival of 10²⁰ eV cosmic rays (§58)? That depends on whether
matter follows the same wave rule as light and gravity, E² = m² + Σᵢ(2 sin(kᵢa/2)/a)² (ħ = c = 1).

**Same rule: a single particle is safe, exactly.** It can never shed a quantum with energy left
over, in any number of dimensions and at any energy (`no_radiation`, `no_radiation_strict`).

**Different rules: ruled out by light, not by gravity.** If matter kept to E = pc while waves lag,
leading-order rates (inputs here, not derived from the truss) give stopping lengths of about
24192·ℓ_p/x⁷ for gravity and 240·ℓ_p/(αx³) for light, x being the energy in Planck units. At 10²⁰ eV
these are over 10²⁶ m (`gravity_stopping`) and about a micrometre (`light_stopping`).

**What the matter of §19 does.** Along one strut direction the Wilson rule equals the wave rule iff
r² = 1 (`wilson_matches_iff`), so this test fixes a number that was free. Off the axes of a cubic
truss it does not match even then (`wilson_mismatch`), so on such a truss Wilson matter fails.
A repair exists: Dirac matter built on half-steps, pᵢ = 2 sin(kᵢa/2)/a, obeys the wave rule in every
direction (`half_step_dirac`). Its extra species ("doublers") are not dealt with here.

**Still open.** A proton shares its momentum among quarks, and a shared bundle holds more energy
than one quantum with the same total (`bundle_excess`): at 10²⁰ eV enough to make over 200 GeV of
new mass (`bundle_mass`). Whether that energy is released fast enough to stop protons is not
computed; if it is, Planck-length struts fail. -/

section OneRule

theorem abs_sin_add_le' (x y : ℝ) : |Real.sin (x + y)| ≤ |Real.sin x| + |Real.sin y| := by
  rw [Real.sin_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y, abs_nonneg (Real.sin x),
    abs_nonneg (Real.sin y), abs_nonneg (Real.cos x), abs_nonneg (Real.cos y)]

/-- Energy of a truss quantum of mass m and wavevector k on a truss with orthogonal directions ι,
    spacing a. -/
noncomputable def trussEnergy {ι : Type*} [Fintype ι] (a m : ℝ) (k : ι → ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + ∑ i, (2 / a * Real.sin (k i * a / 2)) ^ 2)

/-- Triangle inequality for root-sum-squares. -/
theorem root_sum_triangle {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    Real.sqrt (∑ i, (f i + g i) ^ 2) ≤ Real.sqrt (∑ i, f i ^ 2) + Real.sqrt (∑ i, g i ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℝ ι) (WithLp.toLp 2 g)
  simpa [EuclideanSpace.norm_eq, sq_abs] using h

/-- One rule for everything means no radiation: a particle with total wavevector p + k never has
    more energy than the same particle with p plus a massless quantum with k. -/
theorem no_radiation {ι : Type*} [Fintype ι] (a m : ℝ) (p k : ι → ℝ) :
    trussEnergy a m (fun i => p i + k i) ≤ trussEnergy a m p + trussEnergy a 0 k := by
  set P := fun i => 2 / a * Real.sin (p i * a / 2) with hP
  set Q := fun i => 2 / a * Real.sin (k i * a / 2) with hQ
  have h1 : ∑ i, (2 / a * Real.sin ((p i + k i) * a / 2)) ^ 2 ≤ ∑ i, (|P i| + |Q i|) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have e : (p i + k i) * a / 2 = p i * a / 2 + k i * a / 2 := by ring
    rw [e, hP, hQ, abs_mul, abs_mul, abs_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sin_add_le' _ _) (abs_nonneg _)
  have h2 := root_sum_triangle (fun i => |P i|) (fun i => |Q i|)
  simp only [sq_abs] at h2
  have hA := Real.sqrt_nonneg (∑ i, P i ^ 2)
  have hB := Real.sqrt_nonneg (∑ i, Q i ^ 2)
  have sA := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (P i))
  have hAB : ∑ i, (|P i| + |Q i|) ^ 2
      ≤ (Real.sqrt (∑ i, P i ^ 2) + Real.sqrt (∑ i, Q i ^ 2)) ^ 2 := by
    have h0 : 0 ≤ ∑ i, (|P i| + |Q i|) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  have hR := Real.sqrt_nonneg (m ^ 2 + ∑ i, P i ^ 2)
  have sR := Real.sq_sqrt (show 0 ≤ m ^ 2 + ∑ i, P i ^ 2 by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (P i); positivity)
  have hAR : Real.sqrt (∑ i, P i ^ 2) ≤ Real.sqrt (m ^ 2 + ∑ i, P i ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg m])
  have e0 : trussEnergy a 0 k = Real.sqrt (∑ i, Q i ^ 2) := by simp [trussEnergy, hQ]
  rw [e0]
  change Real.sqrt _ ≤ Real.sqrt (m ^ 2 + ∑ i, P i ^ 2) + _
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hAR hB]

/-- Along one direction the shortfall is strict: splitting always costs energy. -/
theorem no_radiation_strict (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ π) :
    Real.sin (x + y) < Real.sin x + Real.sin y := by
  have sx := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy := Real.sin_pos_of_pos_of_lt_pi hy (by linarith)
  have cx : Real.cos x < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hx
    rwa [Real.cos_zero] at this
  have cy : Real.cos y < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hy
    rwa [Real.cos_zero] at this
  rw [Real.sin_add]; nlinarith

end OneRule

section MatterRule

/-- Massless Wilson matter of §19 along one strut direction, x = ka, against the wave rule. -/
theorem wilson_versus_truss (r x : ℝ) :
    Real.sin x ^ 2 + (r * (1 - Real.cos x)) ^ 2 - (2 * Real.sin (x / 2)) ^ 2
      = (r ^ 2 - 1) * (1 - Real.cos x) ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have h' := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith
  have h3 : (2 * Real.sin (x / 2)) ^ 2 = 2 * (1 - Real.cos x) := by rw [h2]; ring
  rw [h3]; linear_combination h1

/-- Matter and waves follow one rule along a strut iff the Wilson coefficient has r² = 1. -/
theorem wilson_matches_iff (r : ℝ) :
    (∀ x, Real.sin x ^ 2 + (r * (1 - Real.cos x)) ^ 2 = (2 * Real.sin (x / 2)) ^ 2) ↔
      r ^ 2 = 1 := by
  constructor
  · intro h
    have := wilson_versus_truss r π
    rw [h π, Real.cos_pi] at this
    linarith
  · intro h x
    have := wilson_versus_truss r x
    rw [h] at this; linarith

/-- With r = 1 on a cubic truss, a wave running along two directions at once (x = k₁a, y = k₂a)
    still travels slower than the matter: the squared energies differ by 2(1 − cos x)(1 − cos y). -/
theorem wilson_mismatch (x y : ℝ) :
    Real.sin x ^ 2 + Real.sin y ^ 2 + ((1 - Real.cos x) + (1 - Real.cos y)) ^ 2
      - ((2 * Real.sin (x / 2)) ^ 2 + (2 * Real.sin (y / 2)) ^ 2)
      = 2 * (1 - Real.cos x) * (1 - Real.cos y) := by
  have hx := wilson_versus_truss 1 x
  have hy := wilson_versus_truss 1 y
  linear_combination hx + hy

/-- Dirac matter built on half-steps squares exactly to the wave rule, in all three directions. -/
theorem half_step_dirac (E a k₁ k₂ k₃ : ℝ) :
    let q : ℝ → ℂ := fun k => ((2 / a * Real.sin (k * a / 2) : ℝ) : ℂ)
    ((E : ℂ) • g0 - q k₁ • g1 - q k₂ • g2 - q k₃ • g3) *
        ((E : ℂ) • g0 - q k₁ • g1 - q k₂ • g2 - q k₃ • g3) =
      ((E ^ 2 - trussEnergy a 0 ![k₁, k₂, k₃] ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  intro q
  rw [dirac_square_4d]
  congr 1
  unfold trussEnergy
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  simp only [q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

end MatterRule

section StoppingLengths

/-- Energy lost to gravitational waves, summed over the share z carried off: the factor 1/168. -/
theorem gravity_share : ∫ z in (0 : ℝ)..1, z ^ 5 * (1 - z) ^ 2 = 1 / 168 := by
  have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun z : ℝ => z ^ 6 / 6 - 2 * (z ^ 7 / 7) + z ^ 8 / 8) (z ^ 5 * (1 - z) ^ 2) z := by
    intro z _
    refine ((((hasDerivAt_pow 6 z).div_const 6).sub
      (((hasDerivAt_pow 7 z).div_const 7).const_mul 2)).add
      ((hasDerivAt_pow 8 z).div_const 8)).congr_deriv ?_
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun z : ℝ => z ^ 5 * (1 - z) ^ 2).intervalIntegrable _ _)]
  norm_num

/-- 10²⁰ eV (16.02 J) in Planck units, for struts of length ℓ_p. -/
theorem cosmic_energy (x : ℝ) (hx : 0 < x) (h : x ^ 2 = (16.02 / (SI.ħ * SI.c)) ^ 2 * lp2 SI) :
    8.18e-9 < x ∧ x < 8.2e-9 := by
  have h1 : (8.18e-9 : ℝ) ^ 2 < x ^ 2 := by rw [h]; unfold lp2; norm_num [SI]
  have h2 : x ^ 2 < (8.2e-9 : ℝ) ^ 2 := by rw [h]; unfold lp2; norm_num [SI]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hx.le h1, lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2⟩

theorem planck_length_bounds : 1.61e-35 < lp SI ∧ lp SI < 1.62e-35 := by
  unfold lp
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; unfold lp2; norm_num [SI]
  · rw [Real.sqrt_lt' (by norm_num)]; unfold lp2; norm_num [SI]

/-- Gravity alone would let such a particle cross over 10²⁶ m, some ten billion light-years. -/
theorem gravity_stopping (x : ℝ) (hx : 0 < x)
    (h : x ^ 2 = (16.02 / (SI.ħ * SI.c)) ^ 2 * lp2 SI) : 1e26 < 24192 * lp SI / x ^ 7 := by
  have hb := (cosmic_energy x hx h).2
  have h7 : x ^ 7 < (8.2e-9) ^ 7 := pow_lt_pow_left₀ hb hx.le (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  have := planck_length_bounds.1
  norm_num at h7 this ⊢; linarith

/-- Light would stop a charged particle in under two micrometres (1/α < 138). -/
theorem light_stopping (x : ℝ) (hx : 0 < x)
    (h : x ^ 2 = (16.02 / (SI.ħ * SI.c)) ^ 2 * lp2 SI) :
    240 * 138 * lp SI / x ^ 3 < 2e-6 := by
  have hb := (cosmic_energy x hx h).1
  have h3 : (8.18e-9) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hb (by norm_num) (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  have := planck_length_bounds.2
  norm_num at h3 this ⊢; linarith

end StoppingLengths

/-- Three quanta sharing a wavevector equally hold more energy than one quantum carrying it all, by
    4 sin³(x/3) in units of 2/a, x = ka/2. -/
theorem bundle_excess (x : ℝ) : 3 * Real.sin (x / 3) - Real.sin x = 4 * Real.sin (x / 3) ^ 3 := by
  have h := Real.sin_three_mul (x / 3)
  rw [show 3 * (x / 3) = x by ring] at h
  rw [h]; ring

/-- At 10²⁰ eV that excess, a fraction (8/9)(ka)²/24 of the energy, could create a mass
    M² = 2E·ΔE above (200 GeV)², in joules. -/
theorem bundle_mass :
    (200 * 1.602176634e-10) ^ 2 <
      2 * 16.02 ^ 2 * (8 / 9 * ((16.02 / (SI.ħ * SI.c)) ^ 2 * lp2 SI / 24)) := by
  unfold lp2; norm_num [SI]

end QTS

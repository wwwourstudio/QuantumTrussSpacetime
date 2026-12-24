/-
  QTS · NegativeEnergy
  The Casimir effect summed exactly on a truss, and the limits on negative energy.
  Sections §57 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.StrutResponse

open Real Filter Topology

namespace QTS

/-! ## §57 Negative energy

**The Casimir effect on a truss.** A row of N links between fixed ends vibrates at
ω_j = 2√s·sin(πj/2N), j = 1, …, N − 1, and each mode holds ½ħω even in its ground state. On a truss
that sum is finite and can be done exactly (`zero_point_sum`):

  E(N) = ½ħ√s·(cot(π/4N) − 1).

Take away the part proportional to length and the constant cost of the two ends, and what is left
is negative for every N (`casimir_negative`). For long rows it tends to −πħc/(24ℓ), ℓ the length:
the standard one-dimensional Casimir energy, with no infinity ever subtracted (`casimir_limit`).
The result is known; the lattice route is standard too.

**Where else it appears, and its limits.** Quantum superpositions can have negative energy density
(`negative_expectation`), gravity's binding energy is negative (§45) but cannot outweigh the mass
outside a horizon (`total_energy_positive`), and a positive–negative mass pair would run away
(`runaway_pair`). Quantum inequalities keep negative energy small and brief
(`negative_energy_budget`); a one-metre wormhole would want over 10⁴⁴ J of it
(`metre_wormhole`). -/

section TrussCasimir

/-- Standing wave: u(n) = sin(nθ) obeys the truss equation of motion with ω² = 4s·sin²(θ/2). -/
theorem standing_wave (s θ n : ℝ) :
    s * (Real.sin ((n + 1) * θ) - 2 * Real.sin (n * θ) + Real.sin ((n - 1) * θ))
      = -(4 * s * Real.sin (θ / 2) ^ 2) * Real.sin (n * θ) := by
  have h1 : (n + 1) * θ = n * θ + θ := by ring
  have h2 : (n - 1) * θ = n * θ - θ := by ring
  have h3 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have h := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  rw [h1, h2, Real.sin_add, Real.sin_sub, h3]; ring

/-- With θ = πj/N the wave vanishes at both ends, n = 0 and n = N. -/
theorem standing_wave_ends (N j : ℕ) (hN : N ≠ 0) :
    Real.sin ((0 : ℝ) * (π * j / N)) = 0 ∧ Real.sin ((N : ℝ) * (π * j / N)) = 0 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  refine ⟨by simp, ?_⟩
  rw [show (N : ℝ) * (π * j / N) = j * π by field_simp]
  exact Real.sin_nat_mul_pi j

/-- Telescoping sum of sines: 2 sin h · Σ_{j<m} sin(2h(j+1)) = cos h − cos((2m+1)h). -/
theorem sine_sum (h : ℝ) (m : ℕ) :
    2 * Real.sin h * ∑ j ∈ Finset.range m, Real.sin (2 * h * (j + 1))
      = Real.cos h - Real.cos ((2 * m + 1) * h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e1 : (2 * (m : ℝ) + 1) * h = 2 * h * (m + 1) - h := by ring
    have e2 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * h = 2 * h * (m + 1) + h := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring

/-- Zero-point energy ½ħΣω_j of a row of N links with fixed ends. -/
noncomputable def zeroPoint (ħ s : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N - 1), ħ * (2 * Real.sqrt s * Real.sin (π * (j + 1) / (2 * N))) / 2

/-- The sum, exactly: E(N) = ½ħ√s(cot(π/4N) − 1). -/
theorem zero_point_sum (ħ s : ℝ) (N : ℕ) (hN : 0 < N) :
    zeroPoint ħ s N = ħ * Real.sqrt s / 2 *
      (Real.cos (π / (4 * N)) / Real.sin (π / (4 * N)) - 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  set h := π / (4 * N) with hh
  have hsin : 0 < Real.sin h := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [hh, div_lt_iff₀ (by positivity)]; nlinarith
  have hs := sine_sum h (N - 1)
  have ec : (2 * ((N - 1 : ℕ) : ℝ) + 1) * h = π / 2 - h := by
    rw [Nat.cast_sub hN, Nat.cast_one, hh]; field_simp; ring
  rw [ec, Real.cos_pi_div_two_sub] at hs
  have e : zeroPoint ħ s N =
      ħ * Real.sqrt s * ∑ j ∈ Finset.range (N - 1), Real.sin (2 * h * (j + 1)) := by
    unfold zeroPoint; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : 2 * h * ((j : ℝ) + 1) = π * (j + 1) / (2 * N) := by rw [hh]; field_simp; ring
    rw [this]; ring
  have hS : ∑ j ∈ Finset.range (N - 1), Real.sin (2 * h * (j + 1))
      = (Real.cos h - Real.sin h) / (2 * Real.sin h) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [e, hS]; field_simp

/-- Casimir energy: the zero-point energy less its bulk part (2ħ√s/π per link) and the cost of the
    two ends (−½ħ√s). -/
noncomputable def casimirEnergy (ħ s : ℝ) (N : ℕ) : ℝ :=
  zeroPoint ħ s N - 2 * ħ * Real.sqrt s / π * N + ħ * Real.sqrt s / 2

theorem casimir_eq (ħ s : ℝ) (N : ℕ) (hN : 0 < N) :
    casimirEnergy ħ s N = ħ * Real.sqrt s / 2 *
      (Real.cos (π / (4 * N)) / Real.sin (π / (4 * N)) - 1 / (π / (4 * N))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have := Real.pi_pos
  unfold casimirEnergy; rw [zero_point_sum ħ s N hN, one_div_div]; ring

/-- Empty space between two walls of a truss has negative energy, whatever their distance. -/
theorem casimir_negative (ħ s : ℝ) (hħ : 0 < ħ) (hs : 0 < s) (N : ℕ) (hN : 0 < N) :
    casimirEnergy ħ s N < 0 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  rw [casimir_eq ħ s N hN]
  set h := π / (4 * N) with hh
  have h0 : 0 < h := by positivity
  have h1 : h < π / 2 := by rw [hh]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have hc : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsin : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ht := Real.lt_tan h0 h1
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  refine mul_neg_of_pos_of_neg (by have := Real.sqrt_pos.mpr hs; positivity) ?_
  rw [sub_neg, div_lt_div_iff₀ hsin h0]; linarith

/-- (x cos x − sin x)/x³ is within x of −1/3 for 0 < x ≤ 1. -/
theorem cot_remainder (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) :
    |(x * Real.cos x - Real.sin x) / x ^ 3 + 1 / 3| ≤ x := by
  have hx : |x| ≤ 1 := by rw [abs_of_pos h0]; exact h1
  have hs := abs_le.mp (Real.sin_bound hx)
  have hc := abs_le.mp (Real.cos_bound hx)
  rw [abs_of_pos h0] at hs hc
  have e : (x * Real.cos x - Real.sin x) / x ^ 3 + 1 / 3
      = (x * (Real.cos x - (1 - x ^ 2 / 2)) - (Real.sin x - (x - x ^ 3 / 6))) / x ^ 3 := by
    field_simp; ring
  have h4 : 0 < x ^ 4 := by positivity
  have p1 := mul_le_mul_of_nonneg_left hc.1 h0.le
  have p2 := mul_le_mul_of_nonneg_left hc.2 h0.le
  have p3 : x * x ^ 4 ≤ x ^ 4 := by nlinarith
  rw [e, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- For long rows N·E tends to −πħ√s/24. With link length a, c = a√s and ℓ = Na this says
    E ≈ −πħc/(24ℓ), the continuum Casimir energy. -/
theorem casimir_limit (ħ s : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * casimirEnergy ħ s N) atTop
      (𝓝 (-(π * (ħ * Real.sqrt s) / 24))) := by
  have hπ := Real.pi_pos
  have hh : Tendsto (fun N : ℕ => π / (4 * (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hA : Tendsto (fun N : ℕ => (π / (4 * (N : ℝ)) * Real.cos (π / (4 * N)) -
      Real.sin (π / (4 * N))) / (π / (4 * N)) ^ 3) atTop (𝓝 (-(1 / 3))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have := cot_remainder (π / (4 * N)) (by positivity) (by
      rw [div_le_one₀ (by positivity)]; linarith [Real.pi_lt_four])
    rwa [Real.norm_eq_abs, sub_neg_eq_add]
  have hB : Tendsto (fun N : ℕ => (Real.sinc (π / (4 * (N : ℝ))))⁻¹) atTop (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto 0).comp hh
    rw [Real.sinc_zero] at this
    simpa using this.inv₀ one_ne_zero
  have h := ((hA.mul hB).const_mul (ħ * Real.sqrt s * π / 8))
  have e : ħ * Real.sqrt s * π / 8 * (-(1 / 3) * 1) = -(π * (ħ * Real.sqrt s) / 24) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 < π / (4 * (N : ℝ)) := by positivity
  have hsin : 0 < Real.sin (π / (4 * (N : ℝ))) := by
    refine Real.sin_pos_of_pos_of_lt_pi hx ?_
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  rw [casimir_eq ħ s N hN, Real.sinc_of_ne_zero hx.ne']
  have hNx : (N : ℝ) = π / (4 * (π / (4 * (N : ℝ)))) := by field_simp
  generalize π / (4 * (N : ℝ)) = x at *
  rw [hNx]; field_simp; ring

end TrussCasimir

/-- Negative energy from superposition: if an energy density has zero average in the vacuum but
    mixes it with another state (b ≠ 0), some superposition has negative average. -/
theorem negative_expectation (b d : ℝ) (hb : b ≠ 0) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ 2 * b * x * y + d * y ^ 2 < 0 := by
  have hb2 : 0 < b ^ 2 := by positivity
  obtain ⟨u, v, huv⟩ : ∃ u v : ℝ, 2 * b * u * v + d * v ^ 2 < 0 := by
    refine ⟨|d| + 1, -b, ?_⟩
    have h := le_abs_self d
    nlinarith [abs_nonneg d]
  have hpos : 0 < u ^ 2 + v ^ 2 := by
    by_contra hn
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    rw [hu, hv] at huv; norm_num at huv
  have hs := Real.sqrt_pos.mpr hpos
  have hsq := Real.sq_sqrt hpos.le
  refine ⟨u / Real.sqrt (u ^ 2 + v ^ 2), v / Real.sqrt (u ^ 2 + v ^ 2), ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, hsq, div_self hpos.ne']
  · have e : 2 * b * (u / Real.sqrt (u ^ 2 + v ^ 2)) * (v / Real.sqrt (u ^ 2 + v ^ 2))
        + d * (v / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2
        = (2 * b * u * v + d * v ^ 2) / Real.sqrt (u ^ 2 + v ^ 2) ^ 2 := by
      field_simp
    rw [e]; exact div_neg_of_neg_of_pos huv (by positivity)

/-- Newtonian estimate: a shell of mass M outside its horizon keeps at least ¾ of Mc² after its
    binding energy GM²/(2R) is paid, so its total energy is positive. -/
theorem total_energy_positive (G M c R : ℝ) (hG : 0 < G) (hM : 0 < M) (hc : 0 < c)
    (hR : 2 * G * M / c ^ 2 ≤ R) : 3 / 4 * (M * c ^ 2) ≤ M * c ^ 2 - G * M ^ 2 / (2 * R) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [div_le_iff₀ (by positivity)] at hR
  have : G * M ^ 2 / (2 * R) ≤ M * c ^ 2 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-- Runaway pair (Bondi 1957): masses m₁ and m₂ a distance d apart accelerate together, by the same
    amount in the same direction, iff m₂ = −m₁. -/
theorem runaway_pair (G m₁ m₂ d : ℝ) (hG : 0 < G) (hd : 0 < d) :
    G * m₂ / d ^ 2 = -(G * m₁ / d ^ 2) ↔ m₂ = -m₁ := by
  rw [← neg_div, div_left_inj₀ (by positivity), ← mul_neg, mul_right_inj' hG.ne']

/-- Budget: the Ford–Roman inequality ρ ≥ −3ħ/(32π²c³τ⁴) lets a region of size cτ hold negative
    energy E for a time τ only with E·τ ≥ −(3/32π²)ħ, less than 1% of ħ. This sharpens the scaling
    used in §6 by a factor of about 100. -/
theorem negative_energy_budget (K : Consts) (u τ : ℝ) (hτ : 0 < τ)
    (ford_roman : -(3 * K.ħ / (32 * π ^ 2 * K.c ^ 3 * τ ^ 4)) ≤ u) :
    -(K.ħ / 100) ≤ u * (K.c * τ) ^ 3 * τ := by
  have hc := K.c_pos; have hħ := K.ħ_pos; have hπ := Real.pi_gt_d2
  have h := mul_le_mul_of_nonneg_right ford_roman (show 0 ≤ (K.c * τ) ^ 3 * τ by positivity)
  have e : -(3 * K.ħ / (32 * π ^ 2 * K.c ^ 3 * τ ^ 4)) * ((K.c * τ) ^ 3 * τ)
      = -(3 * K.ħ / (32 * π ^ 2)) := by field_simp
  rw [e] at h
  have h2 : 3 * K.ħ / (32 * π ^ 2) ≤ K.ħ / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hħ (show 0 < π - 3.14 by linarith)]
  calc -(K.ħ / 100) ≤ -(3 * K.ħ / (32 * π ^ 2)) := by linarith
    _ ≤ u * ((K.c * τ) ^ 3 * τ) := h
    _ = u * (K.c * τ) ^ 3 * τ := by ring

/-- Between real plates one micrometre apart the energy density is −π²ħc/(720a⁴): less than half a
    thousandth of a joule per cubic metre. -/
theorem casimir_plates : 4.3e-4 < π ^ 2 * SI.ħ * SI.c / (720 * 1e-6 ^ 4) ∧
    π ^ 2 * SI.ħ * SI.c / (720 * 1e-6 ^ 4) < 4.4e-4 := by
  have a := Real.pi_gt_d4; have b := Real.pi_lt_d4
  have h1 : 9.869 < π ^ 2 := by nlinarith
  have h2 : π ^ 2 < 9.87 := by nlinarith
  have e : π ^ 2 * SI.ħ * SI.c / (720 * 1e-6 ^ 4) = π ^ 2 * (SI.ħ * SI.c / (720 * 1e-6 ^ 4)) := by
    ring
  have c1 : 4.39e-5 < SI.ħ * SI.c / (720 * 1e-6 ^ 4) := by norm_num [SI]
  have c2 : SI.ħ * SI.c / (720 * 1e-6 ^ 4) < 4.4e-5 := by norm_num [SI]
  rw [e]; constructor <;> nlinarith

/-- A one-metre wormhole throat needs exotic energy c⁴r/G (§6) of over 1.2 × 10⁴⁴ J. -/
theorem metre_wormhole : 1.2e44 < SI.c ^ 4 * 1 / SI.G := by norm_num [SI]

end QTS

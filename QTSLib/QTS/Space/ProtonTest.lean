/-
  QTS · ProtonTest
  Protons on Planck-length struts: survival, remodelling energy, and the GZK effect.
  Sections §60 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.CosmicRayTest

open Real Filter Topology

namespace QTS

/-! ## §60 The proton test

§59 left open whether protons survive on Planck-length struts. Take motion along one strut
direction, every constituent obeying the wave rule, and x = ka/2.

**A proton cannot be stopped this way.** No break-up rate is needed. Its three quarks start with at
most 3 sin(X/3) of energy, and energy and momentum are conserved. So however it breaks up, into
however many pieces, one quantum always keeps at least a third of the total momentum
(`leading_fragment`). Interaction and mass energies are neglected: at 10²⁰ eV they are about
10⁻⁵ of the terms kept.

**It is remodelled.** Model a body as N equal parts of mass M/N sharing momentum equally. The equal
split resists every transfer of momentum between two parts iff 3h⁴Λ² ≤ m² (`equal_split_stable`),
that is, up to the energy E = √(2·N·M·E_P) (`remodelling_energy`). Above it one part takes over the
momentum. For a proton that is 8.3 × 10¹⁸ eV (`proton_remodelling`). Longer struts lower it as 1/√a.

**Protons would ignore the cosmic microwave background.** Normally protons above about 5 × 10¹⁹ eV
lose energy by making pions on that light (the GZK effect). On the truss the split into proton and
pion costs energy, exactly as in `splitting_cost`, and at that energy no share of momentum makes it
affordable (`pion_production_shut`; the remodelled proton is treated as a single quantum).

**Status.** These are predictions of the model, not observations. That Lorentz violation can switch
off GZK losses is known (Coleman and Glashow 1999). Maccione and others (2009, arXiv:0902.1756)
bound such terms for protons at 10⁻⁶ in Planck units, or 10⁻³ if pion and proton terms are negative
and nearly equal; the truss has 1/12 for a single quantum. If the observed fall in cosmic rays near
5 × 10¹⁹ eV is the GZK effect on protons, Planck-length struts are ruled out. If it is due to
heavier nuclei or to the sources running out, they are not. -/

section Survival

/-- sin y / y decreases on (0, π]: for 0 < y < m ≤ π, y·sin m < m·sin y. -/
theorem sine_ratio (y m : ℝ) (hy : 0 < y) (hym : y < m) (hm : m ≤ π) :
    y * Real.sin m < m * Real.sin y := by
  have hm0 : 0 < m := hy.trans hym
  have h := strictConcaveOn_sin_Icc.2 (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, Real.pi_pos.le⟩)
    (show m ∈ Set.Icc 0 π from ⟨hm0.le, hm⟩) hm0.ne
    (show 0 < 1 - y / m by rw [sub_pos, div_lt_one₀ hm0]; exact hym)
    (show 0 < y / m by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, Real.sin_zero, zero_add] at h
  rw [div_mul_cancel₀ _ hm0.ne'] at h
  have h2 := mul_lt_mul_of_pos_left h hm0
  have e : m * (y / m * Real.sin m) = y * Real.sin m := by field_simp
  rwa [e] at h2

/-- The leading fragment. A body starts with N equal shares of the wavevector X, hence energy
    N sin(X/N) in units of 2/a. If its pieces y_i carry the same X with no more energy, some piece
    carries at least X/N. -/
theorem leading_fragment {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N) (X : ℝ) (hX : 0 < X)
    (hz : X / N ≤ π) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (momentum : ∑ i, y i = X)
    (energy : ∑ i, Real.sin (y i) ≤ N * Real.sin (X / N)) : ∃ i, X / N ≤ y i := by
  by_contra hn
  push Not at hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : 0 < X / N := by positivity
  have hle : ∀ i, y i * Real.sin (X / N) ≤ X / N * Real.sin (y i) := fun i => by
    rcases (hy i).eq_or_lt with h | h
    · rw [← h]; simp
    · exact (sine_ratio _ _ h (hn i) hz).le
  obtain ⟨j, hj⟩ : ∃ j, 0 < y j := by
    by_contra h; push Not at h
    have : ∑ i, y i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  have hlt : ∑ i, y i * Real.sin (X / N) < ∑ i, X / N * Real.sin (y i) :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ _, sine_ratio _ _ hj (hn j) hz⟩
  rw [← Finset.sum_mul, ← Finset.mul_sum, momentum] at hlt
  have h2 := mul_le_mul_of_nonneg_left energy hm.le
  have e : X / N * (N * Real.sin (X / N)) = X * Real.sin (X / N) := by field_simp
  rw [e] at h2; linarith

/-- For a proton: three quarks, so a third of the momentum always stays together. -/
theorem proton_survives {ι : Type*} [Fintype ι] (X : ℝ) (hX : 0 < X) (hz : X / 3 ≤ π)
    (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (momentum : ∑ i, y i = X)
    (energy : ∑ i, Real.sin (y i) ≤ 3 * Real.sin (X / 3)) : ∃ i, X / 3 ≤ y i := by
  have := leading_fragment 3 (by norm_num) X hX (by exact_mod_cast hz) y hy momentum
    (by exact_mod_cast energy)
  exact_mod_cast this

end Survival

section Remodelling

/-- In leading order a part with momentum share z costs m²/z − Λ²z³ (times 1/2E), where
    Λ² = E⁴/(12E_P²). Moving t from one of two equal shares h to the other changes the cost by
    exactly this much. -/
theorem transfer_cost (m Λ h t : ℝ) (hh : 0 < h) (ht : 0 < t) (hth : t < h) :
    (m ^ 2 / (h + t) - Λ ^ 2 * (h + t) ^ 3) + (m ^ 2 / (h - t) - Λ ^ 2 * (h - t) ^ 3)
      - 2 * (m ^ 2 / h - Λ ^ 2 * h ^ 3)
      = t ^ 2 * (2 * m ^ 2 / (h * (h ^ 2 - t ^ 2)) - 6 * h * Λ ^ 2) := by
  have h1 : h + t ≠ 0 := by positivity
  have h2 : h - t ≠ 0 := by linarith
  have h3 : h ^ 2 - t ^ 2 ≠ 0 := by
    rw [sq_sub_sq]; exact mul_ne_zero h1 h2
  field_simp
  ring

/-- Equal shares resist every such transfer iff 3h⁴Λ² ≤ m². -/
theorem equal_split_stable (m Λ h : ℝ) (hh : 0 < h) :
    (∀ t, 0 < t → t < h → 0 ≤ t ^ 2 * (2 * m ^ 2 / (h * (h ^ 2 - t ^ 2)) - 6 * h * Λ ^ 2)) ↔
      3 * h ^ 4 * Λ ^ 2 ≤ m ^ 2 := by
  constructor
  · intro H
    by_contra hn
    push Not at hn
    have hL : 0 < Λ ^ 2 := by
      by_contra h0
      have : Λ ^ 2 = 0 := le_antisymm (not_lt.mp h0) (sq_nonneg _)
      rw [this] at hn; nlinarith [sq_nonneg m]
    set d := 3 * h ^ 4 * Λ ^ 2 - m ^ 2 with hd
    have hd0 : 0 < d := by linarith
    have hs : 0 < d / (6 * h ^ 2 * Λ ^ 2) := by positivity
    have hsh : d / (6 * h ^ 2 * Λ ^ 2) < h ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 0 < h ^ 4 * Λ ^ 2 := by positivity
      nlinarith [sq_nonneg m]
    set t := Real.sqrt (d / (6 * h ^ 2 * Λ ^ 2)) with ht
    have t0 : 0 < t := Real.sqrt_pos.mpr hs
    have tsq : t ^ 2 = d / (6 * h ^ 2 * Λ ^ 2) := Real.sq_sqrt hs.le
    have tlt : t < h := by rw [ht, Real.sqrt_lt' hh]; exact hsh
    have k := H t t0 tlt
    have k2 := nonneg_of_mul_nonneg_right k (by positivity)
    have hpos : 0 < h * (h ^ 2 - t ^ 2) := mul_pos hh (by rw [tsq]; linarith)
    rw [sub_nonneg, le_div_iff₀ hpos] at k2
    have e : 6 * h ^ 2 * Λ ^ 2 * t ^ 2 = d := by
      rw [tsq, ← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt (by positivity))]
    nlinarith
  · intro H t t0 tlt
    have hpos : 0 < h ^ 2 - t ^ 2 := by nlinarith
    refine mul_nonneg (sq_nonneg _) ?_
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    have : 0 ≤ h ^ 2 * Λ ^ 2 * t ^ 2 := by positivity
    nlinarith

/-- For N equal parts of a body of mass M (m = M/N, h = 1/N, energies in units with c = 1), the
    equal split holds iff E² ≤ 2·N·M·E_P. -/
theorem remodelling_energy (N M E EP : ℝ) (hN : 0 < N) (hM : 0 < M) (hP : 0 < EP) :
    3 * (1 / N) ^ 4 * (E ^ 4 / (12 * EP ^ 2)) ≤ (M / N) ^ 2 ↔ E ^ 2 ≤ 2 * N * M * EP := by
  have e1 : 3 * (1 / N) ^ 4 * (E ^ 4 / (12 * EP ^ 2)) = (E ^ 2) ^ 2 / (4 * N ^ 4 * EP ^ 2) := by
    field_simp; ring
  have e2 : (M / N) ^ 2 = (2 * N * M * EP) ^ 2 / (4 * N ^ 4 * EP ^ 2) := by field_simp; ring
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity),
    pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) two_ne_zero]

/-- For a proton (N = 3, Mc² = 1.50328 × 10⁻¹⁰ J) on Planck-length struts the energy is between
    8.2 and 8.4 × 10¹⁸ eV. -/
theorem proton_remodelling (E EP : ℝ) (hE : 0 < E) (hP : 0 < EP)
    (planck : EP ^ 2 = SI.ħ * SI.c ^ 5 / SI.G)
    (h : E ^ 2 = 2 * 3 * 1.50328e-10 * EP) :
    8.2e18 * 1.602176634e-19 < E ∧ E < 8.4e18 * 1.602176634e-19 := by
  have p1 : (1.95e9 : ℝ) < EP := by
    refine lt_of_pow_lt_pow_left₀ 2 hP.le ?_
    rw [planck]; norm_num [SI]
  have p2 : EP < 1.96e9 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [planck]; norm_num [SI]
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 hE.le ?_
    rw [h]; norm_num at p1 ⊢; linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [h]; norm_num at p2 ⊢; linarith

end Remodelling

section PionProduction

/-- Exact cost, in units of 2/a, of splitting one quantum into two. -/
theorem splitting_cost (x y : ℝ) :
    Real.sin x + Real.sin y - Real.sin (x + y)
      = 4 * Real.sin (x / 2) * Real.sin (y / 2) * Real.sin ((x + y) / 2) := by
  have hx : x = 2 * (x / 2) := by ring
  have hy : y = 2 * (y / 2) := by ring
  have hs : (x + y) / 2 = x / 2 + y / 2 := by ring
  rw [hs]
  conv_lhs => rw [hx, hy]
  generalize x / 2 = u
  generalize y / 2 = v
  rw [show 2 * u + 2 * v = 2 * (u + v) by ring, Real.sin_two_mul, Real.sin_two_mul,
    Real.sin_two_mul, Real.sin_add, Real.cos_add]
  have hu := Real.sin_sq_add_cos_sq u
  have hv := Real.sin_sq_add_cos_sq v
  linear_combination (-2 * Real.sin v * Real.cos v) * hu + (-2 * Real.sin u * Real.cos u) * hv

/-- Giving a pion of mass m the share z of energy E costs m²/(2zE) for its mass and, from
    `splitting_cost` in leading order, Eξ²z(1 − z)/8 for the split (ξ = Ea/ħc). For z ≤ ½ the total
    is at least mξ/√8. -/
theorem pion_cost (m E ξ z : ℝ) (hm : 0 < m) (hE : 0 < E) (hξ : 0 < ξ) (hz : 0 < z)
    (hz2 : z ≤ 1 / 2) :
    (m * ξ) ^ 2 / 8 ≤ (m ^ 2 / (2 * z * E) + E * ξ ^ 2 * z * (1 - z) / 8) ^ 2 := by
  have h := four_mul_le_sq_add (m ^ 2 / (2 * z * E)) (E * ξ ^ 2 * z * (1 - z) / 8)
  have e : 4 * (m ^ 2 / (2 * z * E)) * (E * ξ ^ 2 * z * (1 - z) / 8)
      = (m * ξ) ^ 2 * (1 - z) / 4 := by field_simp; ring
  rw [e] at h
  have : 0 < (m * ξ) ^ 2 := by positivity
  nlinarith

/-- At 5 × 10¹⁹ eV a microwave photon of 3 × 10⁻³ eV (several times the average) brings at most
    6 × 10⁻³ eV to the balance. Whichever of pion (m = 1.349 × 10⁸) and proton (heavier) takes the
    smaller share z ≤ ½, the split is not affordable. Energies in eV. -/
theorem pion_production_shut (m ξ z : ℝ) (hm : 1.349e8 ≤ m) (hξ : 0 < ξ)
    (hx : ξ ^ 2 = (5e19 * 1.602176634e-19 / (SI.ħ * SI.c)) ^ 2 * lp2 SI) (hz : 0 < z)
    (hz2 : z ≤ 1 / 2) :
    2 * 3e-3 < m ^ 2 / (2 * z * 5e19) + 5e19 * ξ ^ 2 * z * (1 - z) / 8 := by
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have h := pion_cost m 5e19 ξ z hm0 (by norm_num) hξ hz hz2
  have hb : (1.6e-17 : ℝ) < ξ ^ 2 := by rw [hx]; unfold lp2; norm_num [SI]
  have hm2 : (1.349e8 : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by norm_num) hm 2
  have h1 : (0.1 : ℝ) ^ 2 < (m * ξ) ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_right hm2 (sq_nonneg ξ)
    rw [mul_pow]; norm_num at hb this ⊢; linarith
  have hz3 : 0 ≤ 1 - z := by linarith
  have h2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (h1.trans_le h)
  norm_num at h2 ⊢; linarith

end PionProduction

end QTS

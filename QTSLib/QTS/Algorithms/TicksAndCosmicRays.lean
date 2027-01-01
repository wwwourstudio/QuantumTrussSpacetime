/-
  QTS · TicksAndCosmicRays
  The cosmic-ray tests for any tick length and any direction.
  Sections §66 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.WhyThree

open Real Filter Topology

namespace QTS

/-! ## §66 The cosmic-ray tests with ticks

§59 and §60 assumed smooth time and motion along a strut. Here both are dropped. Let time advance in
ticks h on a cubic truss with d directions, λ = (ch/a)², and let a particle of mass m have phase
Ω = Eh/ħ per tick, with sin²(Ω/2) = μ/2 + λ Σ sin²(θᵢ/2), μ = (mc²h/ħ)²/2 (`tickPhase_rule`).
Smooth time is the limit λ → 0.

**A single particle still cannot radiate**, at any energy, in any direction, for every tick at which
the truss is stable (`no_radiation_ticks`). The reason is geometric: cos Ω is the inner product of
two unit vectors, so energy is an angle, and angles obey the triangle inequality. Nor does light
ever outrun c (`light_at_most_c`).

**One number carries the ticks and the direction.** To leading order light moving along the unit
vector n lags by χ(ka)²/24, where χ = Σ nᵢ⁴ − λ (`lagFactor`). This expansion is standard Taylor
algebra and is used here, not proved. χ is never negative (`lagFactor_nonneg`). It is 1 in the old
calculation, 2/3 along a strut at the largest tick in three dimensions, and 0 along a body diagonal
there.

* A body of N equal parts still keeps 1/N of its momentum in one piece (`leading_fragment_ticks`).
* Its remodelling energy rises as χ^(−1/4) (`remodelling_ticks`); along a strut at the largest tick
  a proton's is 9.2 × 10¹⁸ eV (`proton_remodelling_ticks`).
* Pion production on the microwave background is shut wherever χ ≥ 1/1000 (`pion_shut_ticks`). Only
  directions within about 3° of a body diagonal can fail that (`near_diagonal`), well under one per
  cent of the sky.

So ticks move the numbers but leave the cosmic-ray test standing. They add a prediction: pion losses
could survive only for protons travelling near the eight body diagonals.

**What the sky shows.** The Pierre Auger Observatory finds that cosmic rays above 5 × 10¹⁹ eV are
mostly heavy nuclei (arXiv:2406.06315). A nucleus of A nucleons is remodelled only at A times the
proton's energy (`remodelling_nucleus`), so these nuclei behave normally and do not test the truss.
The test needs protons. A second one is open: above 2.6 × 10¹⁸ eV · χ^(−1/4) a neutral pion can no
longer split into two equal photons (`pion_no_equal_split`), which would change air showers. -/

section TickRadiation
variable {ι : Type*} [Fintype ι]

/-- Phase per tick of a quantum with phases θ per strut; lam = (ch/a)², mu = (mc²h/ħ)²/2. -/
noncomputable def tickPhase (lam mu : ℝ) (θ : ι → ℝ) : ℝ :=
  Real.arccos (1 - mu - lam * ∑ i, (1 - Real.cos (θ i)))

/-- The unit vector behind a wave. -/
noncomputable def waveVec (C s β : ℝ) (θ : ι → ℝ) : EuclideanSpace ℝ (Fin 2 ⊕ (ι ⊕ ι)) :=
  WithLp.toLp 2 (Sum.elim ![C * Real.cos β, C * Real.sin β]
    (Sum.elim (fun i => s * Real.cos (θ i)) fun i => s * Real.sin (θ i)))

theorem waveVec_inner (C s β γ : ℝ) (θ φ : ι → ℝ) :
    inner ℝ (waveVec C s β θ) (waveVec C s γ φ)
      = C ^ 2 * Real.cos (γ - β) + s ^ 2 * ∑ i, Real.cos (φ i - θ i) := by
  simp only [waveVec, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  simp only [Real.cos_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem waveVec_norm (C s β : ℝ) (θ : ι → ℝ) (h : C ^ 2 + s ^ 2 * Fintype.card ι = 1) :
    ‖waveVec C s β θ‖ = 1 := by
  have := waveVec_inner C s β β θ θ
  simp only [sub_self, Real.cos_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at this
  rw [h, real_inner_self_eq_norm_sq] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

theorem waveVec_angle (C s β γ : ℝ) (θ φ : ι → ℝ) (h : C ^ 2 + s ^ 2 * Fintype.card ι = 1) :
    InnerProductGeometry.angle (waveVec C s β θ) (waveVec C s γ φ)
      = Real.arccos (C ^ 2 * Real.cos (γ - β) + s ^ 2 * ∑ i, Real.cos (φ i - θ i)) := by
  rw [InnerProductGeometry.angle, waveVec_norm C s β θ h, waveVec_norm C s γ φ h, waveVec_inner]
  simp

/-- No radiation, with ticks. On a stable truss a particle of mass m and phases p + k never has more
    energy than the same particle with p plus a massless quantum with k. -/
theorem no_radiation_ticks (lam mu : ℝ) (hl : 0 ≤ lam) (hm : 0 ≤ mu)
    (stable : mu / 2 + lam * Fintype.card ι ≤ 1) (p k : ι → ℝ) :
    tickPhase lam mu (fun i => p i + k i) ≤ tickPhase lam mu p + tickPhase lam 0 k := by
  set D := 1 - lam * Fintype.card ι with hD
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨β, hβ⟩ : ∃ β, D * Real.cos β = D - mu := by
    rcases hD0.eq_or_lt with h | h
    · exact ⟨0, by rw [Real.cos_zero, ← h]; linarith⟩
    · refine ⟨Real.arccos (1 - mu / D), ?_⟩
      rw [Real.cos_arccos]
      · field_simp
      · have : mu / D ≤ 2 := by rw [div_le_iff₀ h]; linarith
        linarith
      · have : 0 ≤ mu / D := by positivity
        linarith
  have hC : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
  have hs : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hl
  have h1 : Real.sqrt D ^ 2 + Real.sqrt lam ^ 2 * Fintype.card ι = 1 := by rw [hC, hs, hD]; ring
  have tri := InnerProductGeometry.angle_le_angle_add_angle
    (waveVec (Real.sqrt D) (Real.sqrt lam) β fun _ : ι => 0)
    (waveVec (Real.sqrt D) (Real.sqrt lam) 0 p)
    (waveVec (Real.sqrt D) (Real.sqrt lam) 0 fun i => p i + k i)
  rw [waveVec_angle _ _ _ _ _ _ h1, waveVec_angle _ _ _ _ _ _ h1,
    waveVec_angle _ _ _ _ _ _ h1, hC, hs] at tri
  simp only [sub_zero, zero_sub, Real.cos_neg, hβ, Real.cos_zero, add_sub_cancel_left,
    sub_self, mul_one] at tri
  have e : ∀ (m : ℝ) (θ : ι → ℝ), 1 - m - lam * ∑ i, (1 - Real.cos (θ i))
      = D - m + lam * ∑ i, Real.cos (θ i) := fun m θ => by
    rw [Finset.sum_sub_distrib, hD]
    simp; ring
  unfold tickPhase
  rw [e, e, e, sub_zero]
  exact tri

/-- The phase obeys the wave rule with ticks. -/
theorem tickPhase_rule (lam mu : ℝ) (hl : 0 ≤ lam) (hm : 0 ≤ mu)
    (stable : mu / 2 + lam * Fintype.card ι ≤ 1) (θ : ι → ℝ) :
    Real.sin (tickPhase lam mu θ / 2) ^ 2 = mu / 2 + lam * ∑ i, Real.sin (θ i / 2) ^ 2 := by
  have half : ∀ x, 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := fun x => by
    have h := Real.cos_two_mul (x / 2)
    have h' := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h; linarith
  have s0 : 0 ≤ ∑ i, (1 - Real.cos (θ i)) :=
    Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (θ i)]
  have s1 : ∑ i, (1 - Real.cos (θ i)) ≤ 2 * Fintype.card ι := by
    calc ∑ i, (1 - Real.cos (θ i)) ≤ ∑ _i : ι, (2 : ℝ) :=
          Finset.sum_le_sum fun i _ => by linarith [Real.neg_one_le_cos (θ i)]
      _ = 2 * Fintype.card ι := by simp [mul_comm]
  have b0 := mul_nonneg hl s0
  have b1 := mul_le_mul_of_nonneg_left s1 hl
  have c : Real.cos (tickPhase lam mu θ) = 1 - mu - lam * ∑ i, (1 - Real.cos (θ i)) :=
    Real.cos_arccos (by linarith) (by linarith)
  have h := half (tickPhase lam mu θ)
  have e : ∑ i, (1 - Real.cos (θ i)) = 2 * ∑ i, Real.sin (θ i / 2) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => half _
  rw [c, e] at h
  linarith

/-- Light never outruns c: its phase per tick is at most √λ times its phase across the truss. -/
theorem light_at_most_c (lam : ℝ) (hl : 0 ≤ lam) (stable : lam * Fintype.card ι ≤ 1)
    (θ : ι → ℝ) : tickPhase lam 0 θ ≤ Real.sqrt (lam * ∑ i, θ i ^ 2) := by
  set b := Real.sqrt (lam * ∑ i, θ i ^ 2) with hb
  have hbb : 0 ≤ lam * ∑ i, θ i ^ 2 :=
    mul_nonneg hl (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have b2 : b ^ 2 = lam * ∑ i, θ i ^ 2 := Real.sq_sqrt hbb
  have st : (0 : ℝ) / 2 + lam * Fintype.card ι ≤ 1 := by linarith
  have sub : ∀ (n : ℕ) (φ : ι → ℝ),
      tickPhase lam 0 (fun i => (n + 1 : ℕ) * φ i) ≤ (n + 1 : ℕ) * tickPhase lam 0 φ := by
    intro n φ
    induction n with
    | zero => simp
    | succ n ih =>
      have h := no_radiation_ticks lam 0 hl le_rfl st (fun i => (n + 1 : ℕ) * φ i) φ
      have e : (fun i => ((n + 1 + 1 : ℕ) : ℝ) * φ i)
          = fun i => ((n + 1 : ℕ) : ℝ) * φ i + φ i := by funext i; push_cast; ring
      rw [e]; push_cast at h ih ⊢; linarith
  have small : ∀ φ : ι → ℝ, tickPhase lam 0 φ
      ≤ 2 * Real.arcsin (Real.sqrt (lam * ∑ i, φ i ^ 2) / 2) := by
    intro φ
    have r := tickPhase_rule lam 0 hl le_rfl st φ
    have t0 : 0 ≤ tickPhase lam 0 φ := Real.arccos_nonneg _
    have t1 : tickPhase lam 0 φ ≤ π := Real.arccos_le_pi _
    have hs : Real.sin (tickPhase lam 0 φ / 2) ≤ Real.sqrt (lam * ∑ i, φ i ^ 2) / 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [r, div_pow, Real.sq_sqrt (mul_nonneg hl (Finset.sum_nonneg fun i _ => sq_nonneg _)),
        zero_div, zero_add, mul_div_assoc, Finset.sum_div]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hl
      have := sq_le_sq.mpr (Real.abs_sin_le_abs (x := φ i / 2))
      calc _ ≤ (φ i / 2) ^ 2 := this
        _ = φ i ^ 2 / 2 ^ 2 := by ring
    have := Real.monotone_arcsin hs
    rw [Real.arcsin_sin (by linarith) (by linarith)] at this
    linarith
  have bound : ∀ n : ℕ, tickPhase lam 0 θ
      ≤ (n + 1 : ℕ) * (2 * Real.arcsin (b / 2 * ((n + 1 : ℕ) : ℝ)⁻¹)) := by
    intro n
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have h := sub n fun i => θ i / (n + 1 : ℕ)
    have e : (fun i => ((n + 1 : ℕ) : ℝ) * (θ i / (n + 1 : ℕ))) = θ := by
      funext i; field_simp
    rw [e] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hn.le)
    refine (small _).trans (le_of_eq ?_)
    congr 2
    have : lam * ∑ i, (θ i / (n + 1 : ℕ)) ^ 2 = (b * ((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
      rw [mul_pow, b2]; simp only [div_pow, ← Finset.sum_div]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]; ring
  have lim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (2 * Real.arcsin (b / 2 *
      ((n + 1 : ℕ) : ℝ)⁻¹))) atTop (𝓝 b) := by
    have hd : HasDerivAt (fun x : ℝ => Real.arcsin (b / 2 * x)) (b / 2) 0 := by
      have h0 : HasDerivAt Real.arcsin 1 (b / 2 * 0) := by
        have := Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
        simpa using this
      have h1 : HasDerivAt (fun x : ℝ => b / 2 * x) (b / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (b / 2)
      exact (HasDerivAt.comp (h := fun x : ℝ => b / 2 * x) 0 h0 h1).congr_deriv (one_mul _)
    have ht := hd.tendsto_slope_zero
    have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · exact (tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat
      · exact inv_ne_zero (by positivity)
    have h := (ht.comp hinv).const_mul 2
    rw [show 2 * (b / 2) = b by ring] at h
    refine h.congr fun n => ?_
    simp only [Function.comp, zero_add, mul_zero, Real.arcsin_zero, sub_zero, smul_eq_mul, inv_inv]
    ring
  exact ge_of_tendsto' lim bound

end TickRadiation

section Direction

/-- How much ticks and direction scale the lag of light moving along the unit vector n. -/
def lagFactor {ι : Type*} [Fintype ι] (lam : ℝ) (n : ι → ℝ) : ℝ := ∑ i, n i ^ 4 - lam

/-- On a stable truss light never leads: χ ≥ 0 in every direction. -/
theorem lagFactor_nonneg {ι : Type*} [Fintype ι] (lam : ℝ) (stable : lam * Fintype.card ι ≤ 1)
    (n : ι → ℝ) (hn : ∑ i, n i ^ 2 = 1) : 0 ≤ lagFactor lam n := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => n i ^ 2) fun _ => (1 : ℝ)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at cs
  rw [hn] at cs
  have e : ∑ i, (n i ^ 2) ^ 2 = ∑ i, n i ^ 4 := Finset.sum_congr rfl fun i _ => by ring
  rw [e] at cs
  unfold lagFactor
  have hc : (0 : ℝ) < Fintype.card ι := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with h0 | h0
    · rw [← h0] at cs; norm_num at cs
    · exact h0
  nlinarith

/-- A small χ means a direction close to a body diagonal: the distance between (|n₁|,|n₂|,|n₃|) and
    (1,1,1)/√3 is at most √(3χ). At χ = 1/1000 that is 0.055, about 3°. -/
theorem near_diagonal (n : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1) :
    ∑ i, (|n i| - 1 / Real.sqrt 3) ^ 2 ≤ 3 * lagFactor (1 / 3) n := by
  have h3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hp : 0 < 1 / Real.sqrt 3 := by positivity
  have key : ∀ i, (|n i| - 1 / Real.sqrt 3) ^ 2 ≤ 3 * (n i ^ 2 - 1 / 3) ^ 2 := by
    intro i
    have e : n i ^ 2 - 1 / 3 = (|n i| - 1 / Real.sqrt 3) * (|n i| + 1 / Real.sqrt 3) := by
      rw [← sq_abs, ← h3]; ring
    rw [e, mul_pow]
    have h1 : 1 / 3 ≤ (|n i| + 1 / Real.sqrt 3) ^ 2 := by
      rw [← h3]; exact pow_le_pow_left₀ hp.le (by linarith [abs_nonneg (n i)]) 2
    nlinarith [sq_nonneg (|n i| - 1 / Real.sqrt 3)]
  refine (Finset.sum_le_sum fun i _ => key i).trans (le_of_eq ?_)
  unfold lagFactor
  simp only [Fin.sum_univ_three] at hn ⊢
  linear_combination (-2 : ℝ) * hn

end Direction

section TickComposites

/-- The leading fragment for any strictly concave energy law F. -/
theorem leading_fragment_concave {ι : Type*} [Fintype ι] (F : ℝ → ℝ) (B : ℝ)
    (hF : StrictConcaveOn ℝ (Set.Icc 0 B) F) (F0 : F 0 = 0) (N : ℕ) (hN : 0 < N) (X : ℝ)
    (hX : 0 < X) (hz : X / N ≤ B) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (momentum : ∑ i, y i = X)
    (energy : ∑ i, F (y i) ≤ N * F (X / N)) : ∃ i, X / N ≤ y i := by
  by_contra hn
  push Not at hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : 0 < X / N := by positivity
  have ratio : ∀ t, 0 < t → t < X / N → t * F (X / N) < X / N * F t := by
    intro t ht htm
    have h := hF.2 (show (0 : ℝ) ∈ Set.Icc 0 B from ⟨le_rfl, hm.le.trans hz⟩)
      (show X / N ∈ Set.Icc 0 B from ⟨hm.le, hz⟩) hm.ne
      (show 0 < 1 - t / (X / N) by rw [sub_pos, div_lt_one₀ hm]; exact htm)
      (show 0 < t / (X / N) by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, F0, zero_add] at h
    rw [div_mul_cancel₀ _ hm.ne'] at h
    have h2 := mul_lt_mul_of_pos_left h hm
    have e : X / N * (t / (X / N) * F (X / N)) = t * F (X / N) := by field_simp
    rwa [e] at h2
  have hle : ∀ i, y i * F (X / N) ≤ X / N * F (y i) := fun i => by
    rcases (hy i).eq_or_lt with h | h
    · rw [← h, F0]; simp
    · exact (ratio _ h (hn i)).le
  obtain ⟨j, hj⟩ : ∃ j, 0 < y j := by
    by_contra h; push Not at h
    have : ∑ i, y i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  have hlt : ∑ i, y i * F (X / N) < ∑ i, X / N * F (y i) :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ _, ratio _ hj (hn j)⟩
  rw [← Finset.sum_mul, ← Finset.mul_sum, momentum] at hlt
  have h2 := mul_le_mul_of_nonneg_left energy hm.le
  have e : X / N * (N * F (X / N)) = X * F (X / N) := by field_simp
  rw [e] at h2; linarith

/-- Along a strut the energy law with ticks is strictly concave for λ < 1. -/
theorem axis_concave (lam : ℝ) (hl : 0 < lam) (hl1 : lam < 1) :
    StrictConcaveOn ℝ (Set.Icc 0 (π / 2))
      fun y => Real.arcsin (Real.sqrt lam * Real.sin y) := by
  have s0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hl
  have sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hl.le
  have hd : ∀ y ∈ Set.Ioo 0 (π / 2), HasDerivAt
      (fun y => Real.arcsin (Real.sqrt lam * Real.sin y))
      (Real.sqrt ((lam - lam * Real.sin y ^ 2) / (1 - lam * Real.sin y ^ 2))) y := by
    intro y hy
    have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])
    have hcos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
    have hs1 := Real.sin_sq_le_one y
    have hlt : Real.sqrt lam * Real.sin y < 1 := by
      have a : Real.sqrt lam < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hl1
      nlinarith [Real.sin_le_one y]
    have hpos : 0 < Real.sqrt lam * Real.sin y := by positivity
    have h := HasDerivAt.comp (h := fun y => Real.sqrt lam * Real.sin y) y
      (Real.hasDerivAt_arcsin (by linarith) hlt.ne)
      ((Real.hasDerivAt_sin y).const_mul (Real.sqrt lam))
    refine h.congr_deriv ?_
    rw [mul_pow, sq, show lam - lam * Real.sin y ^ 2 = (Real.sqrt lam * Real.cos y) ^ 2 by
      rw [mul_pow, sq, Real.cos_sq']; ring, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    ring
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) (by fun_prop) ?_
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(hd x hx).deriv, (hd y hy).deriv]
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])
  have hsxy : Real.sin x < Real.sin y :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) hy.2.le hxy
  have q : Real.sin x ^ 2 < Real.sin y ^ 2 := pow_lt_pow_left₀ hsxy hsx.le two_ne_zero
  have q1 := Real.sin_sq_le_one y
  have q2 := Real.sin_sq_le_one x
  have dx : 0 < 1 - lam * Real.sin x ^ 2 := by nlinarith
  have dy : 0 < 1 - lam * Real.sin y ^ 2 := by nlinarith
  refine Real.sqrt_lt_sqrt (div_nonneg (by nlinarith) dy.le) ?_
  rw [div_lt_div_iff₀ dy dx]
  nlinarith [mul_pos hl (sub_pos.mpr hl1), mul_pos (mul_pos hl (sub_pos.mpr hl1)) (sub_pos.mpr q)]

/-- With ticks as without, a body of N equal parts moving along a strut keeps at least 1/N of its
    momentum in one piece. X and y are half-phases per strut, energies are half-phases per tick. -/
theorem leading_fragment_ticks {ι : Type*} [Fintype ι] (lam : ℝ) (hl : 0 < lam) (hl1 : lam < 1)
    (N : ℕ) (hN : 0 < N) (X : ℝ) (hX : 0 < X) (hz : X / N ≤ π / 2) (y : ι → ℝ)
    (hy : ∀ i, 0 ≤ y i) (momentum : ∑ i, y i = X)
    (energy : ∑ i, Real.arcsin (Real.sqrt lam * Real.sin (y i))
      ≤ N * Real.arcsin (Real.sqrt lam * Real.sin (X / N))) : ∃ i, X / N ≤ y i :=
  leading_fragment_concave _ _ (axis_concave lam hl hl1) (by simp) N hN X hX hz y hy momentum energy

/-- The remodelling condition with lag factor χ: equal shares hold iff χE⁴ ≤ (2NM·E_P)². -/
theorem remodelling_ticks (N M E EP χ : ℝ) (hN : 0 < N) (hP : 0 < EP) :
    3 * (1 / N) ^ 4 * (χ * E ^ 4 / (12 * EP ^ 2)) ≤ (M / N) ^ 2 ↔
      χ * E ^ 4 ≤ (2 * N * M * EP) ^ 2 := by
  have e1 : 3 * (1 / N) ^ 4 * (χ * E ^ 4 / (12 * EP ^ 2)) = χ * E ^ 4 / (4 * N ^ 4 * EP ^ 2) := by
    field_simp; ring
  have e2 : (M / N) ^ 2 = (2 * N * M * EP) ^ 2 / (4 * N ^ 4 * EP ^ 2) := by field_simp; ring
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)]

/-- A nucleus of A nucleons is remodelled only at A times the energy of one nucleon, so heavy cosmic
    rays keep their ordinary structure where a single proton would not. -/
theorem remodelling_nucleus (A N M E EP χ : ℝ) (hA : 0 < A) :
    χ * E ^ 4 ≤ (2 * (A * N) * (A * M) * EP) ^ 2 ↔ χ * (E / A) ^ 4 ≤ (2 * N * M * EP) ^ 2 := by
  have e : (2 * (A * N) * (A * M) * EP) ^ 2 = (2 * N * M * EP) ^ 2 * A ^ 4 := by ring
  rw [e, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]

/-- Two-photon decay of a neutral pion: the lag of the shares z and 1 − z is affordable iff
    χE⁴z(1 − z) ≤ 4m²·E_P². -/
theorem pion_decay_shares (m EP χ E z : ℝ) (hE : 0 < E) (hP : 0 < EP) :
    χ * E ^ 3 / (24 * EP ^ 2) * (1 - z ^ 3 - (1 - z) ^ 3) ≤ m ^ 2 / (2 * E) ↔
      χ * E ^ 4 * (z * (1 - z)) ≤ 4 * m ^ 2 * EP ^ 2 := by
  have e1 : χ * E ^ 3 / (24 * EP ^ 2) * (1 - z ^ 3 - (1 - z) ^ 3)
      = χ * E ^ 4 * (z * (1 - z)) / (8 * E * EP ^ 2) := by field_simp; ring
  have e2 : m ^ 2 / (2 * E) = 4 * m ^ 2 * EP ^ 2 / (8 * E * EP ^ 2) := by field_simp; ring
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)]

/-- Above χE⁴ = 16m²·E_P² a neutral pion can no longer split into equal photons. -/
theorem pion_no_equal_split (m EP χ E : ℝ) (hE : 0 < E) (hP : 0 < EP)
    (h : 16 * m ^ 2 * EP ^ 2 < χ * E ^ 4) :
    ¬ χ * E ^ 3 / (24 * EP ^ 2) * (1 - (1 / 2) ^ 3 - (1 - 1 / 2) ^ 3) ≤ m ^ 2 / (2 * E) := by
  rw [pion_decay_shares m EP χ E (1 / 2) hE hP]
  linarith

/-- Along a strut at the largest tick (χ = 2/3) a proton is remodelled at 9.1 to 9.3 × 10¹⁸ eV. -/
theorem proton_remodelling_ticks (E EP : ℝ) (hE : 0 < E)
    (planck : EP ^ 2 = SI.ħ * SI.c ^ 5 / SI.G)
    (h : 2 / 3 * E ^ 4 = (2 * 3 * 1.50328e-10 * EP) ^ 2) :
    9.1e18 * 1.602176634e-19 < E ∧ E < 9.3e18 * 1.602176634e-19 := by
  rw [mul_pow, planck] at h
  constructor
  · refine lt_of_pow_lt_pow_left₀ 4 hE.le ?_
    norm_num [SI] at h ⊢; linarith
  · refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    norm_num [SI] at h ⊢; linarith

/-- Pion production at 5 × 10¹⁹ eV stays unaffordable in every direction with χ ≥ 1/1000, with the
    same generous photon as `pion_production_shut`. Energies in eV. -/
theorem pion_shut_ticks (m ξ z χ : ℝ) (hm : 1.349e8 ≤ m) (hξ : 0 < ξ)
    (hx : ξ ^ 2 = (5e19 * 1.602176634e-19 / (SI.ħ * SI.c)) ^ 2 * lp2 SI) (hz : 0 < z)
    (hz2 : z ≤ 1 / 2) (hχ : 1 / 1000 ≤ χ) :
    2 * 3e-3 < m ^ 2 / (2 * z * 5e19) + χ * (5e19 * ξ ^ 2 * z * (1 - z) / 8) := by
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hχ0 : 0 < χ := lt_of_lt_of_le (by norm_num) hχ
  have h := pion_cost m 5e19 (Real.sqrt χ * ξ) z hm0 (by norm_num) (by positivity) hz hz2
  have sq : (Real.sqrt χ * ξ) ^ 2 = χ * ξ ^ 2 := by rw [mul_pow, Real.sq_sqrt hχ0.le]
  have hb : (1.6e-17 : ℝ) < ξ ^ 2 := by rw [hx]; unfold lp2; norm_num [SI]
  have hm2 : (1.349e8 : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by norm_num) hm 2
  have hb2 : 1 / 1000 * 1.6e-17 < χ * ξ ^ 2 := by nlinarith
  have h1 : (2 * 3e-3 : ℝ) ^ 2 < (m * (Real.sqrt χ * ξ)) ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_right hm2 (by positivity : 0 ≤ χ * ξ ^ 2)
    rw [show (m * (Real.sqrt χ * ξ)) ^ 2 = m ^ 2 * (χ * ξ ^ 2) by rw [mul_pow, sq]]
    norm_num at hb2 this ⊢; linarith
  have hz3 : 0 ≤ 1 - z := by linarith
  have h2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (h1.trans_le h)
  rw [sq] at h2
  have e : 5e19 * (χ * ξ ^ 2) * z * (1 - z) / 8 = χ * (5e19 * ξ ^ 2 * z * (1 - z) / 8) := by ring
  rw [e] at h2; exact h2

end TickComposites

end QTS

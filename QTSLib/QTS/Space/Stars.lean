/-
  QTS · Stars
  Central pressure, light, lifetimes, white dwarfs and the limits on stars.
  Sections §54 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.EREPR

open Real Filter Topology

namespace QTS

/-! ## §54 Stars

Build a star from shells, as in §46: shell i has mass m i and radius r i, and pressure must hold
up its weight. That alone fixes a floor under the central pressure of *every* star of mass M and
radius R, whatever it is made of: P_c ≥ GM²/(8πR⁴) (`central_pressure_floor`, Milne's bound).

The rest is textbook stellar physics with its inputs as hypotheses: the virial theorem, black-body
light, the Eddington limit, the mass–luminosity law, white dwarfs and the Chandrasekhar limit, and
the compactness limit for a uniform star in GR. Order-one factors that need a numerical solution of
the structure equations are not derived. -/

section ShellStar

/-- Mass of shells 0, …, i. -/
def massWithin (m : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range (i + 1), m j

/-- Lifting the shells one by one: Σ M(≤i)·m i ≥ M²/2. -/
theorem shell_weight_sum (m : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, m i) ^ 2 / 2 ≤ ∑ i ∈ Finset.range N, massWithin m i * m i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun i => massWithin m i * m i)]
    unfold massWithin at ih ⊢
    rw [Finset.sum_range_succ m N]
    nlinarith [sq_nonneg (m N)]

/-- Floor under the central pressure: if each shell's weight G·M(≤i)·m i/r i² is carried by the
    pressure step across it, all shells lie within R and the surface pressure is 0, then
    P_c ≥ GM²/(8πR⁴). -/
theorem central_pressure_floor (G R : ℝ) (hG : 0 < G) (N : ℕ) (m r P : ℕ → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, 0 < r i) (hR : ∀ i, r i ≤ R) (surface : P N = 0)
    (balance : ∀ i, 4 * π * r i ^ 2 * (P i - P (i + 1)) = G * massWithin m i * m i / r i ^ 2) :
    G * (∑ i ∈ Finset.range N, m i) ^ 2 / (8 * π * R ^ 4) ≤ P 0 := by
  have hπ := Real.pi_pos
  have hR0 : 0 < R := (hr 0).trans_le (hR 0)
  have hstep : ∀ i, G / (4 * π * R ^ 4) * (massWithin m i * m i) ≤ P i - P (i + 1) := by
    intro i
    have hri := hr i
    have hw : 0 ≤ massWithin m i * m i :=
      mul_nonneg (Finset.sum_nonneg fun j _ => hm j) (hm i)
    have e : P i - P (i + 1) = G / (4 * π * r i ^ 4) * (massWithin m i * m i) := by
      have hb := balance i
      rw [eq_div_iff (by positivity)] at hb
      field_simp; linarith
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hw
    exact div_le_div_of_nonneg_left hG.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hri.le (hR i) 4) (by positivity))
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => hstep i
  rw [← Finset.mul_sum, Finset.sum_range_sub', surface, sub_zero] at hsum
  refine le_trans ?_ hsum
  have h := mul_le_mul_of_nonneg_left (shell_weight_sum m N)
    (show 0 ≤ G / (4 * π * R ^ 4) by positivity)
  refine le_trans (le_of_eq ?_) h
  field_simp; ring

/-- For the Sun the floor is over 4.4 × 10¹³ Pa, some 440 million atmospheres. (Detailed models
    give a few hundred times more.) -/
theorem sun_pressure_floor : 4.4e13 < SI.G * 1.989e30 ^ 2 / (8 * π * 6.957e8 ^ 4) := by
  have p := Real.pi_lt_d2
  have := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  have h : (4.4e13 : ℝ) * (8 * 3.15 * 6.957e8 ^ 4) < SI.G * 1.989e30 ^ 2 := by norm_num [SI]
  nlinarith

end ShellStar

/-- Losing energy speeds a star's particles up: with the virial relation 2K + U = 0, their energy of
    motion K rises by exactly the energy lost to space. In a star of ordinary gas that means it gets
    hotter. In a white dwarf K is mostly not heat, and the star cools. -/
theorem star_heats_as_it_radiates (K₁ U₁ K₂ U₂ lost : ℝ) (v₁ : 2 * K₁ + U₁ = 0)
    (v₂ : 2 * K₂ + U₂ = 0) (h : K₂ + U₂ = K₁ + U₁ - lost) : K₂ = K₁ + lost := by linarith

/-- Black-body luminosity L = 4πR²σT⁴. -/
noncomputable def starLuminosity (σ R T : ℝ) : ℝ := 4 * π * R ^ 2 * σ * T ^ 4

/-- The Sun's radius and 5772 K surface give 3.81–3.84 × 10²⁶ W. -/
theorem sun_luminosity : 3.81e26 < starLuminosity 5.670374e-8 6.957e8 5772 ∧
    starLuminosity 5.670374e-8 6.957e8 5772 < 3.84e26 := by
  have a := Real.pi_gt_d4; have b := Real.pi_lt_d4
  unfold starLuminosity
  constructor <;> norm_num <;> linarith

/-- Eddington limit: light of luminosity L does not blow off gas of opacity κ iff L ≤ 4πGMc/κ, at
    any distance. -/
theorem eddington_limit (G M c κ L r : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hr : 0 < r) :
    κ * L / (4 * π * r ^ 2 * c) ≤ G * M / r ^ 2 ↔ L ≤ 4 * π * G * M * c / κ := by
  have := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), le_div_iff₀ hκ]
  have hr2 : 0 < r ^ 2 := by positivity
  constructor
  · intro h; refine le_of_mul_le_mul_right ?_ hr2; linarith
  · intro h; have := mul_le_mul_of_nonneg_right h hr2.le; linarith

/-- Mass–luminosity law: core temperature T = bM/R (virial) and radiative leakage
    L = C·R⁴T⁴/M (constant opacity) give L = Cb⁴M³. The radius drops out. -/
theorem mass_luminosity (C b M R T L : ℝ) (hM : M ≠ 0) (hR : R ≠ 0) (virial : T = b * M / R)
    (leak : L = C * R ^ 4 * T ^ 4 / M) : L = C * b ^ 4 * M ^ 3 := by
  rw [leak, virial]; field_simp

/-- Heavy stars die young: with fuel ∝ M and L ∝ M³, lifetime goes as 1/M². -/
theorem lifetime_ratio (ε k M x : ℝ) (hM : M ≠ 0) (hk : k ≠ 0) (hx : x ≠ 0) :
    ε * (x * M) / (k * (x * M) ^ 3) = ε * M / (k * M ^ 3) / x ^ 2 := by field_simp

/-- The Sun burning a tenth of its hydrogen at 0.7% efficiency shines for 10 to 11 billion
    years (3.156 × 10⁷ s each). -/
theorem sun_lifetime : 1.0e10 < 0.1 * 0.007 * 1.989e30 * SI.c ^ 2 / 3.828e26 / 3.156e7 ∧
    0.1 * 0.007 * 1.989e30 * SI.c ^ 2 / 3.828e26 / 3.156e7 < 1.1e10 := by
  constructor <;> norm_num [SI]

/-- A cold star's energy A/R² − B/R (degenerate electrons against gravity) is least exactly at
    R = 2A/B: a white dwarf needs no heat to stand up. -/
theorem dwarf_radius (A B R : ℝ) (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) :
    -(B ^ 2 / (4 * A)) ≤ A / R ^ 2 - B / R ∧
      (A / R ^ 2 - B / R = -(B ^ 2 / (4 * A)) ↔ R = 2 * A / B) := by
  have e : A / R ^ 2 - B / R = -(B ^ 2 / (4 * A)) + (2 * A - B * R) ^ 2 / (4 * A * R ^ 2) := by
    field_simp; ring
  constructor
  · rw [e]; have : 0 ≤ (2 * A - B * R) ^ 2 / (4 * A * R ^ 2) := by positivity
    linarith
  · rw [e, add_eq_left, div_eq_zero_iff, or_iff_left (by positivity), sq_eq_zero_iff,
      eq_div_iff hB.ne']
    constructor <;> intro h <;> linarith

/-- With A = aM^(5/3) and B = bM², the radius is (2a/b)M^(−1/3): heavier white dwarfs are
    smaller. -/
theorem dwarf_mass_radius (a b M : ℝ) (hM : 0 < M) (hb : b ≠ 0) :
    2 * (a * M ^ (5 / 3 : ℝ)) / (b * M ^ (2 : ℝ)) = 2 * a / b * M ^ (-(1 / 3) : ℝ) := by
  have h : M ^ (5 / 3 : ℝ) = M ^ (2 : ℝ) * M ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hM]; norm_num
  have := (Real.rpow_pos_of_pos hM 2).ne'
  rw [h]; field_simp

/-- Chandrasekhar limit: once electrons are relativistic the energy is (aM^(4/3) − bM²)/R. It has
    a floor, so the star does not collapse without end, iff M^(2/3) ≤ a/b. -/
theorem chandrasekhar (a b M : ℝ) (hb : 0 < b) (hM : 0 < M) :
    (∃ E, ∀ R > 0, E ≤ (a * M ^ (4 / 3 : ℝ) - b * M ^ (2 : ℝ)) / R) ↔
      M ^ (2 / 3 : ℝ) ≤ a / b := by
  have h : M ^ (2 : ℝ) = M ^ (4 / 3 : ℝ) * M ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hM]; norm_num
  have h43 := Real.rpow_pos_of_pos hM (4 / 3)
  have e : a * M ^ (4 / 3 : ℝ) - b * M ^ (2 : ℝ) = M ^ (4 / 3 : ℝ) * (a - b * M ^ (2 / 3 : ℝ)) := by
    rw [h]; ring
  rw [e, le_div_iff₀ hb]
  constructor
  · rintro ⟨E, hE⟩
    by_contra hn
    push Not at hn
    set q := M ^ (4 / 3 : ℝ) * (a - b * M ^ (2 / 3 : ℝ)) with hq
    have hq0 : q < 0 := mul_neg_of_pos_of_neg h43 (by linarith)
    have hd : 0 < |E| + 1 := by positivity
    have h1 := hE (-q / (|E| + 1)) (div_pos (neg_pos.mpr hq0) hd)
    have h2 : q / (-q / (|E| + 1)) = -(|E| + 1) := by
      have := hq0.ne; field_simp
    rw [h2] at h1
    linarith [neg_abs_le E]
  · intro hle
    refine ⟨0, fun R hR => div_nonneg (mul_nonneg h43.le ?_) hR.le⟩
    linarith

/-- The scale of that limit is (Planck mass)³/(proton mass)². -/
noncomputable def chandraScale (K : Consts) (mp : ℝ) : ℝ := (Ep K / K.c ^ 2) ^ 3 / mp ^ 2

theorem chandraScale_sq (K : Consts) (mp : ℝ) :
    chandraScale K mp ^ 2 = (K.ħ * K.c / K.G) ^ 3 / mp ^ 4 := by
  have hc := K.c_pos; have hG := K.G_pos
  have h : (Ep K / K.c ^ 2) ^ 2 = K.ħ * K.c / K.G := by
    have e : Ep K = K.c ^ 4 * lp K / K.G := rfl
    rw [e, div_pow, div_pow, mul_pow, lp_sq]; unfold lp2; field_simp
  unfold chandraScale
  rw [div_pow, ← pow_mul, ← pow_mul, mul_comm 3 2, pow_mul, h]

/-- Numerically that is 1.8 to 1.9 solar masses. (The full calculation multiplies it by about
    0.77 for carbon–oxygen stars, giving the observed 1.4.) -/
theorem chandraScale_solar : 1.8 * 1.989e30 < chandraScale SI 1.67262e-27 ∧
    chandraScale SI 1.67262e-27 < 1.9 * 1.989e30 := by
  have hs := chandraScale_sq SI 1.67262e-27
  have h0 : 0 ≤ chandraScale SI 1.67262e-27 := by
    have := Real.sqrt_nonneg (lp2 SI)
    have hc := SI.c_pos; have hG := SI.G_pos
    have e : Ep SI = SI.c ^ 4 * lp SI / SI.G := rfl
    unfold chandraScale; rw [e]; unfold lp; positivity
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 h0 ?_
    rw [hs]; norm_num [SI]
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hs]; norm_num [SI]

/-- Compactness limit: in GR a uniform star with x = GM/(Rc²) has central pressure
    ρc²(1 − √(1−2x))/(3√(1−2x) − 1), taken from Schwarzschild's 1916 interior solution. Its
    denominator is positive iff x < 4/9, i.e. R > (9/8)·2GM/c². -/
theorem uniform_star_compactness (x : ℝ) (_hx : x < 1 / 2) :
    0 < 3 * Real.sqrt (1 - 2 * x) - 1 ↔ x < 4 / 9 := by
  have h : 0 < 3 * Real.sqrt (1 - 2 * x) - 1 ↔ 1 / 3 < Real.sqrt (1 - 2 * x) := by
    constructor <;> intro h <;> linarith
  rw [h, Real.lt_sqrt (by norm_num)]
  constructor <;> intro h <;> linarith

end QTS

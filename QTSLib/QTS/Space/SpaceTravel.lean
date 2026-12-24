/-
  QTS · SpaceTravel
  Relativistic rockets, ship time, fuel, when to leave, and whether the truss slows a ship.
  Sections §58 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.NegativeEnergy

open Real Filter Topology

namespace QTS

/-! ## §58 Space travel

**Rockets.** A rocket adds rapidity η, with v = c·tanh η. Momentum conservation fixes
η = (u/c)·ln(m₀/m₁) (`rocket_rapidity`), so no amount of fuel reaches c (`below_light`). Chemical
fuel cannot reach even c/10 (`chemical_hopeless`).

**Ship time.** At constant acceleration g, with a flip halfway, thirty years on board covers more
than 2.5 million light-years, the distance to Andromeda (`andromeda_in_thirty_years`). The catch is
fuel: even a perfect light-drive needs over 10¹³ kg per kilogram delivered (`andromeda_fuel`), and
millions of years pass at home.

**Does the truss slow a ship?** Waves on a truss lag c slightly, so a load moving at v < c can keep
pace with some of them and could lose energy to them, as Cherenkov radiation does in glass. Every
such wave has (ka/2)² ≥ 6(1 − v/c) (`truss_drag_modes`): on Planck-length struts, at 99.9999% of c,
wavelengths under 10⁻³¹ m (`drag_wavelength`). A smooth load far larger than that should barely
couple to them; the coupling itself is not computed here. Below 2c/π no wave of the first zone
keeps pace at all (`no_drag_below`).

**A test QTS has to face.** A single very fast particle, unlike a ship, could couple to these waves.
Cosmic rays that reach us therefore limit how far gravity can lag light: by under 2 × 10⁻¹⁵ if they
come from our galaxy, and far less if they come from beyond it (Moore and Nelson 2001,
arXiv:hep-ph/0106220). At 10²⁰ eV, Planck-length struts give a lag of 3 × 10⁻¹⁸
(`cosmic_ray_lag`). That passes the first limit; the second could rule such struts out, and is not
settled here.

**Faster than light** would reverse cause and effect for some observer (`ftl_reverses_time`), and
the known warp and wormhole designs need the negative energy limited in §57.

Apart from the truss waves this is standard material; the waiting argument is Kennedy's (2006). -/

section Rockets

/-- Rapidities add when speeds combine: Einstein's velocity addition, in units of c. -/
theorem rapidity_add (x y : ℝ) :
    Real.tanh (x + y) = (Real.tanh x + Real.tanh y) / (1 + Real.tanh x * Real.tanh y) := by
  have hx := (Real.cosh_pos x).ne'
  have hy := (Real.cosh_pos y).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_add, Real.cosh_add]
  have h : Real.cosh x * Real.cosh y + Real.sinh x * Real.sinh y ≠ 0 := by
    rw [← Real.cosh_add]; exact (Real.cosh_pos _).ne'
  have e : 1 + Real.sinh x / Real.cosh x * (Real.sinh y / Real.cosh y)
      = (Real.cosh x * Real.cosh y + Real.sinh x * Real.sinh y) / (Real.cosh x * Real.cosh y) := by
    field_simp
  have e2 : Real.sinh x / Real.cosh x + Real.sinh y / Real.cosh y
      = (Real.sinh x * Real.cosh y + Real.cosh x * Real.sinh y) / (Real.cosh x * Real.cosh y) := by
    field_simp
  rw [e, e2, div_div_div_cancel_right₀ (mul_ne_zero hx hy)]

/-- Relativistic rocket equation. In the ship's own frame exhaust at speed u = wc carries away
    momentum at the rate M·η′ = −w·M′. Then η gains w·ln(m₀/m₁). -/
theorem rocket_rapidity (M η M' η' : ℝ → ℝ) (w T : ℝ)
    (hM : ∀ t, HasDerivAt M (M' t) t) (hη : ∀ t, HasDerivAt η (η' t) t) (hpos : ∀ t, 0 < M t)
    (momentum : ∀ t, M t * η' t = -w * M' t) :
    η T - η 0 = w * Real.log (M 0 / M T) := by
  have hd : ∀ t, HasDerivAt (fun t => η t + w * Real.log (M t)) 0 t := fun t => by
    refine ((hη t).add (((hM t).log (hpos t).ne').const_mul w)).congr_deriv ?_
    have h := (hpos t).ne'
    have : η' t = -w * M' t / M t := by rw [eq_div_iff h, mul_comm]; exact momentum t
    rw [this]; ring
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) T 0
  rw [Real.log_div (hpos 0).ne' (hpos T).ne']; linarith

/-- However much fuel is burned, the speed stays below c. -/
theorem below_light (c w R : ℝ) (hc : 0 < c) : c * Real.tanh (w * Real.log R) < c := by
  nlinarith [Real.tanh_lt_one (w * Real.log R)]

/-- Best possible exhaust, light itself (w = 1): the mass ratio for a burn from rest to speed βc
    is √((1 + β)/(1 − β)). -/
theorem light_drive_ratio (η : ℝ) :
    Real.exp η ^ 2 = (1 + Real.tanh η) / (1 - Real.tanh η) := by
  have hc := Real.cosh_pos η
  have h1 : 1 - Real.tanh η = Real.exp (-η) / Real.cosh η := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]; field_simp
  have h2 : 1 + Real.tanh η = Real.exp η / Real.cosh η := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]; field_simp
  rw [h1, h2, div_div_div_cancel_right₀ hc.ne', Real.exp_neg]
  have := (Real.exp_pos η).ne'
  field_simp

/-- A return trip at 0.9c takes four burns (go, stop, start back, stop). Even a perfect light-drive
    must then start with 361 times the mass it brings home. -/
theorem return_trip_at_nine_tenths (η : ℝ) (h : Real.tanh η = 0.9) : Real.exp η ^ 4 = 361 := by
  have e : Real.exp η ^ 4 = (Real.exp η ^ 2) ^ 2 := by ring
  rw [e, light_drive_ratio, h]; norm_num

/-- Chemical exhaust (4.5 km/s) to reach c/10: the mass ratio exceeds 10¹⁰⁰. The observable
    universe holds of order 10⁵³ kg of ordinary matter. -/
theorem chemical_hopeless : (10 : ℝ) ^ 100 < Real.exp (SI.c / 10 / 4500) := by
  have h : (240 : ℝ) ≤ SI.c / 10 / 4500 := by norm_num [SI]
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (10 : ℝ) ^ 100 < 2.7 ^ 240 := by norm_num
    _ ≤ Real.exp 1 ^ 240 := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp 240 := by rw [← Real.exp_natCast_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr h

/-- Moving mass m at speed v costs at least ½mv² (Newton underestimates Einstein). -/
theorem kinetic_energy_bound (m c β : ℝ) (hm : 0 < m) (h0 : 0 ≤ β) (h1 : β < 1) :
    m * (β * c) ^ 2 / 2 ≤ (1 / Real.sqrt (1 - β ^ 2) - 1) * (m * c ^ 2) := by
  have hq : 0 < 1 - β ^ 2 := by nlinarith
  have hs := Real.sqrt_pos.mpr hq
  have hsq := Real.sq_sqrt hq.le
  have hs2 : Real.sqrt (1 - β ^ 2) ≤ 1 - β ^ 2 / 2 := by
    rw [Real.sqrt_le_left (by nlinarith)]; nlinarith [sq_nonneg (β ^ 2)]
  have h : 1 + β ^ 2 / 2 ≤ 1 / Real.sqrt (1 - β ^ 2) := by
    rw [le_div_iff₀ hs]; nlinarith [sq_nonneg (β ^ 2)]
  have := mul_le_mul_of_nonneg_right h (show 0 ≤ m * c ^ 2 by positivity)
  nlinarith

/-- A 1000-tonne ship at c/10 carries over 4.4 × 10²⁰ J. -/
theorem starship_energy : 4.4e20 < 1e6 * (0.1 * SI.c) ^ 2 / 2 := by norm_num [SI]

/-- A perfectly reflecting sail gets thrust F = 2P/c, so each newton costs c/2: almost 150 MW of
    light. -/
theorem sail_power (P F : ℝ) (sail : F = 2 * P / SI.c) (hF : F = 1) :
    1.49e8 < P ∧ P < 1.5e8 := by
  have hc : (0 : ℝ) < SI.c := SI.c_pos
  rw [hF, eq_div_iff hc.ne'] at sail
  constructor <;> norm_num [SI] at sail ⊢ <;> linarith

end Rockets

section ConstantAcceleration

/-- The worldline t = (c/g)sinh(gτ/c), x = (c²/g)(cosh(gτ/c) − 1): its velocities per unit ship
    time are cosh and c·sinh, so c²t′² − x′² = c² and τ really is ship time. -/
theorem ship_clock (c g τ : ℝ) (hc : 0 < c) (hg : 0 < g) :
    HasDerivAt (fun τ => c / g * Real.sinh (g * τ / c)) (Real.cosh (g * τ / c)) τ ∧
    HasDerivAt (fun τ => c ^ 2 / g * (Real.cosh (g * τ / c) - 1)) (c * Real.sinh (g * τ / c)) τ ∧
    c ^ 2 * Real.cosh (g * τ / c) ^ 2 - (c * Real.sinh (g * τ / c)) ^ 2 = c ^ 2 := by
  have hl : HasDerivAt (fun τ => g * τ / c) (g / c) τ := by
    simpa using ((hasDerivAt_id' τ).const_mul g).div_const c
  refine ⟨?_, ?_, ?_⟩
  · refine (hl.sinh.const_mul (c / g)).congr_deriv ?_
    field_simp
  · refine ((hl.cosh.sub_const 1).const_mul (c ^ 2 / g)).congr_deriv ?_
    field_simp
  · have := Real.cosh_sq (g * τ / c)
    rw [this]; ring

/-- Distance covered in ship time T, speeding up for T/2 and slowing down for T/2. -/
noncomputable def flipDistance (c g T : ℝ) : ℝ :=
  2 * (c ^ 2 / g * (Real.cosh (g * (T / 2) / c) - 1))

theorem thirty_year_rapidity :
    15 ≤ 9.80665 * (30 * 31557600 / 2) / SI.c := by norm_num [SI]

theorem exp_fifteen : (3.2e6 : ℝ) < Real.exp 15 := by
  have h2 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (3.2e6 : ℝ) < 2.718 ^ 15 := by norm_num
    _ ≤ Real.exp 1 ^ 15 := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp 15 := by rw [← Real.exp_natCast_mul]; norm_num

/-- At a steady one g, thirty years of ship time covers more than 2.5 million light-years,
    stopping at the far end. -/
theorem andromeda_in_thirty_years :
    2.5e6 * (SI.c * 31557600) < flipDistance SI.c 9.80665 (30 * 31557600) := by
  have h1 := exp_fifteen.trans_le (Real.exp_le_exp.mpr thirty_year_rapidity)
  have h2 : 1.6e6 < Real.cosh (9.80665 * (30 * 31557600 / 2) / SI.c) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(9.80665 * (30 * 31557600 / 2) / SI.c))]
  have h3 : 2.5e6 * (SI.c * 31557600) < 2 * (SI.c ^ 2 / 9.80665 * (1.6e6 - 1)) := by
    norm_num [SI]
  have h4 : 0 < SI.c ^ 2 / 9.80665 := by norm_num [SI]
  unfold flipDistance
  nlinarith

/-- The fuel for that trip: a perfect light-drive needs mass ratio e^(gT/c) > 10¹³. -/
theorem andromeda_fuel : 1e13 < Real.exp (9.80665 * (30 * 31557600) / SI.c) := by
  have h : 9.80665 * (30 * 31557600) / SI.c =
      9.80665 * (30 * 31557600 / 2) / SI.c + 9.80665 * (30 * 31557600 / 2) / SI.c := by ring
  have h1 := exp_fifteen.trans_le (Real.exp_le_exp.mpr thirty_year_rapidity)
  rw [h, Real.exp_add]; nlinarith

/-- A trip over distance D at speed βc lasts D/(βc) at home and √(1 − β²) times that on board. At
    0.99c the four light-years to the nearest star take under 7½ months of ship time. -/
theorem nearest_star_on_board : 4.25 / 0.99 * Real.sqrt (1 - 0.99 ^ 2) < 0.61 := by
  have : Real.sqrt (1 - 0.99 ^ 2) < 0.1411 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

end ConstantAcceleration

/-- When to leave: if attainable speed grows as v₀e^(rt), leaving at time t arrives at
    t + D/(v₀e^(rt)), and no departure beats (1 + ln(rD/v₀))/r. -/
theorem no_earlier_arrival (r D v₀ t : ℝ) (hr : 0 < r) (hD : 0 < D) (hv : 0 < v₀) :
    (1 + Real.log (r * D / v₀)) / r ≤ t + D / (v₀ * Real.exp (r * t)) := by
  have hy : 0 < r * D / v₀ * Real.exp (-(r * t)) := by positivity
  have h := Real.log_le_sub_one_of_pos hy
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
  rw [div_le_iff₀ hr]
  have e : (t + D / (v₀ * Real.exp (r * t))) * r
      = r * t + r * D / v₀ * Real.exp (-(r * t)) := by
    rw [Real.exp_neg]; field_simp
  rw [e]; linarith

/-- That bound is reached by leaving when the remaining trip would last exactly 1/r. -/
theorem best_departure (r D v₀ : ℝ) (hr : 0 < r) (hD : 0 < D) (hv : 0 < v₀) :
    Real.log (r * D / v₀) / r + D / (v₀ * Real.exp (r * (Real.log (r * D / v₀) / r)))
      = (1 + Real.log (r * D / v₀)) / r := by
  rw [mul_div_cancel₀ _ hr.ne', Real.exp_log (by positivity)]; field_simp; ring

section TrussDrag

/-- On a truss a wave of wavenumber k has ω = (2c/a)·sin(ka/2). A load moving at v keeps pace with
    it when ω = vk. Every such wave has (ka/2)² ≥ 6(1 − v/c), so slower ships meet only shorter
    waves. -/
theorem truss_drag_modes (c a k v : ℝ) (hc : 0 < c) (ha : 0 < a) (hk : 0 < k)
    (pace : 2 * c / a * Real.sin (k * a / 2) = v * k) : 6 * (1 - v / c) ≤ (k * a / 2) ^ 2 := by
  set x := k * a / 2 with hx
  have hx0 : 0 < x := by positivity
  have e : Real.sin x = v / c * x := by
    have : k = 2 * x / a := by rw [hx]; field_simp
    rw [this] at pace; field_simp at pace ⊢; linarith
  have hs := Real.sin_gt_sub_cube hx0
  rw [e] at hs
  have h3 : x * (1 - v / c) < x * (x ^ 2 / 6) := by nlinarith
  have := lt_of_mul_lt_mul_left h3 hx0.le
  linarith

/-- Below 2c/π no wave of the first zone (ka ≤ π) moves slowly enough to keep pace. -/
theorem no_drag_below (c a k v : ℝ) (hc : 0 < c) (ha : 0 < a) (hk : 0 < k) (hz : k * a ≤ π)
    (hv : v < 2 / π * c) : v * k < 2 * c / a * Real.sin (k * a / 2) := by
  have hx0 : 0 ≤ k * a / 2 := by positivity
  have h := Real.mul_le_sin hx0 (by linarith)
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * c / a by positivity)
  have e : 2 * c / a * (2 / π * (k * a / 2)) = 2 / π * c * k := by field_simp
  rw [e] at h1
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hv hk) h1

/-- For Planck-length struts and a ship at 99.9999% of c, those waves are shorter than 10⁻³¹ m. -/
theorem drag_wavelength (k v : ℝ) (hk : 0 < k) (hs : v ≤ 0.999999 * SI.c)
    (pace : 2 * SI.c / lp SI * Real.sin (k * lp SI / 2) = v * k) : 2 * π / k < 1e-31 := by
  have hl : 0 < lp SI := Real.sqrt_pos.mpr (lp2_pos SI)
  have hu : lp SI < 1.62e-35 := by
    unfold lp
    rw [Real.sqrt_lt' (by norm_num)]
    unfold lp2; norm_num [SI]
  have h := truss_drag_modes SI.c (lp SI) k v SI.c_pos hl hk pace
  have hvc : v / SI.c ≤ 0.999999 := (div_le_iff₀ SI.c_pos).mpr hs
  have h2 : (0.001 : ℝ) ^ 2 ≤ (k * lp SI / 2) ^ 2 := by norm_num at hvc ⊢; linarith
  have h3 : 0.001 ≤ k * lp SI / 2 := le_of_sq_le_sq h2 (by positivity)
  have h4 : k * lp SI < k * 1.62e-35 := mul_lt_mul_of_pos_left hu hk
  rw [div_lt_iff₀ hk]
  have := Real.pi_lt_d2
  norm_num at h3 h4 ⊢
  linarith

/-- The truss lag (ka)²/24 (§3) at cosmic-ray energy, 10²⁰ eV = 16.02 J, for Planck-length struts. -/
theorem cosmic_ray_lag : 2.7e-18 < (16.02 / (SI.ħ * SI.c)) ^ 2 * lp2 SI / 24 ∧
    (16.02 / (SI.ħ * SI.c)) ^ 2 * lp2 SI / 24 < 2.9e-18 := by
  unfold lp2; constructor <;> norm_num [SI]

end TrussDrag

/-- A signal faster than light (w > c) arrives before it was sent for every observer moving with
    c²/w < v < c. -/
theorem ftl_reverses_time (c v w t : ℝ) (hc : 0 < c) (hv : 0 ≤ v) (hvc : v < c) (hw : 0 < w)
    (ht : 0 < t) :
    (t - v * (w * t) / c ^ 2) / Real.sqrt (1 - v ^ 2 / c ^ 2) < 0 ↔ c ^ 2 / w < v := by
  have hq : 0 < 1 - v ^ 2 / c ^ 2 := by
    rw [sub_pos, div_lt_one₀ (by positivity)]; nlinarith
  have hs := Real.sqrt_pos.mpr hq
  have e : t - v * (w * t) / c ^ 2 = t / c ^ 2 * (c ^ 2 - v * w) := by field_simp
  have hp : 0 < t / c ^ 2 := by positivity
  rw [div_lt_iff₀ hs, zero_mul, e, div_lt_iff₀ hw]
  constructor
  · intro h; by_contra hn
    have : 0 ≤ t / c ^ 2 * (c ^ 2 - v * w) := mul_nonneg hp.le (by linarith)
    linarith
  · intro h; exact mul_neg_of_pos_of_neg hp (by linarith)

end QTS

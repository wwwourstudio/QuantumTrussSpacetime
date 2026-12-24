/-
  QTS · OrbitsAndHoles
  Escape speed, orbital energy, tides, Roche limit, photon sphere, ISCO.
  Sections §47 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.ShellTruss

open Real Filter Topology

namespace QTS

/-! ## §47 Orbits, tides and black-hole orbits

Textbook space physics in the field g = GM/r² that §46 obtains from struts. The photon sphere and
the innermost stable orbit use the Schwarzschild effective potentials, taken from GR and not
derived from the truss; there m = GM/c² is the mass as a length, so the horizon is at 2m. -/

/-- Escape speed is √2 times circular speed at the same radius. -/
theorem escape_eq_sqrt_two_circular (G M r vc ve : ℝ) (hr : 0 < r) (hvc : 0 ≤ vc) (hve : 0 ≤ ve)
    (circ : vc ^ 2 / r = G * M / r ^ 2) (esc : ve ^ 2 / 2 = G * M / r) :
    ve = Real.sqrt 2 * vc := by
  have h1 : vc ^ 2 = G * M / r := by field_simp at circ ⊢; linarith
  have h2 : ve ^ 2 = (Real.sqrt 2 * vc) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, h1]; linarith
  exact (sq_eq_sq₀ hve (by positivity)).mp h2

/-- A circular orbit's energy per unit mass is −GM/(2r): half the potential energy (virial). -/
theorem circular_orbit_energy (G M r v : ℝ) (hr : 0 < r) (circ : v ^ 2 / r = G * M / r ^ 2) :
    v ^ 2 / 2 - G * M / r = -(G * M / (2 * r)) := by
  have h1 : v ^ 2 = G * M / r := by field_simp at circ ⊢; linarith
  rw [h1]; field_simp; ring

/-- Derivative of c/xⁿ⁺¹. -/
lemma hasDerivAt_div_pow (c r : ℝ) (hr : r ≠ 0) (n : ℕ) :
    HasDerivAt (fun x => c / x ^ (n + 1)) (-((n + 1) * c / r ^ (n + 2))) r := by
  have h := ((hasDerivAt_pow (n + 1) r).fun_inv (pow_ne_zero _ hr)).const_mul c
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · push_cast; field_simp; ring
  · exact div_eq_mul_inv _ _

/-- Tides: the field GM/r² changes with distance at the rate −2GM/r³. -/
theorem tidal_gradient (G M r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x => G * M / x ^ 2) (-(2 * G * M / r ^ 3)) r := by
  refine (hasDerivAt_div_pow (G * M) r hr 1).congr_deriv ?_
  norm_num; ring

/-- Roche limit (rigid, tide only): a moon of mass m and radius s at distance R holds itself
    together against the tide 2GMs/R³ iff R³ > 2(M/m)s³. -/
theorem roche_limit (G M m s R : ℝ) (hG : 0 < G) (hm : 0 < m) (hs : 0 < s) (hR : 0 < R) :
    2 * G * M * s / R ^ 3 < G * m / s ^ 2 ↔ 2 * (M / m) * s ^ 3 < R ^ 3 := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : 2 * (M / m) * s ^ 3 = 2 * M * s ^ 3 / m := by ring
  rw [e, div_lt_iff₀ hm]
  constructor
  · intro h
    refine lt_of_mul_lt_mul_left ?_ hG.le
    linarith
  · intro h
    have := mul_lt_mul_of_pos_left h hG
    linarith

/-- Effective potential for light around a Schwarzschild black hole. -/
noncomputable def photonV (m r : ℝ) : ℝ := (1 - 2 * m / r) / r ^ 2

theorem photonV_deriv (m r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (photonV m) (-2 * (r - 3 * m) / r ^ 4) r := by
  have h := (hasDerivAt_div_pow 1 r hr 1).sub (hasDerivAt_div_pow (2 * m) r hr 2)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · field_simp; norm_num; ring
  · simp only [photonV, Pi.sub_apply]; ring

/-- Photon sphere: light can circle a black hole only at r = 3GM/c², 1.5 horizon radii. -/
theorem photon_sphere (m r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (photonV m) 0 r ↔ r = 3 * m := by
  constructor
  · intro h
    have h0 := (photonV_deriv m r hr).unique h
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · linarith
    · exact absurd h0 (pow_ne_zero 4 hr)
  · intro h
    have := photonV_deriv m r hr
    rwa [h, sub_self, mul_zero, zero_div, ← h] at this

/-- Effective potential for a massive particle; J is squared angular momentum per unit mass,
    in units of length². -/
noncomputable def orbitV (m J r : ℝ) : ℝ := (1 - 2 * m / r) * (1 + J / r ^ 2)
noncomputable def dOrbitV (m J r : ℝ) : ℝ := 2 * m / r ^ 2 - 2 * J / r ^ 3 + 6 * m * J / r ^ 4
noncomputable def d2OrbitV (m J r : ℝ) : ℝ :=
  -4 * m / r ^ 3 + 6 * J / r ^ 4 - 24 * m * J / r ^ 5

theorem hasDerivAt_orbitV (m J r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (orbitV m J) (dOrbitV m J r) r := by
  have h := (((hasDerivAt_div_pow (2 * m) r hr 0).const_sub 1).add
    (hasDerivAt_div_pow J r hr 1)).sub (hasDerivAt_div_pow (2 * m * J) r hr 2)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · unfold dOrbitV; field_simp; norm_num; ring
  · simp only [orbitV, Pi.sub_apply, Pi.add_apply]; ring

theorem hasDerivAt_dOrbitV (m J r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (dOrbitV m J) (d2OrbitV m J r) r := by
  have h := ((hasDerivAt_div_pow (2 * m) r hr 1).sub (hasDerivAt_div_pow (2 * J) r hr 2)).add
    (hasDerivAt_div_pow (6 * m * J) r hr 3)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · unfold d2OrbitV; field_simp; norm_num; ring
  · simp only [dOrbitV, Pi.sub_apply, Pi.add_apply]

/-- Innermost stable circular orbit: the orbit is circular (V′ = 0) and marginally stable
    (V″ = 0) iff r = 6GM/c², three horizon radii, with J = 12m². -/
theorem isco (m J r : ℝ) (hm : 0 < m) (hr : 0 < r) :
    (dOrbitV m J r = 0 ∧ d2OrbitV m J r = 0) ↔ (r = 6 * m ∧ J = 12 * m ^ 2) := by
  have hr' := hr.ne'
  have e1 : dOrbitV m J r = 2 * (m * r ^ 2 - J * r + 3 * m * J) / r ^ 4 := by
    unfold dOrbitV; field_simp; ring
  have e2 : d2OrbitV m J r = 2 * (-2 * m * r ^ 2 + 3 * J * r - 12 * m * J) / r ^ 5 := by
    unfold d2OrbitV; field_simp; ring
  rw [e1, e2, div_eq_zero_iff, div_eq_zero_iff]
  simp only [pow_ne_zero _ hr', or_false]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : J * (r - 6 * m) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · subst h
      have : 0 < m * r ^ 2 := by positivity
      linarith
    · have hr6 : r = 6 * m := by linarith
      subst hr6
      refine ⟨rfl, ?_⟩
      have : m * (J - 12 * m ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hm.ne'
      · linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

/-- The Sun (1.989 × 10³⁰ kg) would be a black hole at about 2.95 km. -/
theorem sun_horizon : 2953 < 2 * SI.G * 1.989e30 / SI.c ^ 2 ∧
    2 * SI.G * 1.989e30 / SI.c ^ 2 < 2955 := by
  constructor <;> norm_num [SI]

/-- Escape speed from Earth (5.972 × 10²⁴ kg, 6371 km) is between 11.18 and 11.19 km/s. -/
theorem earth_escape : (11180 : ℝ) ^ 2 < 2 * SI.G * 5.972e24 / 6371000 ∧
    2 * SI.G * 5.972e24 / 6371000 < (11190 : ℝ) ^ 2 := by
  constructor <;> norm_num [SI]

end QTS

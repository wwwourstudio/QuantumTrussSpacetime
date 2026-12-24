/-
  QTS · LightAsLink
  One-way light convention, slow clock transport, twin paradox.
  Sections §41 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Gravity.LoadPaths

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §41 Light as a link: the one-way convention and the twin paradox

Only round trips of light are measured. Write the outbound leg as ε·(2d/c) and the return as
(1 − ε)·(2d/c). Every ε in (0, 1) gives the same round trip, so no experiment fixes ε
(Reichenbach). In coordinates t′ = t + κx/c (κ = 2ε − 1) light goes out at c/(1 + κ) and back at
c/(1 − κ); their harmonic mean is c. Carrying a clock slowly does not escape the convention:
in the limit of slow transport the carried clock lags coordinate time by exactly κ·d/c, which
undoes the convention, so slow transport agrees with light synchronisation for every ε.

A null member has zero interval (§11 `light_cone_invariant`), so light accumulates no proper
time between emission and absorption.

Twin paradox: a straight worldline between two events has more proper time than any path of
straight pieces between them. The travelling twin is younger; the trip is not symmetric because
only one path bends. -/

theorem round_trip_convention_free (ε d c : ℝ) :
    ε * (2 * d / c) + (1 - ε) * (2 * d / c) = 2 * d / c := by ring

/-- The interval in Reichenbach coordinates t′ = t + κx/c. -/
theorem reichenbach_interval (c κ dt dx : ℝ) (hc : c ≠ 0) :
    c ^ 2 * (dt - κ * dx / c) ^ 2 - dx ^ 2
      = c ^ 2 * dt ^ 2 - 2 * κ * c * dt * dx + (κ ^ 2 - 1) * dx ^ 2 := by
  field_simp; ring

/-- Outbound light x = ct reaches coordinate time t′ with c·t′ = (1 + κ)x. -/
theorem reichenbach_light_out (c κ t : ℝ) (hc : c ≠ 0) :
    c * (t + κ * (c * t) / c) = (1 + κ) * (c * t) := by field_simp

/-- Returning light x = −ct: c·t′ = (1 − κ)·(ct). -/
theorem reichenbach_light_back (c κ t : ℝ) (hc : c ≠ 0) :
    c * (t + κ * (-(c * t)) / c) = (1 - κ) * (c * t) := by field_simp; ring

/-- The two one-way speeds c/(1 + κ) and c/(1 − κ) have harmonic mean c. -/
theorem one_way_speeds_harmonic (c κ : ℝ) (hc : 0 < c) :
    2 / ((1 + κ) / c + (1 - κ) / c) = c := by
  field_simp; ring

/-- Slow clock transport (c = d = 1): the carried clock's lag (1 − √(g u))/u tends to κ as the
    coordinate speed u → 0, with g the Reichenbach interval per unit time². -/
theorem slow_transport_sync (κ : ℝ) :
    Tendsto (fun u : ℝ => (1 - Real.sqrt (1 - 2 * κ * u + (κ ^ 2 - 1) * u ^ 2)) / u)
      (𝓝[≠] 0) (𝓝 κ) := by
  have hg : HasDerivAt (fun u : ℝ => 1 - 2 * κ * u + (κ ^ 2 - 1) * u ^ 2) (-(2 * κ)) 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).const_mul (2 * κ)).const_sub 1).add
      (((hasDerivAt_id (0:ℝ)).pow 2).const_mul (κ ^ 2 - 1))
    convert h using 1
    · funext u; simp
    · simp
  have hs := hg.sqrt (by norm_num)
  have ht := hs.tendsto_slope_zero
  have : (-(2 * κ)) / (2 * Real.sqrt (1 - 2 * κ * 0 + (κ ^ 2 - 1) * 0 ^ 2)) = -κ := by
    simp; ring
  rw [this] at ht
  have hn := ht.neg
  rw [neg_neg] at hn
  refine hn.congr' (Eventually.of_forall fun u => ?_)
  simp only [zero_add, smul_eq_mul]
  simp
  ring

/-- Twin paradox: an out-and-back trip at speed v ≠ 0 (units c = 1) ages the traveller T√(1 − v²) < T. -/
theorem twin_paradox (T v : ℝ) (hT : 0 < T) (hv0 : 0 < v ^ 2) :
    T * Real.sqrt (1 - v ^ 2) < T := by
  have h : Real.sqrt (1 - v ^ 2) < 1 := (Real.sqrt_lt' one_pos).mpr (by nlinarith)
  exact mul_lt_of_lt_one_right hT h

/-- Straight is longest: any path of straight timelike pieces (dt_i ≥ 0) has proper time
    Σ √(dt_i² − dx_i²) at most the coordinate time Σ dt_i of the unaccelerated twin. -/
theorem straight_path_longest {n : ℕ} (dt dx : Fin n → ℝ) (h : ∀ i, 0 ≤ dt i) :
    ∑ i, Real.sqrt (dt i ^ 2 - dx i ^ 2) ≤ ∑ i, dt i := by
  refine Finset.sum_le_sum fun i _ => ?_
  calc Real.sqrt (dt i ^ 2 - dx i ^ 2) ≤ Real.sqrt (dt i ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dx i)])
    _ = dt i := Real.sqrt_sq (h i)

end QTS

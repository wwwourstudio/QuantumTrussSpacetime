/-
  QTS · Assumptions
  Every physical hypothesis as a named structure.
  Sections §43 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Cosmology.CollapseAndVacuum

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §43 Assumptions made explicit

Each physical assumption that a theorem uses as a hypothesis is bundled here as a named
structure, so that a theorem's type shows which assumption it rests on. The proofs reuse the
theorems above; nothing new is assumed.

Hypotheses this file does not prove:
* Schläfli's identity in 3D/4D (`Regge4.schlafli`) — a classical theorem, not yet in Mathlib;
  required only on admissible (nondegenerate) edge lengths.
* The quantum Regge Hamiltonian (`reggeMoveHamiltonian`, §29): the Regge action used as an
  energy, and the amplitudes T for moves between geometries. Both are modelling choices.
* The truss Poisson law (`QTSTruss.poisson`).
* The Regge–Newton bridge (`ReggeNewtonBridge`) — taken from weak-field GR.
* Morris–Thorne / Ford–Roman scaling (`ThroatBounds`), with O(1) factors explicit.
* The collapse member law (`EffectiveDensityModel`).
* A global time function (`CausalTruss`) — on a finite truss, equivalent to having no loops
  (`time_iff_acyclic`), so only acyclicity is assumed.
* The value of Λ (`lambda_hierarchy`, Planck 2018).
* The lapse in §37 — taken from GR.
* The Schwarzschild effective potentials (`photonV`, `orbitV`, §47) — taken from GR.
* How strut conductance grows with radius (`ShellTruss.w`, §46) — an input, not derived.
* Power-law and soft strut responses (`powerField`, `softField`, §49) — inputs, equivalent to
  MOND in the slope-4 case.
* Uniform background and linear gravity in the Jeans analysis (`jeansSq`, §50).
* Light deflection, Hawking evaporation and gravitational-wave loss rates (§51) — taken from GR.
* The debris growth law, pair risks, constant-density drag and the 40 J/g threshold (§52).
* ER = EPR itself (§53): a strut's weight is its entanglement, and horizon area counts entangled
  pairs. The first is how QTS is built, the second is the Bekenstein–Hawking area law.
* Stellar inputs (§54): the virial relation, black-body emission, constant opacity, degenerate
  electron pressure, and Schwarzschild's interior solution.
* Life elsewhere (§55): planets are independent with equal chance p, a search misses nothing, and
  civilisations are spread evenly over a disc.
* Thermal struts (§56): Unruh temperature, equipartition and Debye freezing. A candidate only; it
  is not part of QTS and fails the tests given there.
* Negative energy (§57): ½ħω per mode, fixed ends, the Ford–Roman inequality, and the parallel-plate
  Casimir density — standard quantum theory, not derived from the truss.
* Space travel (§58): special relativity, momentum conservation in the ship's frame, thrust 2P/c on
  a perfect sail, and exponentially growing speeds for the departure rule. The truss-drag results
  say which waves could keep pace with a ship, not how strongly it couples to them.
* Cosmic-ray test (§59): the stopping lengths rest on leading-order emission rates for a point
  particle, entered as formulas and not derived from the truss.
* Proton test (§60): constituents obey the wave rule along one strut direction; binding energy is
  neglected; the remodelling energy uses N equal parts of mass M/N, a rough model of a proton.
* Running the truss (§61): rules are local and time advances in equal ticks everywhere.
* Arrow of time (§62): the leak rule `heat`, with equal exchange both ways along each strut. It has a
  direction of time built in and is not derived from the wave rule.
* Short-range forces (§63): the leak m is an input, and the pion mass is measured.
* Three dimensions (§65): pull spreads evenly over a surface growing as r^(d−1); Newtonian orbits. -/

/-- A discrete causal structure with a strictly increasing global time function. -/
structure CausalTruss (V : Type*) where
  step : V → V → Prop
  time : V → ℝ
  time_strict_mono : ∀ x y, step x y → time x < time y

theorem CausalTruss.no_loop {V : Type*} (C : CausalTruss V) (x : V) :
    ¬ Relation.TransGen C.step x x :=
  no_closed_causal_loop C.step C.time C.time_strict_mono x

/-- On a finite truss the time function is not an extra assumption: any loop-free step
    relation has one (`time_of_acyclic`), built from predecessor counts. -/
noncomputable def CausalTruss.ofAcyclic {V : Type*} [Fintype V] (step : V → V → Prop)
    (h : ∀ x, ¬ Relation.TransGen step x x) : CausalTruss V where
  step := step
  time := Classical.choose (time_of_acyclic step h)
  time_strict_mono := Classical.choose_spec (time_of_acyclic step h)

/-- Morris–Thorne throat energy bounded by a Ford–Roman sampling bound, O(1) factors explicit. -/
structure ThroatBounds where
  r : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  r_pos : 0 < r
  α_pos : 0 < α
  β_pos : 0 < β
  γ_pos : 0 < γ
  energy_bound : α * K.c ^ 4 * r / K.G ≤ β * K.ħ / (γ * r / K.c)

theorem ThroatBounds.radius_sq_le (B : ThroatBounds K) : B.r ^ 2 ≤ B.β / (B.α * B.γ) * lp2 K :=
  dc1_general K B.r B.α B.β B.γ B.r_pos B.α_pos B.β_pos B.γ_pos B.energy_bound

/-- The collapse model of §42: H² = κ·ρ(1 − αx). -/
structure EffectiveDensityModel where
  κ : ℝ
  ρ : ℝ
  α : ℝ
  x : ℝ
  κ_pos : 0 < κ
  ρ_pos : 0 < ρ
  x_nonneg : 0 ≤ x

def EffectiveDensityModel.H2 (M : EffectiveDensityModel) : ℝ := M.κ * (M.ρ * (1 - M.α * M.x))

theorem EffectiveDensityModel.caps (M : EffectiveDensityModel) (h : 0 ≤ M.H2) : M.α * M.x ≤ 1 :=
  saturating_caps_density M.κ M.ρ M.α M.x M.κ_pos M.ρ_pos h

theorem EffectiveDensityModel.no_bounce (M : EffectiveDensityModel) (hα : M.α ≤ 0) : 0 < M.H2 :=
  no_saturation_no_bounce M.κ M.ρ M.α M.x M.κ_pos M.ρ_pos hα M.x_nonneg

/-- The Regge–Newton bridge as a named hypothesis on a truss. -/
structure ReggeNewtonBridge {V : Type*} [Fintype V] [DecidableEq V] (T : QTSTruss V) (c : ℝ) where
  curv : Finset V → ℝ
  bridge_law : ∀ A, curv A = 8 * π * T.G * T.mass A / c ^ 2

theorem ReggeNewtonBridge.flux_relation {V : Type*} [Fintype V] [DecidableEq V] {T : QTSTruss V}
    {c : ℝ} (B : ReggeNewtonBridge T c) (A : Finset V) :
    B.curv A = 2 * boundaryFlux T.w T.φ A / c ^ 2 :=
  T.regge_newton_bridge c B.curv B.bridge_law A

theorem ReggeNewtonBridge.closed_total_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : QTSTruss V} {c : ℝ} (B : ReggeNewtonBridge T c) : B.curv Finset.univ = 0 :=
  T.bridge_closed_total c B.curv B.bridge_law

end QTS

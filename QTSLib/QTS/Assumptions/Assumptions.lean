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

What the theorems rest on, in groups.

**1. Once assumed, now derived.**
* The truss Poisson law (`QTSTruss.poisson`), the wave rule with ticks, and the leaking field of §63
  all follow from one strut energy (§67). They remain hypotheses where earlier sections use them.
* A global time function (`CausalTruss`): on a finite truss it is equivalent to having no loops
  (`time_iff_acyclic`), so only acyclicity is assumed.
* Smooth time and motion along a strut in the radiation test (§59): `no_radiation_ticks` in §66
  holds for every stable tick and every direction.
* The lag factor χ = Σnᵢ⁴ − λ used in §66 is proved in §68, with an error bound.
* The double pull on light (the lapse in §37) follows in §69 from the assumptions listed there.
* The four assumptions of §69. Strut lengths of a braced cell are a symmetric tensor (§77).
  Relabelling has no effect exactly when energy sits only in misfit (§78). An energy exists because
  closed cycles give no free work (§79). One geometry for gravity follows from these (§80), and it
  is light's if the two share the same 45° members (§82).

**2. Known mathematics not yet in Mathlib.**
* Schläfli's identity in 3D (`Regge4.schlafli`, for models with edges as hinges), required only on
  admissible (nondegenerate) edge lengths. In 4D it is proved (§98).

**3. Taken from established physics, not derived from the truss.**
* The Regge–Newton bridge (`ReggeNewtonBridge`) from weak-field GR. It can always be met by choice of
  curvature (`bridge_exists`, §83), so its content is the meaning given to curvature. The lapse in §37; light deflection, Hawking
  evaporation and gravitational-wave loss rates (§51); Schwarzschild's interior solution (§54).
* Morris–Thorne / Ford–Roman scaling (`ThroatBounds`), with O(1) factors explicit.
* Uniform background and linear gravity in the Jeans analysis (`jeansSq`, §50).
* Stellar inputs (§54): the virial relation, black-body emission, constant opacity, degenerate
  electron pressure.
* Negative energy (§57): ½ħω per mode, fixed ends, the Ford–Roman inequality, and the parallel-plate
  Casimir density.
* Space travel (§58): special relativity, momentum conservation in the ship's frame, thrust 2P/c on
  a perfect sail, and exponentially growing speeds for the departure rule. The truss-drag results
  say which waves could keep pace with a ship, not how strongly it couples to them.
* Full gravity (§69, §98, §100): the nonlinear equations follow in Regge's form, with and without time in the blocks,
  from stationary action. §102 proves two steps towards that from adding up histories; the step itself is assumed. §101 and §104
  get Einstein's full equations from short struts point by point, in a freely falling frame. Friedmann's equations, the
  horizon and the orbit potentials (§12, §17, §47) then follow from Einstein's (§107). That whole solutions converge to
  Einstein's is the conclusion of published studies, not proved here.
* Bell test (§72): switch settings are independent of the truss's starting state.
* Three dimensions (§65): pull spreads evenly over a surface growing as r^(d−1); Newtonian orbits.

**4. Measured, not predicted.**
* G, ħ, c and particle masses, and the value of Λ (`lambda_hierarchy`, Planck 2018). §70 proves that
  the present rules cannot fix G, mass ratios or a constant vacuum energy.

**5. QTS's own hypotheses.** No proof can settle these; only observation can.
* Space is a truss, here a cubic one, with a preferred frame and time advancing in equal ticks, and
  its rules are local (§61).
* Struts store energy quadratically, the action is stationary, and mass loads the truss with
  strength 4πG (§67).
* Gravity (§69, §77–§81): the truss is braced by diagonals into triangles, each cell is flat inside,
  energy is stored only where members do not fit, slow closed cycles give no net work, and
  gravity and light share the same 45° members, in every direction. The last can be tested: it
  predicts equal speeds, which GW170817 confirms to about 10⁻¹⁵.
* Electromagnetism (§84): each strut carries one number, and the field equation is the simplest one
  that gauge changes leave alone. The strength of charge is not predicted.
* Matter as the source of gravity (§85): gravity couples to the energy and momentum of the wave and to
  nothing else. The strength is not predicted.
* Gravity acting on matter (§86): matter runs its rule on the stretched struts, to first order, and wide
  packets follow the ray rule. That both directions come from one energy is proved only for masses at
  rest (§88).
* Wells of any shape (§87–§89): the weak-field rule of §9b, one mass at rest, and a potential that is zero
  at the edge of the region.
* The hidden symmetry (§91): nodes with whole-number coordinates, one tick per strut length of light
  travel.
* Fading struts (§92): a linear rule with weights fixed in advance, on the nodes of §91.
* The price of negative energy (§93): expectation values as averages over positions, and the estimate
  c⁴r/G of §6 for a wormhole.
* Time (§94): the interval t² − x² of §11, observers slower than light, and tick struts shortened in a well as in
  §86. That there are ticks at all is put in, not derived.
* Time travel (§95): special relativity for messages and travellers. For loops, finitely many states and one rule
  for the trip round. Loops in time are not claimed to exist.
* Minds (§96): a mind is described by finitely many states and a rule, and its signals have a top speed. Whether
  that is all there is to a mind is not decided.
* Coupled sources (§97): the linear gravity rule and matter source of §85. Whether a correction that restores the
  balance exists is not decided, and the interaction c·h·q² is only a prototype.
* Crystal stars (§90): nuclei on a ring, tunnelling at a fixed decay length, freezing near Γ = 175, and
  measured densities and temperatures. This is ordinary physics and does not use the truss.
* Everything obeys the same wave rule, matter and the parts of a proton included (§3, §59, §60,
  §66).
* A strut's weight is its entanglement, and horizon area counts entangled pairs (§53). The first is
  how QTS is built, the second is the Bekenstein–Hawking area law.
* The quantum Regge Hamiltonian (`reggeMoveHamiltonian`, §29): the Regge action used as an energy,
  and the amplitudes T for moves between geometries.
* The collapse member law (`EffectiveDensityModel`).
* How strut conductance grows with radius (`ShellTruss.w`, §46), and the power-law and soft strut
  responses (`powerField`, `softField`, §49), equivalent to MOND in the slope-4 case.
* Thermal struts (§56): Unruh temperature, equipartition and Debye freezing. A candidate only; it
  is not part of QTS and fails the tests given there.

**6. Simplified models.**
* The debris growth law, pair risks, constant-density drag and the 40 J/g threshold (§52).
* Life elsewhere (§55): planets are independent with equal chance p, a search misses nothing, and
  civilisations are spread evenly over a disc.
* Cosmic rays (§59, §66): stopping lengths rest on leading-order emission rates for a point
  particle, entered as formulas.
* Proton test (§60, §66): a proton is N equal parts of mass M/N moving along a strut, with binding
  energy neglected. Off the strut, §66 uses the leading lag factor χ; §68 bounds the error for
  light, but the error is not carried through the proton energies.
* Extra species (§74): matter rules of the form Σ γᵢ fᵢ(θᵢ), one function per axis.
* Everyday effects (§76): one dimension, smooth time and the mean-field rule for a stiffened strut.
* Arrow of time (§62): the leak rule `heat`, with equal exchange both ways along each strut. It has a
  direction of time built in and is not derived from the wave rule.
* Short-range forces (§63): the leak m is an input, fixed by the measured pion mass. -/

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

/-
  QTS · One tetrahedron of light
  Exact U(1) flux coordinates and the least energy of one tetrahedral cell.
  Section §99 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.FullGravity

open Real Filter Topology

namespace QTS

/-! ## §99 One tetrahedron of light

A U(1) field, the kind light is made of, on the six struts of one tetrahedron. Each strut carries a whole number of
units of electric flux, and as much flows into each corner as out.

Three whole numbers describe every such field, and the energy is never less than half the coupling times their squares.
This is one cell with finitely many states in play. It claims nothing about a mass gap in infinite space. -/

namespace TetrahedralU1Cell

/-- Three independent integer cycle-flux coordinates on the tetrahedral cell. -/
abbrev Flux := ℤ × ℤ × ℤ

/--
Oriented link electric fields on edges 01, 02, 03, 12, 13, 23.
The orientation is from the smaller endpoint to the larger endpoint.
-/
def linkFlux (n : Flux) : Fin 6 → ℤ := fun e =>
  if e = 0 then n.1 + n.2.1
  else if e = 1 then -n.1 + n.2.2
  else if e = 2 then -n.2.1 - n.2.2
  else if e = 3 then n.1
  else if e = 4 then n.2.1
  else n.2.2

/-- Signed incidence sum (outgoing minus incoming) at each tetrahedral vertex. -/
def vertexDivergence (F : Fin 6 → ℤ) : Fin 4 → ℤ := fun v =>
  if v = 0 then F 0 + F 1 + F 2
  else if v = 1 then -F 0 + F 3 + F 4
  else if v = 2 then -F 1 - F 3 + F 5
  else -F 2 - F 4 - F 5

/-- The three-coordinate parametrization automatically satisfies Gauss's law. -/
theorem linkFlux_satisfies_gauss (n : Flux) (v : Fin 4) :
    vertexDivergence (linkFlux n) v = 0 := by
  fin_cases v <;> simp [vertexDivergence, linkFlux]
  ring

/--
Conversely, a divergence-free integer link field is uniquely determined by
its values on edges 12, 13, and 23.
-/
theorem cycle_coordinates_complete (F : Fin 6 → ℤ)
    (h0 : vertexDivergence F 0 = 0)
    (h1 : vertexDivergence F 1 = 0)
    (h2 : vertexDivergence F 2 = 0) :
    F = linkFlux (F 3, F 4, F 5) := by
  have h0' : F 0 + F 1 + F 2 = 0 := by
    simpa [vertexDivergence] using h0
  have h1' : -F 0 + F 3 + F 4 = 0 := by
    simpa [vertexDivergence] using h1
  have h2' : -F 1 - F 3 + F 5 = 0 := by
    simpa [vertexDivergence] using h2
  have h01 : F 0 = F 3 + F 4 := by omega
  have h02 : F 1 = -F 3 + F 5 := by omega
  have h03 : F 2 = -F 4 - F 5 := by omega
  ext e
  fin_cases e <;> simp [linkFlux, h01, h02, h03]

/-- The four oriented triangular face-boundary shifts in cycle coordinates. -/
def plaquetteShift (p : Fin 4) : Flux :=
  if p = 0 then (1, 0, 0)
  else if p = 1 then (0, 1, 0)
  else if p = 2 then (0, 0, 1)
  else (1, -1, 1)

/-- The four face loops have one oriented boundary relation. -/
theorem fourth_plaquette_relation :
    plaquetteShift 3 = plaquetteShift 0 - plaquetteShift 1 + plaquetteShift 2 := by
  norm_num [plaquetteShift]

/-- Sum of the six squared link electric fields. -/
def kineticQuadratic (n : Flux) : ℤ :=
  (n.1 + n.2.1) ^ 2
    + (-n.1 + n.2.2) ^ 2
    + (-n.2.1 - n.2.2) ^ 2
    + n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2

/-- Expanded polynomial for the six-link electric energy. -/
def kineticExpanded (n : Flux) : ℤ :=
  3 * n.1 ^ 2 + 3 * n.2.1 ^ 2 + 3 * n.2.2 ^ 2
    + 2 * n.1 * n.2.1 - 2 * n.1 * n.2.2 + 2 * n.2.1 * n.2.2

/-- The exact expansion of the six-link kinetic energy. -/
theorem kinetic_expansion (n : Flux) :
    kineticQuadratic n = kineticExpanded n := by
  simp [kineticQuadratic, kineticExpanded]
  ring

/-- The squared norm of the three independent cycle coordinates. -/
def coordinateNormSq (n : Flux) : ℤ :=
  n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2

/--
Sum-of-squares decomposition of the kinetic energy. This is the key
geometry-to-coercivity identity for the tetrahedral cell.
-/
def coerciveQuadratic (n : Flux) : ℤ :=
  coordinateNormSq n
    + (n.1 + n.2.1) ^ 2
    + (n.2.1 + n.2.2) ^ 2
    + (n.2.2 - n.1) ^ 2

/-- The six squared link fields are the coordinate norm plus three squares. -/
theorem kinetic_coercive_identity (n : Flux) :
    kineticQuadratic n = coerciveQuadratic n := by
  simp [kineticQuadratic, coerciveQuadratic, coordinateNormSq]
  ring

/-- The six-link energy controls the squared norm of the three cycle coordinates. -/
theorem kinetic_ge_coordinate_norm (n : Flux) :
    coordinateNormSq n ≤ kineticQuadratic n := by
  rw [kinetic_coercive_identity]
  simp only [coerciveQuadratic]
  unfold coordinateNormSq
  nlinarith [sq_nonneg (n.1 + n.2.1),
    sq_nonneg (n.2.1 + n.2.2), sq_nonneg (n.2.2 - n.1)]

/-- A finite-support gauge-invariant flux wavefunction. -/
abbrev GaugeState := Flux →₀ ℂ

/-- Finite set containing every base point where a plaquette difference can be nonzero. -/
def magneticSupport (ψ : GaugeState) (b : Flux) : Finset Flux :=
  ψ.support ∪ ψ.support.image (fun m : Flux => m - b)

/--
Finite-support form of the plaquette difference energy:
sum_n |ψ(n+b)-ψ(n)|². The support union includes both endpoints
of every potentially nonzero difference.
-/
noncomputable def magneticDifferenceEnergy (ψ : GaugeState) (b : Flux) : ℝ :=
  (magneticSupport ψ b).sum (fun n => ‖ψ (n + b) - ψ n‖ ^ 2)

/-- Every plaquette difference form is positive semidefinite. -/
theorem magneticDifferenceEnergy_nonneg (ψ : GaugeState) (b : Flux) :
    0 ≤ magneticDifferenceEnergy ψ b := by
  unfold magneticDifferenceEnergy
  exact Finset.sum_nonneg (fun n hn => sq_nonneg _)

/-- Sum of the four plaquette magnetic forms, with coupling β/2. -/
noncomputable def magneticEnergy (β : ℝ) (ψ : GaugeState) : ℝ :=
  (β / 2) * ∑ p : Fin 4, magneticDifferenceEnergy ψ (plaquetteShift p)

/-- The total magnetic contribution is nonnegative for β ≥ 0. -/
theorem magneticEnergy_nonneg (β : ℝ) (hβ : 0 ≤ β) (ψ : GaugeState) :
    0 ≤ magneticEnergy β ψ := by
  unfold magneticEnergy
  apply mul_nonneg
  · exact div_nonneg hβ (by norm_num)
  · exact Finset.sum_nonneg (fun p hp =>
      magneticDifferenceEnergy_nonneg ψ (plaquetteShift p))

/-- Electric second moment of a finite-support physical state. -/
noncomputable def fluxMoment (ψ : GaugeState) : ℝ :=
  ψ.support.sum (fun n => (coordinateNormSq n : ℝ) * ‖ψ n‖ ^ 2)

/-- Electric kinetic quadratic form, with coupling g². -/
noncomputable def kineticEnergy (g2 : ℝ) (ψ : GaugeState) : ℝ :=
  (g2 / 2) *
    ψ.support.sum (fun n => (kineticQuadratic n : ℝ) * ‖ψ n‖ ^ 2)

/-- Kinetic energy dominates the squared cycle-flux moment. -/
theorem kineticEnergy_ge_fluxMoment (g2 : ℝ) (hg2 : 0 ≤ g2)
    (ψ : GaugeState) :
    (g2 / 2) * fluxMoment ψ ≤ kineticEnergy g2 ψ := by
  unfold fluxMoment kineticEnergy
  have hsum :
      ψ.support.sum (fun n => (coordinateNormSq n : ℝ) * ‖ψ n‖ ^ 2)
        ≤ ψ.support.sum (fun n => (kineticQuadratic n : ℝ) * ‖ψ n‖ ^ 2) := by
    apply Finset.sum_le_sum
    intro n hn
    have hq := kinetic_ge_coordinate_norm n
    have hqR : (coordinateNormSq n : ℝ) ≤ (kineticQuadratic n : ℝ) := by
      exact_mod_cast hq
    exact mul_le_mul_of_nonneg_right hqR (sq_nonneg (‖ψ n‖))
  exact mul_le_mul_of_nonneg_left hsum (div_nonneg hg2 (by norm_num))

/-- Combined electric plus magnetic quadratic form on the tetrahedral cell. -/
noncomputable def cellQuadraticForm (g2 β : ℝ) (ψ : GaugeState) : ℝ :=
  kineticEnergy g2 ψ + magneticEnergy β ψ

/--
Finite-cell coercivity: the combined form controls the electric flux moment.
This follows from the six-link sum-of-squares identity and positivity of
the plaquette difference forms; no spectral-gap constant is assumed.
-/
theorem cell_quadratic_form_coercive (g2 β : ℝ)
    (hg2 : 0 ≤ g2) (hβ : 0 ≤ β) (ψ : GaugeState) :
    (g2 / 2) * fluxMoment ψ ≤ cellQuadraticForm g2 β ψ := by
  have hk := kineticEnergy_ge_fluxMoment g2 hg2 ψ
  have hm := magneticEnergy_nonneg β hβ ψ
  unfold cellQuadraticForm
  linarith

/-- Squared norm of a finite-support state. -/
noncomputable def stateNormSq (ψ : GaugeState) : ℝ :=
  ψ.support.sum (fun n => ‖ψ n‖ ^ 2)

/-- Rayleigh quotient of the finite-support quadratic form. -/
noncomputable def rayleighQuotient (g2 β : ℝ) (ψ : GaugeState) : ℝ :=
  cellQuadraticForm g2 β ψ / stateNormSq ψ

/-- For a normalized state, the Rayleigh quotient equals its quadratic form. -/
theorem rayleigh_quotient_of_normalized (g2 β : ℝ) (ψ : GaugeState)
    (hnorm : stateNormSq ψ = 1) :
    rayleighQuotient g2 β ψ = cellQuadraticForm g2 β ψ := by
  simp [rayleighQuotient, hnorm]

end TetrahedralU1Cell

end QTS

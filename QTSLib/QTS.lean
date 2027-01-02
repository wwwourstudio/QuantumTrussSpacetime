/-
  Quantum Truss Spacetime (QTS) in Lean 4 — the library, one module per topic

  The idea. Space is a truss: nodes joined by struts, braced by diagonals into triangles. Time moves
  in ticks. A member that covers as much time as distance stands at 45° and carries light.

  What follows, from the bottom up.
    Strut lengths are a tensor        braced cells fix exactly one (§77)
    Moving nodes costs nothing        when energy sits only where members do not fit (§78)
    There is an energy                when closed cycles give no free work (§79)
    Gravity has one geometry          forced by the three lines above (§80)
    It is the geometry of light       when both use the same 45° members (§82)
    Einstein's linear equations       follow, and Newton's law solves them (§69)
    Energy and momentum of matter     are conserved exactly, and are what gravity answers to (§85)
    Matter on stretched struts        falls, whatever its mass, and light twice as much (§86)
    Escaping a mass                   is possible on any shape holding a corner of 3D space (§89)
    Nodes                             have no frame of rest; finitely many struts pick one (§91)
    Masses at rest                    pull each other equally, whatever the shape (§88)
    Electric and magnetic fields      obey Maxwell's equations on the struts (§84)
    One strut energy                  gives Poisson's law and the wave rule (§67)

  What does not follow. The full, nonlinear equations of general relativity are not proved here. The
  present rules cannot fix G, the particle masses or dark energy (§70). Whether space is a truss is
  for observation to decide (§71).

  How to read it. Physics enters only as explicit hypotheses or structure fields, listed in §43.
  Every theorem is proved from them, with no `sorry` and no added axioms. Lean checks the
  reasoning, not that the assumptions describe nature. One classical theorem not yet in Mathlib
  (Schläfli's identity) is a field of `Regge4`.

  This file needs the rest of the library, so it does not run in the Lean web editor. For that, use
  the single file `QTS.lean` in the top folder.

  Contents
  §1  Units and the Planck bridge   — ℓ_p² = ħG/c³, where geometry (G) meets quantum (ħ)
  §2  Regge geometry                — 2D Gauss–Bonnet; 3D N = 5 frustration; 4-simplex: N = 5 overshoots
  §3  Truss waves and light         — lattice dispersion, Planck cutoff, light sees smooth 3D
  §4  Explicit integration          — Verlet energy invariant and CFL stability
  §6  DC-1 throat bound             — Morris–Thorne + Ford–Roman ⇒ r ≤ ℓ_p
  §7  ULS-2 snap-through            — r_c = 2r₀/3, k_c = 27A/(4r₀³)
  §8  C-4 RG flow                   — Lorentz violation is irrelevant in the IR
  §9  Strut entanglement            — cut entropy: complement symmetry, subadditivity
  §9b Gravity                       — Gauss's law, inverse-square; flux and mass ≤ entanglement bounds
  §10 Quantum time budget           — Margolus–Levitin kills Zeno supertasks
  §11 Special relativity            — boosts preserve the interval, rapidities add, v ≤ c
  §12 Black holes                   — horizon r_s = 2GM/c², S = A/4ℓ_p², T = ħc³/(8πGM)
  §13 Closed truss                  — Poisson forces mass = compaction excess (total zero)
  §14 Orbits                        — Kepler's third law from truss gravity
  §15 Quantum gauge sector          — U(1) Kogut–Susskind: gauge invariance, energy ≤ Φ² (quadratic at small Φ), EPR log d
  §16 Causality                     — strict time function ⇔ no closed loops (finite truss)
  §17 Cosmology                     — Friedmann eras, acceleration iff w < −1/3, de Sitter
  §18 Regge dynamics (3+1D)         — ∂S/∂ℓ_k = Σ_h ∂A_h/∂ℓ_k δ_h; flat solves; = −8πG T_k (Schläfli: §98)
  §19 Matter                        — lattice Dirac: Clifford algebra, on-shell, doublers, Wilson, gauge hopping
  §20 Quantum states                — density matrices, Hermitian observables, no-signaling, no-cloning
  §21 Corrected QTS claims          — τ < 0 throats, exotic struts (T > μc²), RG +b, Hermitian Ĥ
  §22 Planck triangles              — A_h = n_h ℓ_p²: S/ħ = Σ nδ/8π, Hermitian area, gap ℓ_p²
  §23 Quantum struts                — strut qubits: N̂² = N̂, X̂ flips, Hermitian creation Hamiltonian
  §24 Stars                         — hydrostatic equilibrium, P_c = 3GM²/(8πR⁴)
  §25 Quantum truss                 — one Hermitian H for geometry+gauge+matter; energy conserved; 2^E states
  §26 Schrödinger dynamics          — U(t) = exp(−iHt) unitary, commutes with H: probability and energy conserved
  §27 Consistency                   — models: SI constants, tetrahedron (total curvature 4π), curved Regge, Dirac solution
  §28 One truss                     — QTSTruss: gravity+entanglement+mass on one object; Regge–Newton bridge
  §29 Quantum Regge                 — H = Regge action (diagonal) + moves T; frozen without T, evolves with it
  §30 Schläfli in 2D                — proved from Euclid's angle sum
  §31 3+1D matter, SU(N)            — 4D Dirac on shell; non-abelian Wilson loops gauge invariant
  §32 Calibration                   — ℓ_p² ∈ (2.61, 2.62)·10⁻⁷⁰ m² from CODATA; s and κ fixed
  §33 Yang–Mills                    — Re tr U ≤ N (action bounded), Metropolis detailed balance
  §34 Dynamical geometry            — geometries mix iff g ≠ 0; interacting strut pairs
  §35 Matter & Higgs                — transport around a hinge rotates by δ; spinors −1; Higgs mass² = 8λv²
  §36 Lorentzian hinges & waves     — boost holonomy, flat iff Σ η = 0; wave energy conserved; positive under spectral CFL without drift
  §37 Light bending                 — GR's isotropic optical index; the lapse term doubles deflection
  §38 Calibration                   — ρ_Λ/ρ_P = Λℓ_p²/8π ∈ (10⁻¹²⁴, 10⁻¹²²); DC-1 with O(1) factors
  §39 Entanglement & models         — maximally entangled state has reduced state 1/d; every potential is a truss
  §40 Load paths                    — uncoupled nodes carry no far-field; member coupling does;
                                      orientation scatter cancels anisotropy; averaging halves roughness
  §41 Light as a link               — round trip fixes c, one-way speed is a convention; slow clock
                                      transport agrees with light sync; twin paradox; straight is longest
  §42 Collapse and vacuum counting  — saturating members cap density, none ⇒ no bounce; √N/N = 10⁻¹²²
  §43 Assumptions made explicit     — causal truss, throat bounds, collapse model, Regge–Newton bridge
  §44 The quantum truss             — one Hermitian model for geometry, gauge and matter; unitary,
                                      probability- and energy-conserving; geometry evolves under moves T
  §45 Field energy                  — gravity binds; no vacuum traps; M(A)² ≤ S(A)|W|/(2πG), sharp
  §46 Shells                        — inverse-square from struts; flat rotation curves iff w ∝ r
  §47 Orbits and holes              — escape, tides, Roche, photon sphere 3m, ISCO 6m
  §48 Nested cuts and escape        — Σ M²/S ≤ |W|/(2πG); escape iff Σ 1/w converges
  §49 Galaxies as a test            — linear struts fail Tully–Fisher; slope = 2 × entropy exponent
  §50 Limits set by the spacing     — density above which every mode collapses; light timing
  §51 Lensing, evaporation, inspiral — Einstein ring; M³ and r⁴ laws
  §52 Clearing space junk           — removal ≥ 2√(βL) − 1/τ; target choice; Δv; drag
  §53 ER = EPR                      — connected iff entangled; bridge = log d; throat; Bell 2√2
  §54 Stars                         — P_c ≥ GM²/(8πR⁴); Eddington; L ∝ M³; Chandrasekhar
  §55 Are we alone?                 — (1 − p)^n; uncertainty favours alone; silence; contact
  §56 Strut response                — rules give flux ∝ g; frozen 1D struts give g², but fail tests
  §57 Negative energy               — Casimir effect summed exactly on a truss; its limits
  §58 Space travel                  — relativistic rocket; ship time; fuel; drag from the truss
  §59 Cosmic-ray test               — one rule for all forbids radiation; it fixes r² = 1 for matter
  §60 Proton test                   — protons survive; remodelling energy; GZK effect switched off
  §61 Running the truss             — programs, checked; speed limit from locality; ticks cannot remove lag
  §62 The arrow of time             — waves run backwards, heat does not; second law on any truss
  §63 Short-range forces            — a leak gives exponential decay and rest mass; solver error bound
  §64 Time-loop checker             — decides if a network has loops; dates its events
  §65 Why three dimensions?         — stable orbits and escape together iff d = 3
  §66 Cosmic rays with ticks        — §59, §60 for every stable tick; direction; nuclei; neutral pions
  §67 One principle                 — wave rule, Poisson and leak all from one strut energy
  §68 The lag of light              — χ = Σnᵢ⁴ − λ proved with an error bound, any strut pattern
  §69 Weak gravity                  — relabelling and an energy force Einstein's linear equations
  §70 Free constants                — G, mass ratios and vacuum energy cannot follow from the rules
  §71 Can it be tested?             — a strut length can be refuted; the idea alone cannot
  §72 Bell test                     — a truss of definite states with local rules stays at or below 2
  §73 Strut patterns                — which pattern slows light equally in every direction
  §74 Extra species                 — at least eight on a cubic truss, for matter built axis by axis
  §75 Uneven struts                 — reflection from one odd node; momentum conserved iff struts equal
  §76 Everyday effects              — zero-point jitter does not shrink with the struts
  §77 Lengths are a tensor          — strut lengths of a braced cell fix exactly one symmetric tensor
  §78 Why relabelling               — same as energy only in misfit; for energy rules, same as conservation
  §79 Why an energy                 — no free work round a closed cycle
  §80 One geometry                  — any such rule has one 4×4 geometry; a cube leaves one gravity speed
  §81 Size and crystals             — distance measures speeds but does not equalise them
  §82 The 45° members               — shared by gravity and light, they give gravity the speed of light
  §83 Do such rules exist?          — one for every geometry, and examples for earlier structures
  §84 Electromagnetism              — Maxwell's equations, conserved charge, light as a wave of the field
  §85 Matter makes gravity          — energy and momentum conserved on the truss, and what gravity answers to
  §86 Matter falls                  — the push of gravity, falling, and light falling twice as much
  §87 The wanderer                  — a well's depth is a random walker's chance of getting lost
  §88 Laws for any shape            — gravity as a chance, action = reaction, entanglement and wells
  §89 Three dimensions              — one corner of 3D space lets you escape; flat space never does
  §90 Crystal stars                 — which stars are lattices, and why crystals fuse least
  §91 The hidden symmetry           — nodes have no frame of rest; finitely many struts must pick one
  §92 Fading struts                 — struts that fade with distance pick a frame too
  §93 The price of negative energy  — how low it can go, who pays, and what entanglement changes
  §94 Time                          — clocks, before and after, a beginning, and the arrow
  §95 Time travel                   — the future, messages to the past, and what a loop in time demands
  §96 Minds and memory              — how wide a moment is, what memory costs, and what no mind can know
  §97 Coupled sources               — what any correction to the matter source must cancel
  §98 Full gravity                  — Schläfli's identity in 4D; the nonlinear (Regge) equations; light decides
  §99 One tetrahedron of light      — whole-number flux on six struts, and a lower bound on its energy
  §100 Gravity with a direction of time— the full equations on blocks that contain time
  §101 The smooth limit             — short struts give Einstein's equations, point by point
  §102 Towards stationary action    — two steps from adding up histories
  §103 Light, air and cosmic rays   — lagging light finds it harder to turn into matter
  §104 Falling frames exist         — gravity vanishes at any point for whoever falls with it
  §105 Flat space closes up         — blocks round a flat triangle leave nothing missing
  §106 Gravity near a flat truss    — Regge's equations close to flat, down to ten numbers
  §107 Black holes and the expanding universe— from Einstein's equations
  §108 Stationary histories win     — averages settle on the stationary one
  §109 Why extra species must appear— massless particles come in pairs of opposite hand
  §110 Red and blue shift           — motion, gravity and stretching, from one definition
  §111 Edge computing on a truss     — limits of devices that only talk to neighbours
  §112 Light keeps its direction of swing — a prediction to compare with the oldest light
  §113 Six bodies pulling on each other — one future, kept momentum, one exact dance

  Scope. Every theorem is proved from its stated hypotheses. Physical content enters only as
  hypotheses or structure fields (listed in §43). Numerical and observational results are not
  claims of this file; they are recorded separately with their provenance.

  Vocabulary. Engineering names for QTS's proposed mechanisms; a name is not a claim:
    lattice / truss          — the substrate: nodes joined by members (struts)
    member, strut            — a load-carrying link between two nodes
    null member              — a 45° spacetime member; it carries light (zero interval)
    prestress                — built-in member tension (physics: "dark energy", Λ)
    misfit / deficit angle   — geometric strain where members cannot close flat (curvature)
    node settlement          — nodes sinking under load; light follows the settled geometry (gravity)
    shared state across a cut — correlated members spanning a section (entanglement;
                                 not "spooky action": no signal crosses, §20 no_signaling)
    long tie                 — a member joining distant nodes (ER=EPR "wormhole")
    unaccounted mass         — load the visible members do not explain (physics: "dark matter")
    collapsed zone           — region inside a horizon (black hole)
-/
import QTS.Foundations.Units
import QTS.Geometry.ReggeGeometry
import QTS.Waves.LatticeWaves
import QTS.Throats.ThroatsAndStability
import QTS.Entanglement.CutEntropy
import QTS.Gravity.TrussGravity
import QTS.Quantum.QuantumTimeBudget
import QTS.Relativity.SpecialRelativity
import QTS.Gravity.BlackHoles
import QTS.Gravity.ClosedTrussAndOrbits
import QTS.Gauge.U1Gauge
import QTS.Relativity.Causality
import QTS.Cosmology.Friedmann
import QTS.Geometry.ReggeDynamics
import QTS.Matter.Dirac2D
import QTS.Quantum.QuantumStates
import QTS.Corrections.CorrectedClaims
import QTS.Quantum.PlanckTriangles
import QTS.Quantum.QuantumStruts
import QTS.Gravity.Stars
import QTS.Quantum.QuantumTruss
import QTS.Quantum.Schrodinger
import QTS.Models.Consistency
import QTS.Gravity.OneTruss
import QTS.Quantum.QuantumRegge
import QTS.Geometry.Schlafli2D
import QTS.Matter.Dirac4DAndSUN
import QTS.Calibration.PlanckCalibration
import QTS.Gauge.YangMills
import QTS.Quantum.DynamicalGeometry
import QTS.Matter.CurvatureAndHiggs
import QTS.Relativity.LorentzianHingesAndWaves
import QTS.Relativity.LightBending
import QTS.Calibration.LambdaAndThroats
import QTS.Entanglement.EntanglementModels
import QTS.Gravity.LoadPaths
import QTS.Relativity.LightAsLink
import QTS.Cosmology.CollapseAndVacuum
import QTS.Assumptions.Assumptions
import QTS.Quantum.QuantumTrussModel
import QTS.Space.FieldEnergy
import QTS.Space.ShellTruss
import QTS.Space.OrbitsAndHoles
import QTS.Space.Escape
import QTS.Space.GalaxyTest
import QTS.Space.LatticeLimits
import QTS.Space.RadiationAndLensing
import QTS.Space.DebrisRemoval
import QTS.Space.EREPR
import QTS.Space.Stars
import QTS.Space.AreWeAlone
import QTS.Space.StrutResponse
import QTS.Space.NegativeEnergy
import QTS.Space.SpaceTravel
import QTS.Space.CosmicRayTest
import QTS.Space.ProtonTest
import QTS.Algorithms.SpeedLimit
import QTS.Algorithms.ArrowOfTime
import QTS.Algorithms.ShortRange
import QTS.Algorithms.CausalityChecker
import QTS.Algorithms.WhyThree
import QTS.Algorithms.TicksAndCosmicRays
import QTS.Algorithms.OnePrinciple
import QTS.Targets.LagOfLight
import QTS.Targets.LinearGravity
import QTS.Targets.FreeConstants
import QTS.Targets.Testability
import QTS.Targets.BellTest
import QTS.Targets.StrutPatterns
import QTS.Targets.SpeciesDoubling
import QTS.Targets.RoughTruss
import QTS.Targets.EverydayEffects
import QTS.Origins.LengthsToTensor
import QTS.Origins.WhyRelabelling
import QTS.Origins.WhyEnergy
import QTS.Origins.OneGeometry
import QTS.Origins.SizeOfUniverse
import QTS.Origins.LightStruts
import QTS.Origins.EveryGeometry
import QTS.Origins.Electromagnetism
import QTS.Origins.MatterGravity
import QTS.Origins.Falling
import QTS.Origins.Wanderer
import QTS.Origins.AnyShape
import QTS.Origins.ThreeDimensions
import QTS.Origins.Stars
import QTS.Origins.HiddenSymmetry
import QTS.Origins.FadingStruts
import QTS.Origins.PriceOfNegativeEnergy
import QTS.Origins.Time
import QTS.Origins.TimeTravel
import QTS.Origins.Minds
import QTS.Origins.CoupledAction
import QTS.Origins.FullGravity
import QTS.Origins.TetrahedralU1Cell
import QTS.Origins.SpacetimeGravity
import QTS.Origins.SmoothLimit
import QTS.Origins.Histories
import QTS.Origins.HeavyPairs
import QTS.Origins.FallingFrames
import QTS.Origins.FlatSpace
import QTS.Origins.NearFlat
import QTS.Origins.HolesAndCosmos
import QTS.Origins.StationaryCounts
import QTS.Origins.HandsCancel
import QTS.Origins.Shifts
import QTS.Origins.EdgeComputing
import QTS.Origins.StraightLight
import QTS.Origins.SixBodies

open Real Filter Topology

namespace QTS

/-! ## Axiom audit -/

#print axioms planck_bridge
#print axioms FlatTriangulation.gauss_bonnet
#print axioms tet_frustration
#print axioms light_near_continuum
#print axioms verlet_stable
#print axioms dc1_throat_bound
#print axioms snap_through
#print axioms rg_solution
#print axioms rg_irrelevant
#print axioms cut_subadditive
#print axioms gauss_law
#print axioms inverse_square
#print axioms zeno_unbounded_energy
#print axioms boost_preserves_interval
#print axioms boost_compose_time
#print axioms group_velocity_le_c
#print axioms horizon_radius
#print axioms bhEntropy_area_law
#print axioms hawking_temperature
#print axioms closed_truss_neutral
#print axioms compaction_excess_neutral
#print axioms kepler_third
#print axioms holonomy_gauge_invariant
#print axioms ks_energy_bounds
#print axioms epr_strut_entropy
#print axioms no_closed_causal_loop
#print axioms powerlaw_hubble
#print axioms friedmann_powerlaw
#print axioms expansion_exponent
#print axioms deceleration
#print axioms deSitter
#print axioms regge_eom
#print axioms regge_flat_stationary
#print axioms regge_einstein
#print axioms simplex4_five_neg
#print axioms flux_le_entropy
#print axioms negative_tension_no_modes
#print axioms acceleration_needs_positive_tension
#print axioms rg_wrong_sign_grows
#print axioms chirp_frequency
#print axioms naive_hamiltonian_not_hermitian
#print axioms strut_negative_energy_iff
#print axioms strut_network_acceleration
#print axioms mass_le_entropy
#print axioms planck_triangle_action
#print axioms area_gap
#print axioms areaOp_eigen
#print axioms path_integral_bounded
#print axioms strutN_projector
#print axioms strut_flip
#print axioms strut_hamiltonian_hermitian
#print axioms uniform_star
#print axioms central_pressure
#print axioms truss_hamiltonian_hermitian
#print axioms truss_energy_conserved
#print axioms twin_state_space_size
#print axioms evolve_unitary
#print axioms schrodinger_energy
#print axioms tetSurface_total_curvature
#print axioms toyRegge_eom
#print axioms dirac_solution_exists
#print axioms QTSTruss.mass_compl
#print axioms QTSTruss.mass_bound
#print axioms QTSTruss.regge_newton_bridge
#print axioms reggeHamiltonian_hermitian
#print axioms regge_sharp_energy
#print axioms quantum_regge_conserved
#print axioms schlafli_2d
#print axioms dirac_square_4d
#print axioms holonomy_conjugates
#print axioms wilson_loop_invariant
#print axioms SI_planck_area
#print axioms stiffness_calibrated
#print axioms wilson_trace_bound
#print axioms wilson_action_nonneg
#print axioms metropolis_detailed_balance
#print axioms geometries_mix
#print axioms two_strut_interaction
#print axioms matter_feels_curvature
#print axioms spinor_sign
#print axioms higgs_mass
#print axioms lorentz_hinge
#print axioms lorentz_flat_iff
#print axioms wave_energy_conserved
#print axioms optical_index_full
#print axioms lambda_hierarchy
#print axioms dc1_general
#print axioms maxEnt_reduced
#print axioms clifford_algebra
#print axioms dirac_on_shell
#print axioms wilson_mass
#print axioms unitary_preserves_trace
#print axioms expectation_real
#print axioms ks_operator_hermitian
#print axioms no_signaling
#print axioms no_cloning
#print axioms uncoupled_no_reach
#print axioms chain_point_load
#print axioms coupled_reaches
#print axioms anisotropy_cancels
#print axioms averaging_halves_roughness
#print axioms round_trip_convention_free
#print axioms reichenbach_interval
#print axioms reichenbach_light_out
#print axioms reichenbach_light_back
#print axioms one_way_speeds_harmonic
#print axioms slow_transport_sync
#print axioms twin_paradox
#print axioms straight_path_longest
#print axioms saturating_caps_density
#print axioms no_saturation_no_bounce
#print axioms poisson_relative_fluctuation
#print axioms sorkin_number
#print axioms multiRegge_edge2_decouples
#print axioms CausalTruss.no_loop
#print axioms ThroatBounds.radius_sq_le
#print axioms EffectiveDensityModel.caps
#print axioms EffectiveDensityModel.no_bounce
#print axioms ReggeNewtonBridge.flux_relation
#print axioms ReggeNewtonBridge.closed_total_zero
#print axioms QuantumTrussModel.H_hermitian
#print axioms QuantumTrussModel.evolution_unitary
#print axioms QuantumTrussModel.probability_conserved
#print axioms QuantumTrussModel.energy_conserved
#print axioms QuantumTrussModel.ofRegge_sharp
#print axioms time_of_acyclic
#print axioms time_iff_acyclic
#print axioms waveQ_lower
#print axioms waveQ_pos
#print axioms heronSq_pos
#print axioms hasDerivAt_heronArea
#print axioms heron_no_global_derivative
#print axioms heronRegge_eom
#print axioms equilateral_admissible
#print axioms waveQ_lower_on
#print axioms waveQ_pos_on
#print axioms waveQ_uniform
#print axioms free_truss_no_strict_bound
#print axioms meanZero_invariant
#print axioms free_truss_stable
#print axioms twoJointQ_model
#print axioms ks_energy_small
#print axioms ks_energy_no_linear_term
#print axioms reggeMoveHamiltonian_hermitian
#print axioms hasDerivAt_evolve_zero
#print axioms commute_of_stationary
#print axioms regge_diagonal_frozen
#print axioms regge_geometry_moves
#print axioms QuantumTrussModel.ofRegge_moves
#print axioms strutEnergy_nonneg
#print axioms sum_mul_lap
#print axioms lap_sub
#print axioms field_unique
#print axioms no_vacuum_trap
#print axioms crossing_energy_le
#print axioms flux_sq_le
#print axioms QTSTruss.selfEnergy_eq
#print axioms QTSTruss.gravity_binds
#print axioms QTSTruss.mass_sq_le_entropy_binding
#print axioms twoJoint_saturates
#print axioms ShellTruss.shell_gauss
#print axioms ShellTruss.field_eq
#print axioms ShellTruss.hollow_no_field
#print axioms ShellTruss.inverse_square_of_area
#print axioms ShellTruss.enclosed_const
#print axioms ShellTruss.flat_rotation_iff
#print axioms ShellTruss.keplerian_speed
#print axioms escape_eq_sqrt_two_circular
#print axioms circular_orbit_energy
#print axioms tidal_gradient
#print axioms roche_limit
#print axioms photonV_deriv
#print axioms photon_sphere
#print axioms hasDerivAt_orbitV
#print axioms hasDerivAt_dOrbitV
#print axioms isco
#print axioms sun_horizon
#print axioms earth_escape
#print axioms flux_sq_le_crossing
#print axioms disjoint_cuts_energy_le
#print axioms QTSTruss.nested_binding
#print axioms ShellTruss.climb
#print axioms ShellTruss.escape_iff
#print axioms ShellTruss.flat_rotation_no_escape
#print axioms ShellTruss.area_law_escape
#print axioms ShellTruss.speedSq_linear
#print axioms linear_truss_not_tully_fisher
#print axioms powerField_law
#print axioms powerSpeedSq_eq
#print axioms flat_iff_response_eq_dimension
#print axioms tully_fisher_slope
#print axioms entropy_exponent_from_slope
#print axioms softField_iff
#print axioms soft_rotation_law
#print axioms all_modes_collapse_iff
#print axioms critical_density_planck
#print axioms truss_group_speed
#print axioms truss_light_lag
#print axioms spacing_bound
#print axioms einstein_ring
#print axioms evaporation_rate
#print axioms inspiral_rate
#print axioms kessler_runaway
#print axioms steady_iff
#print axioms removal_needed
#print axioms tipping_point
#print axioms removedRisk_eq
#print axioms sum_objectRisk
#print axioms top_sum_max
#print axioms greedy_half
#print axioms deorbitDv_eq
#print axioms deorbit_800km
#print axioms propellant_needed
#print axioms drag_decay
#print axioms capture_energy
#print axioms shatter_mass
#print axioms throat_mirror
#print axioms arealRadius_sub
#print axioms throat_narrowest
#print axioms tfd_reduced
#print axioms tfd_entropy
#print axioms pairCorr_from_state
#print axioms pairCorr_eq
#print axioms chsh_quantum
#print axioms chsh_classical
#print axioms cut_zero_iff
#print axioms connected_iff_entangled
#print axioms bridge_entropy
#print axioms epr_pair_connects
#print axioms mutualInfo_eq
#print axioms bridge_monogamy
#print axioms QTSTruss.bridge_mass
#print axioms throat_from_pairs
#print axioms solar_wormhole_pairs
#print axioms shell_weight_sum
#print axioms central_pressure_floor
#print axioms sun_pressure_floor
#print axioms star_heats_as_it_radiates
#print axioms sun_luminosity
#print axioms eddington_limit
#print axioms mass_luminosity
#print axioms lifetime_ratio
#print axioms sun_lifetime
#print axioms dwarf_radius
#print axioms dwarf_mass_radius
#print axioms chandrasekhar
#print axioms chandraScale_sq
#print axioms chandraScale_solar
#print axioms uniform_star_compactness
#print axioms drake_steady
#print axioms alone_lower
#print axioms alone_upper
#print axioms uncertainty_favours_alone
#print axioms crowded_average_empty_sky
#print axioms own_existence_neutral
#print axioms second_case_unlikely
#print axioms silence_bound
#print axioms conversation_iff
#print axioms galaxy_conversation
#print axioms galaxy_crossing
#print axioms strut_pull_linear
#print axioms superposition_linear
#print axioms superposed_curves_not_flat
#print axioms strut_mode_count
#print axioms strong_response
#print axioms weak_response
#print axioms flat_iff_one_dimensional
#print axioms planckShare_pos
#print axioms planckShare_le_exp
#print axioms planckShare_le_quad
#print axioms planckShare_integrable
#print axioms debyeConst_bounds
#print axioms debye_weak_field
#print axioms debyeOne_le
#print axioms debye_solar_excess
#print axioms soft_solar_excess
#print axioms freezing_field
#print axioms galaxy_strut_length
#print axioms planck_struts_frozen
#print axioms standing_wave
#print axioms standing_wave_ends
#print axioms sine_sum
#print axioms zero_point_sum
#print axioms casimir_eq
#print axioms casimir_negative
#print axioms cot_remainder
#print axioms casimir_limit
#print axioms negative_expectation
#print axioms total_energy_positive
#print axioms runaway_pair
#print axioms negative_energy_budget
#print axioms casimir_plates
#print axioms metre_wormhole
#print axioms rapidity_add
#print axioms rocket_rapidity
#print axioms below_light
#print axioms light_drive_ratio
#print axioms return_trip_at_nine_tenths
#print axioms chemical_hopeless
#print axioms kinetic_energy_bound
#print axioms starship_energy
#print axioms sail_power
#print axioms ship_clock
#print axioms thirty_year_rapidity
#print axioms exp_fifteen
#print axioms andromeda_in_thirty_years
#print axioms andromeda_fuel
#print axioms nearest_star_on_board
#print axioms no_earlier_arrival
#print axioms best_departure
#print axioms truss_drag_modes
#print axioms no_drag_below
#print axioms drag_wavelength
#print axioms cosmic_ray_lag
#print axioms ftl_reverses_time
#print axioms abs_sin_add_le'
#print axioms root_sum_triangle
#print axioms no_radiation
#print axioms no_radiation_strict
#print axioms wilson_versus_truss
#print axioms wilson_matches_iff
#print axioms wilson_mismatch
#print axioms half_step_dirac
#print axioms gravity_share
#print axioms cosmic_energy
#print axioms planck_length_bounds
#print axioms gravity_stopping
#print axioms light_stopping
#print axioms bundle_excess
#print axioms bundle_mass
#print axioms sine_ratio
#print axioms leading_fragment
#print axioms proton_survives
#print axioms transfer_cost
#print axioms equal_split_stable
#print axioms remodelling_energy
#print axioms proton_remodelling
#print axioms splitting_cost
#print axioms pion_cost
#print axioms pion_production_shut
#print axioms runArr_get
#print axioms Within.succ
#print axioms Within.self
#print axioms speed_limit
#print axioms waveTick_local
#print axioms waveTick_undo
#print axioms history_recovered
#print axioms chain_no_lag
#print axioms tick_dispersion
#print axioms cubic_tick_limit
#print axioms diagonal_no_lag
#print axioms axis_lag
#print axioms heat_local
#print axioms heat_total
#print axioms share_sum
#print axioms share_nonneg
#print axioms share_symm
#print axioms heat_eq
#print axioms heat_le
#print axioms le_heat
#print axioms share_swap
#print axioms heat_convex
#print axioms second_law
#print axioms second_law_strict
#print axioms no_return
#print axioms relax_fixed_iff
#print axioms leak_ratio
#print axioms relax_contracts
#print axioms relax_error
#print axioms short_range
#print axioms yukawa_chain
#print axioms rest_frequency
#print axioms pion_range
#print axioms loop_survives
#print axioms peel_card_lt
#print axioms peel_card_le
#print axioms loopFree_iff
#print axioms age_lt
#print axioms radialAccel_deriv
#print axioms orbit_stable_iff
#print axioms escape_iff_dimension
#print axioms only_three
#print axioms waveVec_inner
#print axioms waveVec_norm
#print axioms waveVec_angle
#print axioms no_radiation_ticks
#print axioms tickPhase_rule
#print axioms light_at_most_c
#print axioms lagFactor_nonneg
#print axioms near_diagonal
#print axioms leading_fragment_concave
#print axioms axis_concave
#print axioms leading_fragment_ticks
#print axioms remodelling_ticks
#print axioms remodelling_nucleus
#print axioms pion_decay_shares
#print axioms pion_no_equal_split
#print axioms proton_remodelling_ticks
#print axioms pion_shut_ticks
#print axioms lap_add_smul
#print axioms lap_selfadjoint
#print axioms fieldEnergy_shift
#print axioms vanishes_of_pushes
#print axioms least_energy_iff
#print axioms poisson_from_energy
#print axioms gauss_from_energy
#print axioms stationary_iff_tick
#print axioms nonneg_of_slope
#print axioms cos_between
#print axioms lag_arith
#print axioms strutPhase_cubic
#print axioms strut_lag
#print axioms cubic_lag
#print axioms energy_lag
#print axioms relabelling_forces
#print axioms energy_symmetric
#print axioms einstein_forced
#print axioms einstein_relabel
#print axioms source_conserved
#print axioms newton_from_einstein
#print axioms light_feels_double
#print axioms same_truss_any_gravity
#print axioms no_formula_for_gravity
#print axioms any_mass_ratio
#print axioms vacuum_energy_unfelt
#print axioms vacuum_energy_unfelt_motion
#print axioms gravity_from_strut
#print axioms lag_is_visible
#print axioms lag_bounds_spacing
#print axioms short_struts_pass
#print axioms far_switch
#print axioms far_switch'
#print axioms classical_truss_bell
#print axioms bell_escape
#print axioms quartic_eq
#print axioms even_lag_iff
#print axioms cubic_uneven
#print axioms even_lag
#print axioms even_still_lags
#print axioms second_species
#print axioms eight_species
#print axioms no_exact_match
#print axioms defect_left
#print axioms defect_right
#print axioms one_sub_ne
#print axioms defect_wave
#print axioms reflected_share
#print axioms reflected_small
#print axioms shares_add_up
#print axioms ring_shift
#print axioms momentum_rate
#print axioms momentum_iff_even
#print axioms jitter_any_spacing
#print axioms tuning
#print axioms stretch_axis
#print axioms stretch_brace
#print axioms lengths_fix_tensor
#print axioms unbraced_shears
#print axioms moving_nodes
#print axioms moving_nodes_no_misfit
#print axioms no_misfit_is_moving
#print axioms blind_iff_misfit
#print axioms rule_div
#print axioms conserved_forces
#print axioms einstein_from_conservation
#print axioms einstein_from_energy_conservation
#print axioms blind_iff_conserved
#print axioms gravity_unlimited_range
#print axioms on_add
#print axioms on_sub
#print axioms on_smul
#print axioms on_zero
#print axioms work_eq
#print axioms work_triangle
#print axioms no_free_work_iff
#print axioms energy_exists
#print axioms einstein_no_free_work
#print axioms TrussRule.blind3
#print axioms TrussRule.push_eq_alt
#print axioms volumes_suffice
#print axioms TrussRule.alt_left
#print axioms TrussRule.alt_right
#print axioms one_geometry
#print axioms space_is_even
#print axioms cube_geometry
#print axioms einstein_volumes
#print axioms einstein_from_any_rule
#print axioms gravity_wave_on_cone
#print axioms gravity_wave_exists
#print axioms gravity_wave_rule
#print axioms same_waves_same_tick
#print axioms long_wave_speed
#print axioms arrival_gap
#print axioms speed_from_arrival
#print axioms size_shows_difference
#print axioms crystal_even_iff
#print axioms diagonal_is_light
#print axioms light_strut_iff
#print axioms light_fixes_geometry
#print axioms light_fixes_gravity
#print axioms light_from_diagonals
#print axioms light_keeps_shape
#print axioms mass_breaks_light
#print axioms light_made_by_source
#print axioms light_is_sum_of_sources
#print axioms vol_add1
#print axioms vol_add2
#print axioms vol_add3
#print axioms vol_smul1
#print axioms vol_smul2
#print axioms vol_smul3
#print axioms vol_same
#print axioms vol_swap
#print axioms rule_geometry
#print axioms every_geometry
#print axioms geometry_unique
#print axioms einstein_is_a_rule
#print axioms einstein_has_light_struts
#print axioms throat_exists
#print axioms bridge_exists
#print axioms collapse_cap_reached
#print axioms ahead_comm
#print axioms back_comm
#print axioms back_ahead
#print axioms no_monopoles
#print axioms gauge_invisible
#print axioms charge_conserved
#print axioms light_is_maxwell
#print axioms aheadL_comm
#print axioms backL_aheadL
#print axioms backL_comm
#print axioms backL_onward
#print axioms backward_aheadL
#print axioms backward_onward
#print axioms wave_eq
#print axioms wave_aheadL
#print axioms wave_backL
#print axioms matter_symm
#print axioms matter_conserved
#print axioms planeWave_step
#print axioms matter_plane_wave
#print axioms plane_wave_energy
#print axioms matter_at_rest
#print axioms relabelling_invisible
#print axioms bend_conserved
#print axioms only_conserved_sources
#print axioms newton_on_truss
#print axioms energy_attracts
#print axioms feels_nothing
#print axioms newton_total
#print axioms newton_stretch
#print axioms felt_rule
#print axioms push_law
#print axioms gravity_pushes
#print axioms tone_solves
#print axioms arccos_share
#print axioms tone_speed
#print axioms tone_slope
#print axioms packet_exists
#print axioms fall_law
#print axioms rest_matter_falls
#print axioms light_falls_double
#print axioms nearly_alike
#print axioms hop_mono
#print axioms hop_range
#print axioms home_range
#print axioms home_mono
#print axioms home_tendsto
#print axioms homing_range
#print axioms homing_start
#print axioms homing_edge
#print axioms homing_hop
#print axioms lost_range
#print axioms lap_hop
#print axioms well_depth
#print axioms depth_from_entanglement
#print axioms node_mass_bound
#print axioms node_mass_limit
#print axioms escape_iff_lost
#print axioms massive_tick_limit
#print axioms mass_spoils_perfect_light
#print axioms Well.test
#print axioms well_exists
#print axioms gravity_counts_visits
#print axioms action_reaction
#print axioms energy_squares
#print axioms more_struts_shallower
#print axioms merging_counts_nodes
#print axioms struts_never_trap
#print axioms fall_by_tone
#print axioms mem_level
#print axioms onto_sum
#print axioms level_shift
#print axioms level_shift_all
#print axioms level_weight
#print axioms level_card
#print axioms level_step
#print axioms water_cost
#print axioms triangular_sum
#print axioms corner_frees
#print axioms layers_deepen
#print axioms flat_traps
#print axioms reach_sum
#print axioms reach_pos
#print axioms mean_le
#print axioms even_is_least
#print axioms only_even_is_least
#print axioms repulsion_convex
#print axioms tunnelling_convex
#print axioms repulsion_makes_crystals
#print axioms crystal_fuses_least
#print axioms jostling_helps
#print axioms gamow_peak
#print axioms hotter_fuses_faster
#print axioms sun_is_not_crystal
#print axioms old_dwarf_is_crystal
#print axioms boost_interval
#print axioms unboost_boost
#print axioms boost_unboost
#print axioms boost_bijective
#print axioms seen_interval
#print axioms seen_grows
#print axioms no_fastest_boost
#print axioms struts_pick_a_frame
#print axioms finite_rule_picks_a_frame
#print axioms fading_rule_picks_a_frame
#print axioms symmetric_rule_diverges
#print axioms gap_price
#print axioms gap_floor
#print axioms node_floor
#print axioms debt_is_covered
#print axioms kick
#print axioms kick_floor
#print axioms news_price
#print axioms no_news_no_gain
#print axioms strut_cost_eq
#print axioms new_strut_costs
#print axioms free_strut_iff
#print axioms wormhole_bill
#print axioms bill_is_two_black_holes
#print axioms time_is_turning
#print axioms no_turn_no_time
#print axioms there_and_back
#print axioms full_time_iff
#print axioms moving_clock_slow
#print axioms twins
#print axioms traveller_younger
#print axioms matter_counts_time
#print axioms before_iff_light_steps
#print axioms same_time_for_someone
#print axioms fastest_beat
#print axioms lower_clock_slow
#print axioms millimetre_of_time
#print axioms first_moment
#print axioms last_moment
#print axioms returns_iff_remembers
#print axioms arrow_needs_forgetting
#print axioms future_is_open
#print axioms reply_before_question
#print axioms any_faster_than_light_breaks_time
#print axioms light_keeps_order
#print axioms one_tick_count_no_loop
#print axioms grandfather
#print axioms free_choice_needs_no_loop
#print axioms count_paradoxes
#print axioms one_history_on_average
#print axioms chance_heals_loops
#print axioms share_of_paradoxes
#print axioms nothing_grows_on_a_loop
#print axioms memory_breaks_loops
#print axioms loop_keeps_whole_beats
#print axioms two_clocks_close_the_door
#print axioms rest_beat
#print axioms clock_runs_fast
#print axioms heavy_clock_gains
#print axioms moment_has_width
#print axioms meeting_point
#print axioms moment_of_a_brain
#print axioms remembering_forgets
#print axioms memory_makes_an_arrow
#print axioms blank_page_remembers
#print axioms no_complete_self_portrait
#print axioms forecast_can_be_broken
#print axioms forecast_is_a_loop
#print axioms CoupledAction.residual_identity
#print axioms CoupledAction.correction_required
#print axioms CoupledAction.mixed_variation
#print axioms FullGravity.nine_are_light
#print axioms FullGravity.nine_light_struts
#print axioms FullGravity.eight_are_not_enough
#print axioms FullGravity.light_decides
#print axioms FullGravity.einstein_from_light
#print axioms FullGravity.closing_costs_nothing
#print axioms FullGravity.walls_close
#print axioms FullGravity.hinge_area
#print axioms FullGravity.schlafli_block
#print axioms FullGravity.equal_struts_solid
#print axioms FullGravity.heron_agrees
#print axioms FullGravity.schlafli_truss
#print axioms FullGravity.every_truss_exists
#print axioms FullGravity.full_gravity
#print axioms FullGravity.tip_is_finite
#print axioms FullGravity.naked_iff
#print axioms TetrahedralU1Cell.linkFlux_satisfies_gauss
#print axioms TetrahedralU1Cell.cycle_coordinates_complete
#print axioms TetrahedralU1Cell.fourth_plaquette_relation
#print axioms TetrahedralU1Cell.kinetic_expansion
#print axioms TetrahedralU1Cell.kinetic_coercive_identity
#print axioms TetrahedralU1Cell.kinetic_ge_coordinate_norm
#print axioms TetrahedralU1Cell.magneticDifferenceEnergy_nonneg
#print axioms TetrahedralU1Cell.magneticEnergy_nonneg
#print axioms TetrahedralU1Cell.kineticEnergy_ge_fluxMoment
#print axioms TetrahedralU1Cell.cell_quadratic_form_coercive
#print axioms TetrahedralU1Cell.rayleigh_quotient_of_normalized
#print axioms SpacetimeGravity.turn_moves
#print axioms SpacetimeGravity.boost_is_difference
#print axioms SpacetimeGravity.boosts_close
#print axioms SpacetimeGravity.angle_moves
#print axioms SpacetimeGravity.schlafli_block
#print axioms SpacetimeGravity.gap_symm
#print axioms SpacetimeGravity.block_symm
#print axioms SpacetimeGravity.block_diag
#print axioms SpacetimeGravity.tri_area
#print axioms SpacetimeGravity.tri_room
#print axioms SpacetimeGravity.tri_area_ne
#print axioms SpacetimeGravity.tri_hingeArea
#print axioms SpacetimeGravity.gap_smooth
#print axioms SpacetimeGravity.area_smooth
#print axioms SpacetimeGravity.real31_open
#print axioms SpacetimeGravity.hingeArea_smooth
#print axioms SpacetimeGravity.turn_changes
#print axioms SpacetimeGravity.missing_moves
#print axioms SpacetimeGravity.schlafli_truss
#print axioms SpacetimeGravity.full_gravity_in_time
#print axioms SpacetimeGravity.side_sq
#print axioms SpacetimeGravity.corners_det
#print axioms SpacetimeGravity.slices_corner
#print axioms SpacetimeGravity.clear_works
#print axioms SpacetimeGravity.det_of_clear
#print axioms SpacetimeGravity.two_slices_det_eq
#print axioms SpacetimeGravity.two_slices_mul
#print axioms SpacetimeGravity.two_slices_det
#print axioms SpacetimeGravity.two_walls_solid
#print axioms SpacetimeGravity.two_slices_real
#print axioms SpacetimeGravity.sliced_truss_exists
#print axioms SmoothLimit.Settles.add
#print axioms SmoothLimit.Settles.sub
#print axioms SmoothLimit.Settles.smul
#print axioms SmoothLimit.Settles.sum
#print axioms SmoothLimit.Settles.onward
#print axioms SmoothLimit.Settles.backward
#print axioms SmoothLimit.differences_settle
#print axioms SmoothLimit.bend_settles
#print axioms SmoothLimit.smooth_einstein
#print axioms SmoothLimit.einstein_on_truss
#print axioms SmoothLimit.d2_symm
#print axioms SmoothLimit.slope_mul_zero
#print axioms SmoothLimit.einstein_falling
#print axioms SmoothLimit.truss_counts_einstein
#print axioms SmoothLimit.full_einstein
#print axioms SmoothLimit.tidal_curved
#print axioms Histories.arrow_norm
#print axioms Histories.arrow_moves
#print axioms Histories.histories_core
#print axioms Histories.arrow_integrable
#print axioms Histories.others_cancel
#print axioms Histories.gravity_over_histories
#print axioms Histories.falling_measures_coupling
#print axioms stays_above
#print axioms HeavyPairs.pair_cost
#print axioms HeavyPairs.matter_lag_helps
#print axioms HeavyPairs.pair_cost_doubles
#print axioms HeavyPairs.pair_energy
#print axioms HeavyPairs.limit_bounds_struts
#print axioms SmoothLimit.FallingFrames.slope_add
#print axioms SmoothLimit.FallingFrames.slope_mul
#print axioms SmoothLimit.FallingFrames.slope_sum
#print axioms SmoothLimit.FallingFrames.slope_const
#print axioms SmoothLimit.FallingFrames.slope_coord
#print axioms SmoothLimit.FallingFrames.slope_near
#print axioms SmoothLimit.FallingFrames.slope_smooth
#print axioms SmoothLimit.FallingFrames.slope_comm
#print axioms SmoothLimit.FallingFrames.slope_comp
#print axioms SmoothLimit.FallingFrames.push_smooth
#print axioms SmoothLimit.FallingFrames.seen_smooth
#print axioms SmoothLimit.FallingFrames.seen_symm
#print axioms SmoothLimit.FallingFrames.seen_matrix
#print axioms SmoothLimit.FallingFrames.christoffel_symm
#print axioms SmoothLimit.FallingFrames.slope_lowered
#print axioms SmoothLimit.FallingFrames.slope_seen
#print axioms SmoothLimit.FallingFrames.push_comm
#print axioms SmoothLimit.FallingFrames.lowered_seen
#print axioms SmoothLimit.FallingFrames.inverse_seen
#print axioms SmoothLimit.FallingFrames.raise_index
#print axioms SmoothLimit.FallingFrames.christoffel_seen
#print axioms SmoothLimit.FallingFrames.fallMap_smooth
#print axioms SmoothLimit.FallingFrames.fallMap_zero
#print axioms SmoothLimit.FallingFrames.push_fallMap
#print axioms SmoothLimit.FallingFrames.pushM_fallMap
#print axioms SmoothLimit.FallingFrames.fallMap_deriv
#print axioms SmoothLimit.FallingFrames.push2_fallMap
#print axioms SmoothLimit.FallingFrames.seen_level
#print axioms SmoothLimit.FallingFrames.falling_frame_exists
#print axioms SmoothLimit.FallingFrames.straighten
#print axioms SmoothLimit.FallingFrames.det_smooth
#print axioms SmoothLimit.FallingFrames.christoffel_diff
#print axioms SmoothLimit.FallingFrames.ricci_loop
#print axioms SmoothLimit.FallingFrames.turn_seen
#print axioms SmoothLimit.FallingFrames.christoffel_seen_slope
#print axioms SmoothLimit.FallingFrames.dcarryM_apply
#print axioms SmoothLimit.FallingFrames.carryM_apply
#print axioms SmoothLimit.FallingFrames.dturn_seen
#print axioms SmoothLimit.FallingFrames.loop_algebra
#print axioms SmoothLimit.FallingFrames.loop_seen
#print axioms SmoothLimit.FallingFrames.ricci_seen
#print axioms SmoothLimit.FallingFrames.contract_trace
#print axioms SmoothLimit.FallingFrames.einstein_seen
#print axioms SmoothLimit.FallingFrames.truss_counts_everywhere
#print axioms SmoothLimit.FallingFrames.relabel_inj
#print axioms SmoothLimit.FallingFrames.full_einstein_any_frame
#print axioms SmoothLimit.FallingFrames.full_einstein_everywhere
#print axioms SpacetimeGravity.FlatSpace.inside_iff
#print axioms SpacetimeGravity.FlatSpace.within_iff
#print axioms SpacetimeGravity.FlatSpace.side_swap
#print axioms SpacetimeGravity.FlatSpace.meet_swap
#print axioms SpacetimeGravity.FlatSpace.inside_swap
#print axioms SpacetimeGravity.FlatSpace.within_swap
#print axioms SpacetimeGravity.FlatSpace.OnceRound.oriented
#print axioms SpacetimeGravity.FlatSpace.has_angle
#print axioms SpacetimeGravity.FlatSpace.turn_is_angle
#print axioms SpacetimeGravity.FlatSpace.turns_close_in_order
#print axioms SpacetimeGravity.FlatSpace.corner_covers
#print axioms SpacetimeGravity.FlatSpace.turns_close
#print axioms SpacetimeGravity.FlatSpace.next_corner
#print axioms SpacetimeGravity.FlatSpace.same_end
#print axioms SpacetimeGravity.FlatSpace.boosts_close_around
#print axioms SpacetimeGravity.FlatSpace.form_symm
#print axioms SpacetimeGravity.FlatSpace.form_add
#print axioms SpacetimeGravity.FlatSpace.form_sub
#print axioms SpacetimeGravity.FlatSpace.form_smul
#print axioms SpacetimeGravity.FlatSpace.form_sum
#print axioms SpacetimeGravity.FlatSpace.form_gap
#print axioms SpacetimeGravity.FlatSpace.table_weights
#print axioms SpacetimeGravity.FlatSpace.weigh_bijective
#print axioms SpacetimeGravity.FlatSpace.wall_from_normal
#print axioms SpacetimeGravity.FlatSpace.shadow_plane
#print axioms SpacetimeGravity.FlatSpace.shadow_weights
#print axioms SpacetimeGravity.FlatSpace.EndOn.sum
#print axioms SpacetimeGravity.FlatSpace.reach
#print axioms SpacetimeGravity.FlatSpace.shadows_thick
#print axioms SpacetimeGravity.FlatSpace.wall_shadow
#print axioms SpacetimeGravity.FlatSpace.walls_shadow
#print axioms SpacetimeGravity.FlatSpace.turn_scale
#print axioms SpacetimeGravity.FlatSpace.turn_walls
#print axioms SpacetimeGravity.FlatSpace.det_of_room
#print axioms SpacetimeGravity.FlatSpace.angle_is_turn
#print axioms SpacetimeGravity.FlatSpace.flat_gap
#print axioms SpacetimeGravity.FlatSpace.weights_inside
#print axioms SpacetimeGravity.FlatSpace.two_over
#print axioms SpacetimeGravity.FlatSpace.tri_mem
#print axioms SpacetimeGravity.FlatSpace.tri_has
#print axioms SpacetimeGravity.FlatSpace.tri_sub
#print axioms SpacetimeGravity.FlatSpace.angles_around
#print axioms SpacetimeGravity.FlatSpace.shadows_go_round
#print axioms SpacetimeGravity.FlatSpace.square_to_three
#print axioms SpacetimeGravity.FlatSpace.square_to_time
#print axioms SpacetimeGravity.FlatSpace.form_smul_both
#print axioms SpacetimeGravity.FlatSpace.unit_of
#print axioms SpacetimeGravity.FlatSpace.plane_in_space
#print axioms SpacetimeGravity.FlatSpace.plane_with_time
#print axioms SpacetimeGravity.FlatSpace.area_edges
#print axioms SpacetimeGravity.FlatSpace.flat_truss_has_no_curvature
#print axioms SpacetimeGravity.FlatSpace.noTime_pos
#print axioms SpacetimeGravity.FlatSpace.flat_sq
#print axioms SpacetimeGravity.FlatSpace.angle_is_ordinary_turn
#print axioms SpacetimeGravity.FlatSpace.det_of_solid
#print axioms SpacetimeGravity.FlatSpace.turn_walls98
#print axioms SpacetimeGravity.FlatSpace.ordinary_angle_is_turn
#print axioms SpacetimeGravity.FlatSpace.flat_space_has_no_curvature
#print axioms SpacetimeGravity.FlatSpace.ring_det
#print axioms SpacetimeGravity.FlatSpace.ring_walls
#print axioms SpacetimeGravity.FlatSpace.ring_det98
#print axioms SpacetimeGravity.FlatSpace.ring_walls98
#print axioms SpacetimeGravity.FlatSpace.ring_minors
#print axioms SpacetimeGravity.FlatSpace.ring_real
#print axioms SpacetimeGravity.FlatSpace.ring_placed
#print axioms SpacetimeGravity.FlatSpace.ring_real98
#print axioms SpacetimeGravity.FlatSpace.strictly_inside
#print axioms SpacetimeGravity.FlatSpace.ring_surrounds
#print axioms SpacetimeGravity.FlatSpace.flat_ring
#print axioms SpacetimeGravity.FlatSpace.flat_ring98
#print axioms SpacetimeGravity.FlatSpace.flat_ring_kinds
#print axioms NearFlat.one_strut
#print axioms NearFlat.slope
#print axioms NearFlat.area_slope
#print axioms NearFlat.missing_slope
#print axioms NearFlat.slope_sum
#print axioms NearFlat.slope_smooth
#print axioms NearFlat.dArea_smooth
#print axioms NearFlat.dmissing_smooth
#print axioms NearFlat.near_flat_law
#print axioms NearFlat.linear_symm
#print axioms NearFlat.linear_is_hessian
#print axioms NearFlat.unfelt_is_conserved
#print axioms NearFlat.det_twice
#print axioms NearFlat.table_twice
#print axioms NearFlat.wall_twice
#print axioms NearFlat.turn_twice
#print axioms NearFlat.gap_twice
#print axioms NearFlat.area16_twice
#print axioms NearFlat.spacetime_smooth
#print axioms NearFlat.sq_twice
#print axioms NearFlat.euclidean_smooth
#print axioms NearFlat.near_flat_law_in_time
#print axioms NearFlat.near_flat_law_euclidean
#print axioms NearFlat.turn_scale
#print axioms NearFlat.round_boosts
#print axioms NearFlat.round_angles
#print axioms NearFlat.vol_across
#print axioms NearFlat.vol_swap
#print axioms NearFlat.vol_flat
#print axioms NearFlat.across_mix
#print axioms NearFlat.reach
#print axioms NearFlat.wall_column
#print axioms NearFlat.five_places
#print axioms NearFlat.Spots.all
#print axioms NearFlat.Spots.sum
#print axioms NearFlat.unit_direction
#print axioms NearFlat.flat_column
#print axioms NearFlat.co_scale
#print axioms NearFlat.sizes_out
#print axioms NearFlat.table_size
#print axioms NearFlat.flat_angle
#print axioms NearFlat.Layout.move_zero
#print axioms NearFlat.Layout.self
#print axioms NearFlat.same_triangle
#print axioms NearFlat.angle_symm
#print axioms NearFlat.missing_round
#print axioms NearFlat.layout_block
#print axioms NearFlat.ring_angle
#print axioms NearFlat.flat_round
#print axioms NearFlat.struts_move
#print axioms NearFlat.size_move
#print axioms NearFlat.moving_nodes_invisible
#print axioms NearFlat.moved_flat_solves
#print axioms NearFlat.push_moves
#print axioms NearFlat.push_unfelt
#print axioms NearFlat.linear_symm_in_time
#print axioms NearFlat.linear_invisible
#print axioms NearFlat.push_at_node
#print axioms NearFlat.balance_at_every_node
#print axioms NearFlat.source_balances
#print axioms NearFlat.cubic_zero
#print axioms NearFlat.Table.Fair.closed
#print axioms NearFlat.Table.Closed.trade
#print axioms NearFlat.Table.Closed.trade'
#print axioms NearFlat.Table.Closed.gather
#print axioms NearFlat.Table.Closed.triple
#print axioms NearFlat.Table.Closed.zero
#print axioms NearFlat.Table.Closed.sub
#print axioms NearFlat.ten_numbers_decide
#print axioms NearFlat.eta_symm
#print axioms NearFlat.einsteinTable_cost
#print axioms NearFlat.einsteinTable_fair
#print axioms NearFlat.einstein_from_ten
#print axioms NearFlat.order_12
#print axioms NearFlat.order_13
#print axioms NearFlat.bent_closed
#print axioms NearFlat.Table.Closed.fair
#print axioms NearFlat.bent_entries
#print axioms NearFlat.background_forced
#print axioms NearFlat.background_is_open
#print axioms SmoothLimit.HolesAndCosmos.near_diff
#print axioms SmoothLimit.HolesAndCosmos.slope_diff
#print axioms SmoothLimit.HolesAndCosmos.slope_slope
#print axioms SmoothLimit.HolesAndCosmos.slope_congr
#print axioms SmoothLimit.HolesAndCosmos.inverse_at
#print axioms SmoothLimit.HolesAndCosmos.det_ne
#print axioms SmoothLimit.HolesAndCosmos.inverse_slope
#print axioms SmoothLimit.HolesAndCosmos.ricci_at
#print axioms SmoothLimit.HolesAndCosmos.einstein_at
#print axioms SmoothLimit.HolesAndCosmos.slope_one
#print axioms SmoothLimit.HolesAndCosmos.contDiff_one
#print axioms SmoothLimit.HolesAndCosmos.d2_one
#print axioms SmoothLimit.HolesAndCosmos.slope_mul
#print axioms SmoothLimit.HolesAndCosmos.d2_mul
#print axioms SmoothLimit.HolesAndCosmos.d2_comm
#print axioms SmoothLimit.HolesAndCosmos.slope_neg
#print axioms SmoothLimit.HolesAndCosmos.d2_neg
#print axioms SmoothLimit.HolesAndCosmos.slope_const
#print axioms SmoothLimit.HolesAndCosmos.d2_const
#print axioms SmoothLimit.HolesAndCosmos.diagonal_slope
#print axioms SmoothLimit.HolesAndCosmos.diagonal_d2
#print axioms SmoothLimit.HolesAndCosmos.diagonal_smooth
#print axioms SmoothLimit.HolesAndCosmos.diagonal_inverse
#print axioms SmoothLimit.HolesAndCosmos.ricci_diagonal
#print axioms SmoothLimit.HolesAndCosmos.einstein_diagonal
#print axioms SmoothLimit.HolesAndCosmos.expanding_ricci
#print axioms SmoothLimit.HolesAndCosmos.expanding_einstein
#print axioms SmoothLimit.HolesAndCosmos.Round.d2_zero
#print axioms SmoothLimit.HolesAndCosmos.sq_smooth
#print axioms SmoothLimit.HolesAndCosmos.sin_smooth
#print axioms SmoothLimit.HolesAndCosmos.sq_slope
#print axioms SmoothLimit.HolesAndCosmos.sq_d2
#print axioms SmoothLimit.HolesAndCosmos.sin_sq_deriv
#print axioms SmoothLimit.HolesAndCosmos.sin_slope
#print axioms SmoothLimit.HolesAndCosmos.sin_d2
#print axioms SmoothLimit.HolesAndCosmos.cap_slope
#print axioms SmoothLimit.HolesAndCosmos.cap_d2
#print axioms SmoothLimit.HolesAndCosmos.round_bend
#print axioms SmoothLimit.HolesAndCosmos.round_arith
#print axioms SmoothLimit.HolesAndCosmos.spherical_ne
#print axioms SmoothLimit.HolesAndCosmos.spherical_ricci
#print axioms SmoothLimit.HolesAndCosmos.spherical_einstein
#print axioms SmoothLimit.HolesAndCosmos.friedmann_iff_einstein
#print axioms SmoothLimit.HolesAndCosmos.fluid_thins
#print axioms SmoothLimit.HolesAndCosmos.scaled_neg
#print axioms SmoothLimit.HolesAndCosmos.speeds_up_iff
#print axioms SmoothLimit.HolesAndCosmos.speeds_up_w
#print axioms SmoothLimit.HolesAndCosmos.fluid_dilutes
#print axioms SmoothLimit.HolesAndCosmos.powerlaw_universe
#print axioms SmoothLimit.HolesAndCosmos.growth_exponent
#print axioms SmoothLimit.HolesAndCosmos.deSitter_einstein
#print axioms SmoothLimit.HolesAndCosmos.round_one
#print axioms SmoothLimit.HolesAndCosmos.still_apply
#print axioms SmoothLimit.HolesAndCosmos.still_einstein
#print axioms SmoothLimit.HolesAndCosmos.holeRate_deriv
#print axioms SmoothLimit.HolesAndCosmos.holeRate_deriv2
#print axioms SmoothLimit.HolesAndCosmos.holeRate_smooth
#print axioms SmoothLimit.HolesAndCosmos.black_hole
#print axioms SmoothLimit.HolesAndCosmos.schwarzschild_vacuum
#print axioms SmoothLimit.HolesAndCosmos.falling_bend
#print axioms SmoothLimit.HolesAndCosmos.falling_arith
#print axioms SmoothLimit.HolesAndCosmos.falling_inverse
#print axioms SmoothLimit.HolesAndCosmos.falling_smooth
#print axioms SmoothLimit.HolesAndCosmos.falling_slope
#print axioms SmoothLimit.HolesAndCosmos.falling_d2
#print axioms SmoothLimit.HolesAndCosmos.falling_einstein
#print axioms SmoothLimit.HolesAndCosmos.black_hole_falling
#print axioms SmoothLimit.HolesAndCosmos.horizon_is_ordinary
#print axioms SmoothLimit.HolesAndCosmos.hole_horizon
#print axioms SmoothLimit.HolesAndCosmos.still_forced
#print axioms SmoothLimit.HolesAndCosmos.lift_smooth
#print axioms SmoothLimit.HolesAndCosmos.lift_slope
#print axioms SmoothLimit.HolesAndCosmos.lift_round
#print axioms SmoothLimit.HolesAndCosmos.birkhoff
#print axioms SmoothLimit.HolesAndCosmos.still_christoffel
#print axioms SmoothLimit.HolesAndCosmos.hole_mul
#print axioms SmoothLimit.HolesAndCosmos.hole_ne
#print axioms SmoothLimit.HolesAndCosmos.planar_falls
#print axioms SmoothLimit.HolesAndCosmos.planar_pace
#print axioms SmoothLimit.HolesAndCosmos.fall_keeps
#print axioms SmoothLimit.HolesAndCosmos.orbitV_derived
#print axioms SmoothLimit.HolesAndCosmos.photonV_derived
#print axioms SmoothLimit.HolesAndCosmos.circle_falls
#print axioms SmoothLimit.HolesAndCosmos.light_circles
#print axioms SmoothLimit.HolesAndCosmos.matter_circles
#print axioms Histories.StationaryCounts.arrow_add
#print axioms Histories.StationaryCounts.arrow_ne
#print axioms Histories.StationaryCounts.arrow_cont
#print axioms Histories.StationaryCounts.tamed_le
#print axioms Histories.StationaryCounts.cont_of
#print axioms Histories.StationaryCounts.weight_off
#print axioms Histories.StationaryCounts.tamed_cont
#print axioms Histories.StationaryCounts.sum_tamed
#print axioms Histories.StationaryCounts.parabola
#print axioms Histories.StationaryCounts.phase_core
#print axioms Histories.StationaryCounts.bell_pos
#print axioms Histories.StationaryCounts.square_done
#print axioms Histories.StationaryCounts.bell_sum_exact
#print axioms Histories.StationaryCounts.bell_beats
#print axioms Histories.StationaryCounts.bell_slope
#print axioms Histories.StationaryCounts.bell_phase
#print axioms Histories.StationaryCounts.model_eq
#print axioms Histories.StationaryCounts.model_norm
#print axioms Histories.StationaryCounts.model_ne
#print axioms Histories.StationaryCounts.size_of
#print axioms Histories.StationaryCounts.stationary_counts
#print axioms Histories.StationaryCounts.ratio_settles
#print axioms Histories.StationaryCounts.total_ne
#print axioms Histories.StationaryCounts.fades
#print axioms Histories.StationaryCounts.bell_total_ne
#print axioms Histories.StationaryCounts.average_settles
#print axioms Histories.StationaryCounts.average_history
#print axioms Histories.StationaryCounts.average_spread
#print axioms Histories.StationaryCounts.average_law
#print axioms Histories.StationaryCounts.stationary_phase
#print axioms Histories.StationaryCounts.stationary_phase_size
#print axioms Histories.StationaryCounts.general_average_settles
#print axioms Histories.StationaryCounts.general_total_ne
#print axioms Histories.StationaryCounts.general_average_law
#print axioms Histories.StationaryCounts.others_fade
#print axioms Histories.StationaryCounts.others_fade_bell
#print axioms Histories.StationaryCounts.stationary_phase_smooth
#print axioms Histories.StationaryCounts.tent_cont
#print axioms Histories.StationaryCounts.tent_norm
#print axioms Histories.StationaryCounts.tent_integrable
#print axioms Histories.StationaryCounts.tent_fourier
#print axioms Histories.StationaryCounts.swap_sum
#print axioms Histories.StationaryCounts.tent_limit
#print axioms Histories.StationaryCounts.root_model
#print axioms Histories.StationaryCounts.root_cont
#print axioms Histories.StationaryCounts.root_limit
#print axioms Histories.StationaryCounts.many_exact
#print axioms Histories.StationaryCounts.many_diagonal
#print axioms Histories.StationaryCounts.eigen_ne
#print axioms Histories.StationaryCounts.manyModel_ne
#print axioms Histories.StationaryCounts.manyModel_norm
#print axioms Histories.StationaryCounts.many_struts
#print axioms Histories.StationaryCounts.window
#print axioms Histories.StationaryCounts.smooth_window
#print axioms Histories.StationaryCounts.slopeX_smooth
#print axioms Histories.StationaryCounts.slopeX_has
#print axioms Histories.StationaryCounts.chord_smooth
#print axioms Histories.StationaryCounts.chord_cont
#print axioms Histories.StationaryCounts.chord_apply
#print axioms Histories.StationaryCounts.chord_eq
#print axioms Histories.StationaryCounts.chord_zero
#print axioms Histories.StationaryCounts.spread_smooth
#print axioms Histories.StationaryCounts.parts_many
#print axioms Histories.StationaryCounts.free_open
#print axioms Histories.StationaryCounts.chord_symm
#print axioms Histories.StationaryCounts.undo_smooth
#print axioms Histories.StationaryCounts.field_slope
#print axioms Histories.StationaryCounts.field_smooth
#print axioms Histories.StationaryCounts.field_off
#print axioms Histories.StationaryCounts.spread_amp
#print axioms Histories.StationaryCounts.slice_cs
#print axioms Histories.StationaryCounts.field_parts
#print axioms Histories.StationaryCounts.gain
#print axioms Histories.StationaryCounts.reduce
#print axioms Histories.StationaryCounts.one_bound
#print axioms Histories.StationaryCounts.total_bound
#print axioms Histories.StationaryCounts.controlled
#print axioms Histories.StationaryCounts.slopeS_smooth
#print axioms Histories.StationaryCounts.slopeS_has
#print axioms Histories.StationaryCounts.slopeS_amp
#print axioms Histories.StationaryCounts.total_moves
#print axioms Histories.StationaryCounts.chord_flat
#print axioms Histories.StationaryCounts.same_size
#print axioms Histories.StationaryCounts.bend_inner
#print axioms Histories.StationaryCounts.bend_symm
#print axioms Histories.StationaryCounts.far_tiny
#print axioms Histories.StationaryCounts.total_integrable
#print axioms Histories.StationaryCounts.parabola_slopes
#print axioms Histories.StationaryCounts.many_phase_zero
#print axioms Histories.StationaryCounts.manyModel_same
#print axioms Histories.StationaryCounts.many_phase
#print axioms Histories.StationaryCounts.many_size
#print axioms Histories.StationaryCounts.many_total_ne
#print axioms Histories.StationaryCounts.many_average_settles
#print axioms Histories.StationaryCounts.many_average_law
#print axioms Histories.StationaryCounts.many_others_fade
#print axioms HandsCancel.sign_near_crossing
#print axioms HandsCancel.same_sign
#print axioms HandsCancel.crossing_sum
#print axioms HandsCancel.finitely_many_species
#print axioms HandsCancel.slope_signs_cancel
#print axioms HandsCancel.sum_sign_eq
#print axioms HandsCancel.right_movers_eq_left_movers
#print axioms HandsCancel.opposite_partner
#print axioms HandsCancel.another_species
#print axioms HandsCancel.lineHop_wave
#print axioms HandsCancel.ruleFactor_real
#print axioms HandsCancel.norm_wave_term
#print axioms HandsCancel.ruleEnergy_continuous
#print axioms HandsCancel.ruleEnergy_periodic
#print axioms HandsCancel.ruleEnergy_contDiff
#print axioms HandsCancel.rule_movers_balance
#print axioms HandsCancel.rule_partner
#print axioms HandsCancel.slac_eq
#print axioms HandsCancel.slac_one_species
#print axioms HandsCancel.slac_not_continuous
#print axioms HandsCancel.slac_needs_long_reach
#print axioms HandsCancel.slacWeight_eq
#print axioms HandsCancel.slacWeight_not_summable
#print axioms HandsCancel.repeat_is_needed
#print axioms HandsCancel.slope_is_needed
#print axioms HandsCancel.hands_separate
#print axioms HandsCancel.wilson_way_out
#print axioms HandsCancel.modified_hand
#print axioms HandsCancel.one_add_unitary
#print axioms HandsCancel.gapMass_cases
#print axioms HandsCancel.gapSize_pos
#print axioms HandsCancel.gapSize_sq
#print axioms HandsCancel.plainRule_sq
#print axioms HandsCancel.turn_star
#print axioms HandsCancel.turn_unitary
#print axioms HandsCancel.turnRule_relation
#print axioms HandsCancel.hand_conj
#print axioms HandsCancel.turnRule_hand
#print axioms HandsCancel.turnRule_size
#print axioms HandsCancel.turnRule_one_species
#print axioms HandsCancel.turnRule_continuous
#print axioms HandsCancel.turnRule_slope
#print axioms HandsCancel.modified_hand_way_out
#print axioms HandsCancel.gammaFour_works
#print axioms HandsCancel.axis_hands_cancel
#print axioms HandsCancel.axis_species_count
#print axioms HandsCancel.sum_steps
#print axioms HandsCancel.det_steps
#print axioms HandsCancel.testFlow_differentiable
#print axioms HandsCancel.testFlow_out
#print axioms HandsCancel.fderiv_repeat
#print axioms HandsCancel.period_total_zero
#print axioms HandsCancel.exists_test
#print axioms HandsCancel.good_patch
#print axioms HandsCancel.box_hands_cancel
#print axioms HandsCancel.repeat_all
#print axioms HandsCancel.finitely_many_points
#print axioms HandsCancel.hands_cancel
#print axioms HandsCancel.right_handed_eq_left_handed
#print axioms HandsCancel.opposite_hand
#print axioms HandsCancel.bands_meet_iff
#print axioms HandsCancel.two_band_no_go
#print axioms HandsCancel.reachRule_no_go
#print axioms HandsCancel.axis_rule_det
#print axioms HandsCancel.plain_rule_qualifies
#print axioms Shifts.shift_eq
#print axioms Shifts.shift_is_ratio
#print axioms Shifts.shifts_multiply
#print axioms Shifts.motion_shift
#print axioms Shifts.sideways_is_red
#print axioms Shifts.arrival_rate
#print axioms Shifts.doppler
#print axioms Shifts.together_no_shift
#print axioms Shifts.away_eq
#print axioms Shifts.lamp_moves
#print axioms Shifts.eye_moves
#print axioms Shifts.shift_hides_who_moves
#print axioms Shifts.away_is_red
#print axioms Shifts.there_and_back
#print axioms Shifts.speeds_add
#print axioms Shifts.same_beat_everywhere
#print axioms Shifts.late_copy
#print axioms Shifts.gravity_shift
#print axioms Shifts.climbing_is_red
#print axioms Shifts.gravity_shift_weak
#print axioms Shifts.holeClock_eq
#print axioms Shifts.horizon_shift
#print axioms Shifts.tower_shift
#print axioms Shifts.stretch_shift
#print axioms Shifts.stretching_is_red
#print axioms Shifts.never_arrives
#print axioms Shifts.all_three
#print axioms EdgeComputing.too_few_rounds
#print axioms EdgeComputing.gossip_local
#print axioms EdgeComputing.gossip_reaches
#print axioms EdgeComputing.fewest_rounds
#print axioms EdgeComputing.total_needs_all
#print axioms EdgeComputing.cannot_count
#print axioms EdgeComputing.lossy_total
#print axioms EdgeComputing.heard_share
#print axioms EdgeComputing.lossy_step
#print axioms EdgeComputing.lossy_agree
#print axioms EdgeComputing.brokenRing_total
#print axioms StraightLight.nothing_from_nothing
#print axioms StraightLight.light_is_not_twisted
#print axioms SixBodies.pulls_cancel
#print axioms SixBodies.momentum_kept
#print axioms SixBodies.one_future
#print axioms SixBodies.pull_turns
#print axioms SixBodies.corner_far
#print axioms SixBodies.hexagon_pull
#print axioms SixBodies.hexagon_turns
#print axioms SixBodies.hexagon_can_turn

end QTS

# QTS — Quantum Truss Spacetime in Lean 4

The library version of [`QTS.lean`](../QTS.lean), split into one module per topic. The [main README](../README.md) explains the idea and the results.

Every theorem is proved from its stated hypotheses, with no `sorry`. Physical content enters only as
hypotheses or structure fields, all listed in `QTS.Assumptions.Assumptions`. Numerical and observational
results are not claims of this library.

## Use

```lean
import QTS                              -- everything
import QTS.Relativity.SpecialRelativity -- one module and what it depends on
```

Build: `lake exe cache get && lake build` (Lean `v4.37.0-rc2`, Mathlib pinned in `lakefile.lean`).

Modules form a chain in the order below; importing a module brings in the modules before it.

## Modules

### Foundations
- `QTS.Foundations.Units` — Physical constants, Planck length, the Planck bridge E_p·ℓ_p = ħc (§1)

### Geometry
- `QTS.Geometry.ReggeGeometry` — 2D Gauss–Bonnet, tetrahedral and 4-simplex frustration (§2)
- `QTS.Geometry.ReggeDynamics` — Regge4 model, equations of motion on nondegenerate edge lengths, discrete Einstein equation, Heron areas (§18)
- `QTS.Geometry.Schlafli2D` — Schläfli's identity in 2D (§30)

### Waves
- `QTS.Waves.LatticeWaves` — Lattice dispersion, frequency cutoff, Verlet energy invariant, CFL (§3, §4)

### Throats
- `QTS.Throats.ThroatsAndStability` — DC-1 throat bound, snap-through, RG irrelevance of Lorentz violation (§6, §7, §8)

### Entanglement
- `QTS.Entanglement.CutEntropy` — Cut weights: complement symmetry, subadditivity (§9)
- `QTS.Entanglement.EntanglementModels` — Maximally entangled state; every potential is a truss (§39)

### Gravity
- `QTS.Gravity.TrussGravity` — Graph Laplacian, divergence theorem, Gauss's law, flux and mass bounds (§9b)
- `QTS.Gravity.BlackHoles` — Horizon radius, area-law entropy, Hawking temperature (§12)
- `QTS.Gravity.ClosedTrussAndOrbits` — Closed truss is neutral; Kepler's third law (§13, §14)
- `QTS.Gravity.Stars` — Uniform star: hydrostatic profile and central pressure (§24)
- `QTS.Gravity.OneTruss` — QTSTruss: gravity, entanglement and mass on one graph; Regge–Newton bridge (§28)
- `QTS.Gravity.LoadPaths` — Uncoupled rules have no reach; coupled rules reach; averaging (§40)

### Quantum
- `QTS.Quantum.QuantumTimeBudget` — Margolus–Levitin: Zeno supertasks need unbounded energy (§10)
- `QTS.Quantum.QuantumStates` — Density matrices, Hermitian observables, no-signaling, no-cloning (§20)
- `QTS.Quantum.PlanckTriangles` — Quantized areas, area operator, bounded path integral (§22)
- `QTS.Quantum.QuantumStruts` — Strut qubits: projector, flip, Hermitian strut Hamiltonian (§23)
- `QTS.Quantum.QuantumTruss` — Total Hamiltonian Hermitian, energy conservation, state-space size (§25)
- `QTS.Quantum.Schrodinger` — exp(−iHt) unitary; probability and energy conserved (§26)
- `QTS.Quantum.QuantumRegge` — Quantum Regge Hamiltonian with geometry-changing moves (§29)
- `QTS.Quantum.DynamicalGeometry` — Geometries that mix; interacting struts (§34)
- `QTS.Quantum.QuantumTrussModel` — One quantum model for geometry, gauge and matter; Regge instance (§44)

### Relativity
- `QTS.Relativity.SpecialRelativity` — Boosts, rapidity addition, light cone, v ≤ c (§11)
- `QTS.Relativity.Causality` — Time function ⇔ no loops on a finite truss (§16)
- `QTS.Relativity.LorentzianHingesAndWaves` — Boost holonomy; wave energy conserved; positive under spectral CFL away from uniform drift (§36)
- `QTS.Relativity.LightBending` — GR's isotropic optical index (§37)
- `QTS.Relativity.LightAsLink` — One-way light convention, slow clock transport, twin paradox (§41)

### Gauge
- `QTS.Gauge.U1Gauge` — Kogut–Susskind U(1): gauge invariance, energy bounds and quadratic small-Φ limit, EPR entropy (§15)
- `QTS.Gauge.YangMills` — Wilson action bounded; Metropolis detailed balance (§33)

### Cosmology
- `QTS.Cosmology.Friedmann` — Friedmann power laws, acceleration criterion, de Sitter (§17)
- `QTS.Cosmology.CollapseAndVacuum` — Saturating collapse caps density; Poisson counting (§42)

### Matter
- `QTS.Matter.Dirac2D` — 1+1D lattice Dirac: Clifford algebra, doublers, Wilson mass (§19)
- `QTS.Matter.Dirac4DAndSUN` — 3+1D Dirac; non-abelian Wilson loops (§31)
- `QTS.Matter.CurvatureAndHiggs` — Holonomy around hinges, spinor sign, Higgs mass (§35)

### Corrections
- `QTS.Corrections.CorrectedClaims` — Strut tension, throat stability, RG sign, Hermitian node Hamiltonian (§21)

### Models
- `QTS.Models.Consistency` — Witness models: SI constants, tetrahedron, Regge models, Dirac solution (§27)

### Calibration
- `QTS.Calibration.PlanckCalibration` — CODATA Planck area; stiffness and κ calibration (§32)
- `QTS.Calibration.LambdaAndThroats` — Λ against the Planck scale; DC-1 with O(1) factors (§38)

### Space
- `QTS.Space.FieldEnergy` — Gravity binds; field fixed by mass; no vacuum traps; mass–entropy–binding bound (§45)
- `QTS.Space.ShellTruss` — Inverse-square law from shells of struts; when rotation curves are flat (§46)
- `QTS.Space.OrbitsAndHoles` — Escape speed, tides, Roche limit, photon sphere, innermost stable orbit (§47)
- `QTS.Space.Escape` — Nested-surface binding bound; when a mass can be escaped (§48)
- `QTS.Space.GalaxyTest` — Linear struts fail Tully–Fisher; slope = 2 × entropy exponent (§49)
- `QTS.Space.LatticeLimits` — Density above which every mode collapses; light-timing bound (§50)
- `QTS.Space.RadiationAndLensing` — Einstein ring, evaporation, inspiral (§51)
- `QTS.Space.DebrisRemoval` — Space junk: how much to remove, which first, Δv, drag (§52)
- `QTS.Space.EREPR` — ER = EPR: throat geometry, thermofield double, Bell, connected iff entangled (§53)
- `QTS.Space.Stars` — Central pressure floor, Eddington, lifetimes, white dwarfs, Chandrasekhar (§54)
- `QTS.Space.AreWeAlone` — Chance of being alone, what silence implies, when contact is possible (§55)
- `QTS.Space.StrutResponse` — Weak-gravity response: linear by the rules; a thermal extension and why it fails (§56)
- `QTS.Space.NegativeEnergy` — Casimir energy of a truss in closed form; limits on negative energy (§57)
- `QTS.Space.SpaceTravel` — Relativistic rockets, ship time, fuel, departure rule, truss drag (§58)
- `QTS.Space.CosmicRayTest` — What ultra-high-energy cosmic rays require of matter on the truss (§59)
- `QTS.Space.ProtonTest` — Proton survival, remodelling energy, and the GZK effect on the truss (§60)

### Algorithms
- `QTS.Algorithms.SpeedLimit` — Programs that run the truss; speed limit from locality; waves with ticks (§61)
- `QTS.Algorithms.ArrowOfTime` — Heat flow; the second law on any truss (§62)
- `QTS.Algorithms.ShortRange` — Leaking fields fall off exponentially; solver with an error bound (§63)
- `QTS.Algorithms.CausalityChecker` — Decides whether a network has time loops; dates its events (§64)
- `QTS.Algorithms.WhyThree` — Stable orbits and escape together only in three dimensions (§65)
- `QTS.Algorithms.TicksAndCosmicRays` — The cosmic-ray tests for every stable tick; direction, nuclei, neutral pions (§66)
- `QTS.Algorithms.OnePrinciple` — Wave rule, Poisson's law and the leaking field from one strut energy (§67)

### Targets
- `QTS.Targets.LagOfLight` — The lag of light with an error bound, for any strut pattern (§68)
- `QTS.Targets.LinearGravity` — Einstein's linear equations forced by relabelling and an energy; Newton from them (§69)
- `QTS.Targets.FreeConstants` — G, mass ratios and vacuum energy cannot follow from the present rules (§70)
- `QTS.Targets.Testability` — Which claims observation can refute (§71)
- `QTS.Targets.BellTest` — A truss of definite states with local rules stays within the Bell limit (§72)
- `QTS.Targets.StrutPatterns` — Which pattern slows light equally in every direction (§73)
- `QTS.Targets.SpeciesDoubling` — At least eight species for matter built axis by axis (§74)
- `QTS.Targets.RoughTruss` — Reflection from an uneven node; momentum and equal struts (§75)
- `QTS.Targets.EverydayEffects` — Zero-point jitter does not shrink with the struts (§76)

### Origins
- `QTS.Origins.LengthsToTensor` — Strut lengths of a braced cell are a symmetric tensor (§77)
- `QTS.Origins.WhyRelabelling` — Moved nodes leave no misfit; conservation of matter (§78)
- `QTS.Origins.WhyEnergy` — No free work from a closed cycle means there is an energy (§79)
- `QTS.Origins.OneGeometry` — Any such rule carries one geometry; gravity waves follow light's wave rule (§80)
- `QTS.Origins.SizeOfUniverse` — Distance measures speeds but does not equalise them; ordinary crystals (§81)
- `QTS.Origins.LightStruts` — 45° members shared with light give gravity the speed of light (§82)
- `QTS.Origins.EveryGeometry` — Every geometry has a rule; examples for earlier structures (§83)
- `QTS.Origins.Electromagnetism` — Maxwell's equations on the struts, conserved charge (§84)
- `QTS.Origins.MatterGravity` — Matter's energy and momentum as the source of gravity (§85)
- `QTS.Origins.Falling` — Gravity pushes matter and light, and they fall (§86)
- `QTS.Origins.Wanderer` — Gravity wells and random walks (§87)
- `QTS.Origins.AnyShape` — Laws of gravity for a truss of any shape (§88)
- `QTS.Origins.ThreeDimensions` — Why three dimensions let you escape (§89)
- `QTS.Origins.Stars` — Which stars are crystals, and why crystals fuse least (§90)
- `QTS.Origins.HiddenSymmetry` — The nodes share Einstein's symmetry; few struts cannot (§91)
- `QTS.Origins.FadingStruts` — Struts that fade with distance pick a frame too (§92)
- `QTS.Origins.PriceOfNegativeEnergy` — How low negative energy can go, and who pays (§93)
- `QTS.Origins.Time` — What clocks count, before and after, a beginning, and the arrow (§94)
- `QTS.Origins.TimeTravel` — The future, messages to the past, and what a loop in time demands (§95)
- `QTS.Origins.Minds` — How wide a moment is, what memory costs, and what no mind can know (§96)
- `QTS.Origins.CoupledAction` — What any correction to the matter source must cancel (§97)
- `QTS.Origins.FullGravity` — Full gravity on any truss: Schläfli's identity in 4D, Regge's nonlinear equations, light decides (§98)
- `QTS.Origins.TetrahedralU1Cell` — Whole-number electric flux on one tetrahedron, and a lower bound on its energy (§99)
- `QTS.Origins.SpacetimeGravity` — The nonlinear equations of gravity on blocks that contain time (§100)
- `QTS.Origins.SmoothLimit` — From the truss rule to Einstein's equations on smooth spacetime (§101)
- `QTS.Origins.Histories` — Two steps towards stationary action, from adding up histories (§102)
- `QTS.Origins.HeavyPairs` — Lagging light finds it harder to turn into matter (§103)
- `QTS.Origins.FallingFrames` — Gravity vanishes at any point for whoever falls with it, and Einstein's law looks the same to all (§104)
- `QTS.Origins.FlatSpace` — Blocks that go once round a triangle in flat spacetime leave nothing missing (§105)
- `QTS.Origins.NearFlat` — Regge's nonlinear equations close to a flat truss (§106)
- `QTS.Origins.HolesAndCosmos` — Friedmann's equations, black holes and orbits, from Einstein's equations (§107)
- `QTS.Origins.StationaryCounts` — Averages over histories settle on the one whose action is stationary (§108)
- `QTS.Origins.HandsCancel` — Massless particles on a lattice come in pairs of opposite hand (§109)
- `QTS.Origins.Shifts` — Red and blue shift from motion, gravity and stretching space (§110)
- `QTS.Origins.EdgeComputing` — What devices that talk only to their neighbours can do, and how fast (§111)
- `QTS.Origins.StraightLight` — The light of the truss is never twisted on its way (§112)
- `QTS.Origins.SixBodies` — What can be said exactly when many bodies pull on each other, tick by tick (§113)

### Assumptions
- `QTS.Assumptions.Assumptions` — Every physical hypothesis as a named structure (§43)

## Main file

`QTS.lean` imports every module and runs `#print axioms` on 1266 results; every one
reports only `propext`, `Classical.choice`, `Quot.sound`.

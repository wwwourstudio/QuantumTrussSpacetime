import Mathlib

/-
  Quantum Truss Spacetime (QTS) in Lean 4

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

  What does not follow. The full equations of gravity are proved on the truss, in Regge's form (§98), but not
  that they become Einstein's when struts are short; that rests on published studies. The
  present rules cannot fix G, the particle masses or dark energy (§70). Whether space is a truss is
  for observation to decide (§71).

  How to read it. Physics enters only as explicit hypotheses or structure fields, listed in §43.
  Every theorem is proved from them, with no `sorry` and no added axioms. Lean checks the
  reasoning, not that the assumptions describe nature. One classical theorem not yet in Mathlib
  (Schläfli's identity) is a field of `Regge4`; §98 proves it in four dimensions.

  To run it. Open the one-click link in README.md, or paste this whole file into live.lean-lang.org,
  and allow several minutes. The first line, `import Mathlib`, must be there.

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

open Real Filter Topology

namespace QTS

/-! ## §1 Units and the Planck bridge -/

/-- Physical constants, kept symbolic. Only positivity is assumed. -/
structure Consts where
  c : ℝ
  G : ℝ
  ħ : ℝ
  c_pos : 0 < c
  G_pos : 0 < G
  ħ_pos : 0 < ħ

variable (K : Consts)

/-- Planck length squared: the unique length² built from G (gravity) and ħ (quantum). -/
noncomputable def lp2 : ℝ := K.ħ * K.G / K.c ^ 3

/-- Planck length. -/
noncomputable def lp : ℝ := Real.sqrt (lp2 K)

theorem lp2_pos : 0 < lp2 K := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos; unfold lp2; positivity

theorem lp_pos : 0 < lp K := Real.sqrt_pos.mpr (lp2_pos K)

theorem lp_sq : lp K ^ 2 = lp2 K := Real.sq_sqrt (lp2_pos K).le

/-- Planck energy E_p = c⁴ ℓ_p / G. -/
noncomputable def Ep : ℝ := K.c ^ 4 * lp K / K.G

/-- The bridge identity: E_p · ℓ_p = ħ c. The gravitational energy of a Planck-size region
    equals the quantum energy of a mode of that size. -/
theorem planck_bridge : Ep K * lp K = K.ħ * K.c := by
  have hc := K.c_pos.ne'; have hG := K.G_pos.ne'
  have h := lp_sq K
  unfold lp2 at h
  unfold Ep
  rw [div_mul_eq_mul_div, mul_assoc, ← pow_two, h]
  field_simp

/-! ## §2 Regge geometry

Curvature lives on hinges as deficit angles δ_h = 2π − Σθ. Deficits may be negative
(hyperbolic hinges); the original file's `deficit_nonneg` field was removed. -/

/-- A closed triangulated surface with flat triangles: each face has three corners, each
    corner sits at a vertex and carries an interior angle; angles in a face sum to π. -/
structure FlatTriangulation (Vt Fc : Type*) [Fintype Vt] [Fintype Fc] [DecidableEq Vt] where
  corner : Fc → Fin 3 → Vt
  angle : Fc → Fin 3 → ℝ
  angle_sum : ∀ f, ∑ i, angle f i = π

section Regge2D
variable {Vt Fc : Type*} [Fintype Vt] [Fintype Fc] [DecidableEq Vt]

/-- Deficit angle at a vertex. -/
noncomputable def FlatTriangulation.deficit (T : FlatTriangulation Vt Fc) (v : Vt) : ℝ :=
  2 * π - ∑ f, ∑ i, if T.corner f i = v then T.angle f i else 0

/-- Descartes: Σ_v δ_v = 2π·V − π·F. -/
theorem FlatTriangulation.sum_deficit (T : FlatTriangulation Vt Fc) :
    ∑ v, T.deficit v = 2 * π * Fintype.card Vt - π * Fintype.card Fc := by
  unfold FlatTriangulation.deficit
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have : ∀ f, ∑ v, ∑ i, (if T.corner f i = v then T.angle f i else 0) = π := by
    intro f
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact T.angle_sum f
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Discrete Gauss–Bonnet: if every edge borders two faces (2E = 3F),
    total deficit = 2π χ with χ = V − E + F. -/
theorem FlatTriangulation.gauss_bonnet (T : FlatTriangulation Vt Fc) (E : ℕ)
    (hE : 2 * E = 3 * Fintype.card Fc) :
    ∑ v, T.deficit v =
      2 * π * ((Fintype.card Vt : ℝ) - E + Fintype.card Fc) := by
  rw [T.sum_deficit]
  have h2 : (2 : ℝ) * E = 3 * Fintype.card Fc := by exact_mod_cast hE
  have h3 : (E : ℝ) = 3 / 2 * Fintype.card Fc := by linarith
  rw [h3]; ring

/-- Consequence: the 2D Regge term κ·Σδ is fixed by topology, so it cannot drive dynamics.
    A dynamical QTS needs hinges of dimension d − 2 ≥ 1, i.e. d ≥ 3. -/
theorem regge2D_topological (T T' : FlatTriangulation Vt Fc) (E : ℕ)
    (hE : 2 * E = 3 * Fintype.card Fc) (κ : ℝ) :
    κ * ∑ v, T.deficit v = κ * ∑ v, T'.deficit v := by
  rw [T.gauss_bonnet E hE, T'.gauss_bonnet E hE]

end Regge2D

/-- Dihedral angle of the regular tetrahedron, arccos(1/3) ≈ 70.53°. -/
noncomputable def θtet : ℝ := Real.arccos (1 / 3)

/-- Deficit when N regular tetrahedra share an edge (3D hinge). -/
noncomputable def tetDeficit (N : ℕ) : ℝ := 2 * π - N * θtet

lemma cos_two_pi_div_five : Real.cos (2 * π / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

theorem θtet_lt : θtet < 2 * π / 5 := by
  have hs : Real.sqrt 5 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have key : Real.arccos (1 / 3) < Real.arccos (Real.cos (2 * π / 5)) := by
    rw [cos_two_pi_div_five]
    exact Real.arccos_lt_arccos (by linarith) (by linarith) (by norm_num)
  rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at key
  exact key

theorem θtet_gt : π / 3 < θtet := by
  have key : Real.arccos (Real.cos (π / 3)) < Real.arccos (1 / 3) := by
    rw [Real.cos_pi_div_three]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at key

/-- N = 5: positive deficit (spherical, ≈ +7.356°). -/
theorem tetDeficit_five_pos : 0 < tetDeficit 5 := by
  unfold tetDeficit; push_cast; linarith [θtet_lt]

/-- N = 6: negative deficit (hyperbolic). -/
theorem tetDeficit_six_neg : tetDeficit 6 < 0 := by
  unfold tetDeficit; push_cast; linarith [θtet_gt]

/-- Geometric frustration: no number of regular tetrahedra closes flat around an edge,
    and N = 5 is the largest with positive deficit. -/
theorem tet_frustration (N : ℕ) :
    tetDeficit N ≠ 0 ∧ (0 < tetDeficit N ↔ N ≤ 5) := by
  have hθ : 0 < θtet := by linarith [θtet_gt, Real.pi_pos]
  unfold tetDeficit
  rcases le_or_gt N 5 with h | h
  · have : (N : ℝ) ≤ 5 := by exact_mod_cast h
    have : (N : ℝ) * θtet ≤ 5 * θtet := by nlinarith
    have := θtet_lt
    refine ⟨by intro h0; linarith, ⟨fun _ => h, fun _ => by linarith⟩⟩
  · have : (6 : ℝ) ≤ N := by exact_mod_cast h
    have : 6 * θtet ≤ (N : ℝ) * θtet := by nlinarith
    have := θtet_gt
    refine ⟨by intro h0; linarith, ⟨fun h1 => by linarith, fun h1 => by omega⟩⟩

/-! ### 3+1D: the 4-simplex

In 4D the building block is the regular 4-simplex, whose dihedral angle is arccos(1/4)
≈ 75.52°. Around a triangle hinge, 4 simplices leave a positive gap (≈ +1.011 rad) and 5
overshoot (≈ −0.307 rad). The near-flat packing in 4D therefore has *negative* deficit, the
opposite sign from the 3D N = 5 case. -/

noncomputable def θ4 : ℝ := Real.arccos (1 / 4)

noncomputable def simplexDeficit (N : ℕ) : ℝ := 2 * π - N * θ4

theorem θ4_gt : 2 * π / 5 < θ4 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have key : Real.arccos (Real.cos (2 * π / 5)) < Real.arccos (1 / 4) := by
    rw [cos_two_pi_div_five]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by nlinarith)
  rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at key

theorem θ4_lt : θ4 < π / 2 := by
  have := Real.arccos_lt_arccos (x := 0) (y := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  rwa [Real.arccos_zero] at this

theorem simplex4_four_pos : 0 < simplexDeficit 4 := by
  unfold simplexDeficit; push_cast; linarith [θ4_lt]

theorem simplex4_five_neg : simplexDeficit 5 < 0 := by
  unfold simplexDeficit; push_cast; linarith [θ4_gt]

/-! ## §3 Truss waves and light

A 1D chain of joints (spacing a, member stiffness s = T/(m a)) has the equation of motion
ü_n = s·(u_{n+1} + u_{n−1} − 2u_n). Plane waves cos(k n a − ω t) solve it exactly when
ω² = 4 s sin²(ka/2). -/

lemma second_difference (x h : ℝ) :
    Real.cos (x + h) + Real.cos (x - h) - 2 * Real.cos x
      = -4 * Real.sin (h / 2) ^ 2 * Real.cos x := by
  have h2 : Real.cos h = 1 - 2 * Real.sin (h / 2) ^ 2 := by
    have : h = 2 * (h / 2) := by ring
    conv_lhs => rw [this]
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (h / 2)]
  rw [Real.cos_add, Real.cos_sub, h2]; ring

/-- Lattice dispersion: with ω² = 4 s sin²(ka/2), the plane wave satisfies the discrete
    equation of motion at every joint n and time t. -/
theorem lattice_dispersion (s k a ω : ℝ) (hω : ω ^ 2 = 4 * s * Real.sin (k * a / 2) ^ 2)
    (n : ℤ) (t : ℝ) :
    -ω ^ 2 * Real.cos (k * n * a - ω * t) =
      s * (Real.cos (k * (n + 1) * a - ω * t) + Real.cos (k * (n - 1) * a - ω * t)
            - 2 * Real.cos (k * n * a - ω * t)) := by
  have e1 : k * (n + 1) * a - ω * t = (k * n * a - ω * t) + k * a := by ring
  have e2 : k * (n - 1) * a - ω * t = (k * n * a - ω * t) - k * a := by ring
  rw [e1, e2, second_difference, hω]; ring

/-- Planck cutoff: no truss mode exceeds ω_max = 2√s. With a = ℓ_p and c = a√s this is
    2c/ℓ_p, i.e. f_max = c/(π ℓ_p) ≈ 5.9 × 10⁴² Hz (top of the DC-2 band). -/
theorem frequency_cutoff (s k a ω : ℝ) (hs : 0 ≤ s)
    (hω : ω ^ 2 = 4 * s * Real.sin (k * a / 2) ^ 2) : ω ^ 2 ≤ 4 * s := by
  rw [hω]
  have := Real.sin_sq_le_one (k * a / 2)
  nlinarith

/-- Ambient light sees smooth 3D space. With c = a√s, for any ka > 0 the truss phase
    velocity sits between c(1 − (ka)²/24) and c. For visible light on a Planck-spaced
    truss, ka ≈ 2 × 10⁻²⁸, so the deviation from c is ~10⁻⁵⁸: unobservable. -/
theorem light_near_continuum (c k a : ℝ) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) :
    let ω := 2 * c / a * Real.sin (k * a / 2)
    c * k * (1 - (k * a) ^ 2 / 24) < ω ∧ ω ≤ c * k := by
  intro ω
  set x := k * a / 2 with hx
  have hx0 : 0 < x := by positivity
  have up := Real.sin_le hx0.le
  have lo := Real.sin_gt_sub_cube hx0
  have hω : ω = c * k * (Real.sin x / x) := by
    simp only [ω, hx]; field_simp
  rw [hω]
  constructor
  · have : 1 - (k * a) ^ 2 / 24 < Real.sin x / x := by
      rw [lt_div_iff₀ hx0]
      have : (k * a) ^ 2 = 4 * x ^ 2 := by rw [hx]; ring
      rw [this]; nlinarith
    have hck : 0 < c * k := by positivity
    nlinarith
  · have : Real.sin x / x ≤ 1 := by rw [div_le_one hx0]; exact up
    have hck : 0 < c * k := by positivity
    nlinarith

/-! ## §4 Explicit integration (Verlet) and CFL -/

/-- Leapfrog for ẍ = −ω²x with step h: x_{n+1} = q x_n − x_{n−1}, q = 2 − h²ω².
    The state is the pair (x_n, x_{n−1}). -/
def verlet (q x0 x1 : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x1, x0)
  | n + 1 => let p := verlet q x0 x1 n; (q * p.1 - p.2, p.1)

/-- Discrete energy. -/
def verletQ (q : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2 - q * p.1 * p.2

theorem verlet_conserves (q x0 x1 : ℝ) (n : ℕ) :
    verletQ q (verlet q x0 x1 n) = verletQ q (x1, x0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih]; simp only [verlet, verletQ]; ring

/-- CFL condition: 0 < hω < 2 ⇒ q² < 4. -/
theorem cfl (h ω : ℝ) (hh : 0 < h) (hω : 0 < ω) (hcfl : h * ω < 2) :
    (2 - h ^ 2 * ω ^ 2) ^ 2 < 4 := by
  have hu0 : 0 < (h * ω) ^ 2 := by positivity
  have p := mul_pos hh hω
  have hu : (h * ω) ^ 2 < 4 := by
    calc (h * ω) ^ 2 = (h * ω) * (h * ω) := sq _
      _ < 2 * 2 := mul_lt_mul'' hcfl hcfl p.le p.le
      _ = 4 := by norm_num
  have e : h ^ 2 * ω ^ 2 = (h * ω) ^ 2 := by ring
  rw [e]; nlinarith

/-- Stability: under CFL every iterate stays bounded by the initial energy. -/
theorem verlet_stable (q x0 x1 : ℝ) (hq : q ^ 2 < 4) (n : ℕ) :
    (verlet q x0 x1 n).1 ^ 2 ≤ verletQ q (x1, x0) / (1 - q ^ 2 / 4) := by
  have hpos : 0 < 1 - q ^ 2 / 4 := by linarith
  rw [le_div_iff₀ hpos, ← verlet_conserves q x0 x1 n]
  obtain ⟨a, b⟩ := verlet q x0 x1 n
  simp only [verletQ]
  nlinarith [sq_nonneg (b - q * a / 2)]

/-! ## §6 DC-1: traversable throats are Planck-sized

Assumptions, stated explicitly:
* Morris–Thorne requirement: exotic energy needed for a throat of radius r is c⁴r/G.
* Ford–Roman inequality: negative energy available over sampling time τ is at most ħ/τ.
* Sampling time = light-crossing time of the throat, τ = r/c.
These are order-of-magnitude scalings; O(1) factors are dropped. -/

theorem dc1_throat_bound (r : ℝ) (hr : 0 < r)
    (h : K.c ^ 4 * r / K.G ≤ K.ħ / (r / K.c)) : r ≤ lp K := by
  have hc := K.c_pos; have hG := K.G_pos; have hħ := K.ħ_pos
  rw [div_div_eq_mul_div, div_le_div_iff₀ hG hr] at h
  have h2 : r ^ 2 ≤ lp2 K := by
    unfold lp2
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [lp, Real.le_sqrt hr.le (lp2_pos K).le]
  exact h2

/-- At r = ℓ_p the requirement equals the Planck energy (≈ 1.956 × 10⁹ J in SI). -/
theorem dc1_saturation : K.c ^ 4 * lp K / K.G = Ep K := rfl

/-! ## §7 ULS-2 snap-through -/

noncomputable def Veff (A k r₀ r : ℝ) : ℝ := -A * r⁻¹ + k / 2 * (r - r₀) ^ 2
noncomputable def dVeff (A k r₀ r : ℝ) : ℝ := A / r ^ 2 + k * (r - r₀)
noncomputable def d2Veff (A k r : ℝ) : ℝ := -2 * A / r ^ 3 + k

theorem hasDerivAt_Veff (A k r₀ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (Veff A k r₀) (dVeff A k r₀ r) r := by
  have h1 := (hasDerivAt_inv hr).const_mul (-A)
  have h2 := ((hasDerivAt_id r).sub_const r₀).pow 2 |>.const_mul (k / 2)
  have := h1.add h2
  unfold Veff dVeff
  convert this using 1
  · ext y; simp only [Pi.add_apply, Pi.pow_apply, id]
  · simp only [id]; norm_num; field_simp

theorem hasDerivAt_dVeff (A k r₀ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (dVeff A k r₀) (d2Veff A k r) r := by
  have h1 : HasDerivAt (fun x : ℝ => A * (x ^ 2)⁻¹) (A * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    have := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul A
    convert this using 2; simp
  have h2 := ((hasDerivAt_id r).sub_const r₀).const_mul k
  have := h1.add h2
  unfold dVeff d2Veff
  convert this using 1
  · ext x; simp [div_eq_mul_inv]
  · field_simp

/-- Limit point: V′ = 0 and V″ = 0 at r > 0 iff r = 2r₀/3 and k = 27A/(4r₀³). -/
theorem snap_through (A k r₀ r : ℝ) (hA : 0 < A) (hr : 0 < r) (hr₀ : 0 < r₀) :
    (dVeff A k r₀ r = 0 ∧ d2Veff A k r = 0) ↔
      (r = 2 * r₀ / 3 ∧ k = 27 * A / (4 * r₀ ^ 3)) := by
  unfold dVeff d2Veff
  have hr' := hr.ne'
  constructor
  · rintro ⟨h1, h2⟩
    have hk : k = 2 * A / r ^ 3 := by
      have : -2 * A / r ^ 3 = -(2 * A / r ^ 3) := by ring
      linarith
    subst hk
    have hAm : A * (3 * r - 2 * r₀) = 0 := by
      field_simp at h1; linarith
    rcases mul_eq_zero.mp hAm with hA0 | hr3
    · exact absurd hA0 hA.ne'
    · have hrc : r = 2 * r₀ / 3 := by linarith
      refine ⟨hrc, ?_⟩
      rw [hrc]; field_simp; ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

/-! ## §8 C-4: RG flow makes Lorentz violation irrelevant

μ dΔ/dμ = bΔ. In t = ln μ this is dΔ/dt = bΔ, solved by Δ = Δ₀ e^{bt}. -/

theorem rg_solution (Δ₀ b t : ℝ) :
    HasDerivAt (fun t => Δ₀ * Real.exp (b * t)) (b * (Δ₀ * Real.exp (b * t))) t := by
  have := ((hasDerivAt_id' t).const_mul b).exp.const_mul Δ₀
  convert this using 1; ring

/-- For b > 0, Δ → 0 as μ → 0 (t → −∞): emergent Lorentz invariance in the infrared. -/
theorem rg_irrelevant (Δ₀ b : ℝ) (hb : 0 < b) :
    Tendsto (fun t => Δ₀ * Real.exp (b * t)) atBot (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hb)
  simpa using h.const_mul Δ₀

/-! ## §9 Strut entanglement (min-cut / Ryu–Takayanagi form)

Struts carry entanglement weights w. The entropy of a joint set A is the total weight of
struts crossing ∂A. -/

section Cut
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cutEntropy (w : V → V → ℝ) (A : Finset V) : ℝ :=
  ∑ x, ∑ y, if x ∈ A ∧ y ∉ A then w x y else 0

/-- Pure global state: S(A) = S(Aᶜ). -/
theorem cut_compl (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (A : Finset V) :
    cutEntropy w Aᶜ = cutEntropy w A := by
  unfold cutEntropy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hw y x]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

/-- Subadditivity: S(A ∪ B) ≤ S(A) + S(B). -/
theorem cut_subadditive (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (A B : Finset V) :
    cutEntropy w (A ∪ B) ≤ cutEntropy w A + cutEntropy w B := by
  unfold cutEntropy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have := hw x y
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hyA : y ∈ A <;>
    by_cases hyB : y ∈ B <;> simp [hxA, hxB, hyA, hyB] <;> linarith

theorem cut_nonneg (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (A : Finset V) :
    0 ≤ cutEntropy w A := by
  unfold cutEntropy
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs <;> simp [hw x y]

end Cut

/-! ## §9b Gravity on the truss: Gauss's law

The Newtonian limit of QTS. Joints carry a potential φ, struts carry conductances w
(symmetric, ≥ 0), and the graph Laplacian is (Lφ)(x) = Σ_y w x y (φ y − φ x). Discrete Poisson:
Lφ = 4πG ρ. Theorem: the flux of ∇φ out of any joint set A equals 4πG × (mass in A). Struts
inside A cancel in pairs, so only struts that cross ∂A contribute. These are the same
boundary struts that carry the cut entropy in §9. -/

section Gravity
variable {V : Type*} [Fintype V] [DecidableEq V]

def lap (w : V → V → ℝ) (φ : V → ℝ) (x : V) : ℝ := ∑ y, w x y * (φ y - φ x)

/-- Flux of the gravitational field through the boundary of A. -/
def boundaryFlux (w : V → V → ℝ) (φ : V → ℝ) (A : Finset V) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * (φ y - φ x)

/-- Discrete divergence theorem: Σ_{x∈A} (Lφ)(x) = boundary flux. -/
theorem divergence_theorem (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (φ : V → ℝ) (A : Finset V) :
    ∑ x ∈ A, lap w φ x = boundaryFlux w φ A := by
  unfold lap boundaryFlux
  have split : ∀ x, ∑ y, w x y * (φ y - φ x) =
      ∑ y ∈ A, w x y * (φ y - φ x) + ∑ y ∈ Aᶜ, w x y * (φ y - φ x) := by
    intro x; rw [Finset.sum_add_sum_compl A]
  simp only [split, Finset.sum_add_distrib]
  have interior : ∑ x ∈ A, ∑ y ∈ A, w x y * (φ y - φ x) = 0 := by
    have h := Finset.sum_comm (s := A) (t := A) (f := fun x y => w x y * (φ y - φ x))
    have h2 : ∑ y ∈ A, ∑ x ∈ A, w x y * (φ y - φ x) =
        -∑ x ∈ A, ∑ y ∈ A, w x y * (φ y - φ x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hw]; ring
    linarith
  rw [interior, zero_add]

/-- Gauss's law on the truss. -/
theorem gauss_law (G : ℝ) (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (φ ρ : V → ℝ) (poisson : ∀ x, lap w φ x = 4 * π * G * ρ x) (A : Finset V) :
    boundaryFlux w φ A = 4 * π * G * ∑ x ∈ A, ρ x := by
  rw [← divergence_theorem w hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => poisson x

/-- Vacuum check: with no mass anywhere, the net flux out of every region is zero. -/
theorem vacuum_no_flux (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (φ : V → ℝ) (poisson : ∀ x, lap w φ x = 0) (A : Finset V) :
    boundaryFlux w φ A = 0 := by
  rw [← divergence_theorem w hw]; simp [poisson]

/-- Crossing-strut weight equals cut entropy. -/
lemma cut_eq (w : V → V → ℝ) (A : Finset V) :
    cutEntropy w A = ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y := by
  unfold cutEntropy
  calc ∑ x, ∑ y, (if x ∈ A ∧ y ∉ A then w x y else 0)
      = ∑ x, if x ∈ A then ∑ y ∈ Aᶜ, w x y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ A
        · simp only [hx, true_and, ite_true]
          rw [← Finset.sum_filter]
          congr 1; ext y; simp
        · simp [hx]
    _ = ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y := by rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The QTS thesis in one theorem: gravitational flux through any surface is bounded by its
    entanglement entropy times the largest potential difference. Gravity runs through the
    same struts that carry entanglement; cut the entanglement and the gravity goes with it. -/
theorem flux_le_entropy (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) (A : Finset V)
    (D : ℝ) (hD : ∀ x y, |φ y - φ x| ≤ D) :
    |boundaryFlux w φ A| ≤ D * cutEntropy w A := by
  rw [cut_eq, Finset.mul_sum]
  unfold boundaryFlux
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw x y)]
  nlinarith [hD x y, hw x y]

/-- Entanglement bounds mass. Gauss's law plus the flux bound: the mass inside any region is
    at most (largest potential difference) × (entanglement entropy of its boundary) / (4πG).
    A region with no entanglement across its boundary can hold no net mass. -/
theorem mass_le_entropy (G : ℝ) (hG : 0 < G) (w : V → V → ℝ) (hsym : ∀ x y, w x y = w y x)
    (hpos : ∀ x y, 0 ≤ w x y) (φ ρ : V → ℝ) (poisson : ∀ x, lap w φ x = 4 * π * G * ρ x)
    (A : Finset V) (D : ℝ) (hD : ∀ x y, |φ y - φ x| ≤ D) :
    |∑ x ∈ A, ρ x| ≤ D * cutEntropy w A / (4 * π * G) := by
  have hb := flux_le_entropy w hpos φ A D hD
  rw [gauss_law G w hsym φ ρ poisson A, abs_mul,
    abs_of_pos (by have := Real.pi_pos; positivity : (0 : ℝ) < 4 * π * G)] at hb
  rw [le_div_iff₀ (by have := Real.pi_pos; positivity)]
  linarith

end Gravity

/-- Inverse-square law. Under spherical symmetry the flux is spread evenly over a sphere of
    area 4πr², so the field strength is g = GM/r². -/
theorem inverse_square (G M r g : ℝ) (hr : 0 < r)
    (flux : 4 * π * r ^ 2 * g = 4 * π * G * M) : g = G * M / r ^ 2 := by
  have := Real.pi_pos
  rw [eq_div_iff (by positivity)]
  have h4 : (4 * π) ≠ 0 := by positivity
  have h5 : 4 * π * (r ^ 2 * g) = 4 * π * (G * M) := by linarith [flux]
  have := mul_left_cancel₀ h4 h5
  linarith

/-! ## §10 Quantum time budget: one ħ/E law

Two uses of the same energy–time scale:
* Ford–Roman (§6): negative energy over time τ ≤ ħ/τ.
* Margolus–Levitin: an orthogonal state change takes at least πħ/(2E). -/

/-- Minimum energy to complete one step in time t (Margolus–Levitin). -/
noncomputable def mlEnergy (t : ℝ) : ℝ := π * K.ħ / (2 * t)

/-- Zeno supertasks are physically impossible: the k-th step takes t₀/2^k, so it needs
    energy ≥ πħ 2^k/(2t₀), which beats any finite budget. This replaces the original
    `oracle` definition, which said nothing about physics. -/
theorem zeno_unbounded_energy (t₀ Emax : ℝ) (ht : 0 < t₀) :
    ∃ k : ℕ, Emax < mlEnergy K (t₀ / 2 ^ k) := by
  have hħ := K.ħ_pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Emax * (2 * t₀) / (π * K.ħ)) one_lt_two
  refine ⟨k, ?_⟩
  unfold mlEnergy
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_lt_iff₀ (by positivity)] at hk
  rw [lt_div_iff₀ (by positivity)]
  have : Emax * (2 * (t₀ / 2 ^ k)) * 2 ^ k = Emax * (2 * t₀) := by field_simp
  nlinarith [this, Real.pi_pos]

/-! ## §11 Special relativity: time as a real dimension

A boost with rapidity η mixes ct and x. It preserves the interval (ct)² − x², composes by
adding rapidities, maps light rays to light rays, and no particle outruns c. -/

/-- Boosts preserve the Minkowski interval. -/
theorem boost_preserves_interval (η ct x : ℝ) :
    (Real.cosh η * ct - Real.sinh η * x) ^ 2 - (Real.cosh η * x - Real.sinh η * ct) ^ 2
      = ct ^ 2 - x ^ 2 := by
  linear_combination (ct ^ 2 - x ^ 2) * Real.cosh_sq_sub_sinh_sq η

/-- Boosts compose by adding rapidities (time coordinate). -/
theorem boost_compose_time (η₁ η₂ ct x : ℝ) :
    Real.cosh η₂ * (Real.cosh η₁ * ct - Real.sinh η₁ * x)
      - Real.sinh η₂ * (Real.cosh η₁ * x - Real.sinh η₁ * ct)
      = Real.cosh (η₁ + η₂) * ct - Real.sinh (η₁ + η₂) * x := by
  rw [Real.cosh_add, Real.sinh_add]; ring

/-- Boosts compose by adding rapidities (space coordinate). -/
theorem boost_compose_space (η₁ η₂ ct x : ℝ) :
    Real.cosh η₂ * (Real.cosh η₁ * x - Real.sinh η₁ * ct)
      - Real.sinh η₂ * (Real.cosh η₁ * ct - Real.sinh η₁ * x)
      = Real.cosh (η₁ + η₂) * x - Real.sinh (η₁ + η₂) * ct := by
  rw [Real.cosh_add, Real.sinh_add]; ring

/-- Light rays are null in every frame: if (ct)² = x² then (ct′)² = x′². -/
theorem light_cone_invariant (η ct x : ℝ) (hnull : ct ^ 2 = x ^ 2) :
    (Real.cosh η * ct - Real.sinh η * x) ^ 2 = (Real.cosh η * x - Real.sinh η * ct) ^ 2 := by
  have := boost_preserves_interval η ct x
  linarith

/-- No particle outruns light. For E² = p²c² + m²c⁴ the group velocity pc²/E never exceeds c,
    at any momentum. -/
theorem group_velocity_le_c (c p m E : ℝ) (hE : 0 < E)
    (hdisp : E ^ 2 = p ^ 2 * c ^ 2 + m ^ 2 * c ^ 4) :
    (p * c ^ 2 / E) ^ 2 ≤ c ^ 2 := by
  rw [div_pow, div_le_iff₀ (by positivity), hdisp]
  nlinarith [sq_nonneg (m * c ^ 3), sq_nonneg c]

/-! ## §12 Black holes on the truss

A black hole is a joint so compacted that escape speed reaches c. Its horizon struts carry the
Bekenstein–Hawking entropy, and differentiating that entropy gives the Hawking temperature. -/

/-- Horizon radius: escape speed √(2GM/r) equals c exactly at r = 2GM/c². This is the
    Newtonian (Michell–Laplace) argument; that it matches the GR Schwarzschild radius
    exactly is a known coincidence, not a derivation of GR. -/
theorem horizon_radius (G M c r : ℝ) (hr : 0 < r) (hc : 0 < c) :
    2 * G * M / r = c ^ 2 ↔ r = 2 * G * M / c ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hr.ne', eq_div_iff hc2]
  constructor <;> intro h <;> linear_combination -h

/-- Horizon entropy S/k_B = A/(4ℓ_p²) with A = 4π r_s². For a mass M this is 4πGM²/(ħc). -/
noncomputable def bhEntropy (M : ℝ) : ℝ := 4 * π * K.G * M ^ 2 / (K.ħ * K.c)

theorem bhEntropy_area_law (M : ℝ) :
    bhEntropy K M = 4 * π * (2 * K.G * M / K.c ^ 2) ^ 2 / (4 * lp2 K) := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos
  unfold bhEntropy lp2; field_simp; ring

/-- Area law from struts: if every horizon strut carries entropy s and occupies area a_cell,
    the entropy is A·s/a_cell. Bekenstein–Hawking is the calibration s/a_cell = 1/(4ℓ_p²). -/
theorem strut_area_law (A s acell : ℝ) (_hcell : 0 < acell) (calib : s / acell = 1 / (4 * lp2 K)) :
    (A / acell) * s = A / (4 * lp2 K) := by
  have := lp2_pos K
  rw [div_mul_eq_mul_div, mul_div_assoc, calib]; ring

/-- Hawking temperature from the first law dE = T dS, with E = Mc²:
    dS/dM = 8πGM/(ħc), so k_B T = c²/(dS/dM) = ħc³/(8πGM). -/
theorem bhEntropy_deriv (M : ℝ) :
    HasDerivAt (bhEntropy K) (8 * π * K.G * M / (K.ħ * K.c)) M := by
  have := ((hasDerivAt_pow 2 M).const_mul (4 * π * K.G)).div_const (K.ħ * K.c)
  unfold bhEntropy
  convert this using 1; ring

theorem hawking_temperature (M : ℝ) (hM : 0 < M) :
    K.c ^ 2 / (8 * π * K.G * M / (K.ħ * K.c)) = K.ħ * K.c ^ 3 / (8 * π * K.G * M) := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos; have := Real.pi_pos
  field_simp

/-- Heavier black holes are colder. -/
theorem hawking_colder_when_heavier (M₁ M₂ : ℝ) (h₁ : 0 < M₁) (h : M₁ < M₂) :
    K.ħ * K.c ^ 3 / (8 * π * K.G * M₂) < K.ħ * K.c ^ 3 / (8 * π * K.G * M₁) := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos; have := Real.pi_pos
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  exact mul_lt_mul_of_pos_left h (by positivity)

/-! ## §13 Closed truss: mass must be compaction excess

On a closed (finite, boundaryless) truss, summing Gauss's law over every joint leaves no
boundary. So Poisson's equation is solvable only if total source mass is zero. That is why
QTS sources gravity with excess compaction m⋆(n − n̄), whose total vanishes, while c_L
(§5) uses total density m⋆n. -/

section Closed
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem closed_truss_neutral (G : ℝ) (hG : G ≠ 0) (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (φ ρ : V → ℝ) (poisson : ∀ x, lap w φ x = 4 * π * G * ρ x) :
    ∑ x, ρ x = 0 := by
  have h := gauss_law G w hw φ ρ poisson Finset.univ
  have h0 : boundaryFlux w φ Finset.univ = 0 := by simp [boundaryFlux]
  rw [h0] at h
  have hc : 4 * π * G ≠ 0 := by have := Real.pi_pos; positivity
  exact (mul_eq_zero.mp h.symm).resolve_left hc

omit [DecidableEq V] in
/-- Compaction excess sums to zero whenever n̄ is the mean joint density. -/
theorem compaction_excess_neutral (mstar : ℝ) (n : V → ℝ) (hV : 0 < Fintype.card V) :
    ∑ x, mstar * (n x - (∑ y, n y) / Fintype.card V) = 0 := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  right; field_simp; ring

end Closed

/-! ## §14 Orbits from truss gravity -/

/-- Kepler's third law for circular orbits: from g = GM/r² (§9b) and centripetal balance
    v²/r = g, the period T = 2πr/v satisfies T² = 4π²r³/(GM). -/
theorem kepler_third (G M r v : ℝ) (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) (_hv : 0 < v)
    (balance : v ^ 2 / r = G * M / r ^ 2) :
    (2 * π * r / v) ^ 2 = 4 * π ^ 2 * r ^ 3 / (G * M) := by
  have hv2 : v ^ 2 = G * M / r := by
    field_simp at balance ⊢; nlinarith [balance]
  rw [div_pow, hv2]; field_simp; ring

/-! ## §15 Quantum gauge sector (Kogut–Susskind, U(1))

Each strut carries a phase a_xy. A gauge transformation at joints is a ↦ a + θ_x − θ_y. The
plaquette holonomy Φ is the sum of phases around a panel, and the magnetic energy is
−(W + W† − 2) = 2 − 2cos Φ. At small Φ this is Φ², *quadratic* in the holonomy
(`ks_energy_small`): the lattice Maxwell energy. It is not the Regge term, which is linear in the
deficit angle; even with Φ read as a deficit angle, the plaquette energy has zero slope at Φ = 0
(`ks_energy_no_linear_term`). In gravity language it would be a curvature-squared term. -/

/-- Holonomy around a 4-joint panel x₁→x₂→x₃→x₄→x₁. -/
def holonomy (a : Fin 4 → Fin 4 → ℝ) : ℝ := a 0 1 + a 1 2 + a 2 3 + a 3 0

/-- Gauge invariance: the holonomy does not change under any joint phases θ. -/
theorem holonomy_gauge_invariant (a : Fin 4 → Fin 4 → ℝ) (θ : Fin 4 → ℝ) :
    holonomy (fun x y => a x y + θ x - θ y) = holonomy a := by
  unfold holonomy; ring

/-- Kogut–Susskind plaquette energy for U(1). -/
noncomputable def ksEnergy (Φ : ℝ) : ℝ := 2 - 2 * Real.cos Φ

/-- The plaquette energy is nonnegative, vanishes for flat panels, and is at most Φ². The
    small-Φ limit is the quadratic, Maxwell form (`ks_energy_small`), not the Regge form. -/
theorem ks_energy_bounds (Φ : ℝ) : 0 ≤ ksEnergy Φ ∧ ksEnergy Φ ≤ Φ ^ 2 := by
  unfold ksEnergy
  refine ⟨by linarith [Real.cos_le_one Φ], ?_⟩
  linarith [Real.one_sub_sq_div_two_le_cos (x := Φ)]

theorem ks_energy_flat : ksEnergy 0 = 0 := by simp [ksEnergy]

/-- Small-holonomy limit: ksEnergy Φ / Φ² → 1. -/
theorem ks_energy_small : Tendsto (fun Φ => ksEnergy Φ / Φ ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt (fun Φ : ℝ => Real.sin (Φ / 2)) (1 / 2) 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin
    convert this using 1; simp
  have ht := (h.tendsto_slope_zero.pow 2).const_mul 4
  have e : (4 : ℝ) * (1 / 2) ^ 2 = 1 := by norm_num
  rw [e] at ht
  refine ht.congr fun Φ => ?_
  have hc : Real.cos Φ = 1 - 2 * Real.sin (Φ / 2) ^ 2 := by
    have h2 : Φ = 2 * (Φ / 2) := by ring
    conv_lhs => rw [h2]
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (Φ / 2)]
  simp only [zero_add, zero_div, Real.sin_zero, sub_zero, smul_eq_mul]
  unfold ksEnergy; rw [hc, mul_pow, inv_pow]; ring

/-- The plaquette energy has no term linear in Φ, so it cannot reduce to the Regge term A·δ. -/
theorem ks_energy_no_linear_term : HasDerivAt ksEnergy 0 0 := by
  have := ((Real.hasDerivAt_cos 0).const_mul 2).const_sub 2
  unfold ksEnergy; convert this using 1; simp

/-- An EPR strut of local dimension d (Schmidt weights 1/d) has entanglement entropy log d.
    This is the strut strength S_e in γ_S Σ S_e. It is a number computed from the state, not a
    linear operator; the operator form is the modular Hamiltonian −log ρ_A. -/
theorem epr_strut_entropy (d : ℕ) (hd : 0 < d) :
    ∑ _i : Fin d, Real.negMulLog (1 / (d : ℝ)) = Real.log d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.negMulLog, one_div, Real.log_inv]
  field_simp

/-- Entropy of any probability weight is nonnegative. -/
theorem entropy_term_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ Real.negMulLog p :=
  Real.negMulLog_nonneg h0 h1

/-! ## §16 Causality: no closed timelike loops

A causal link carries a signal at speed ≤ c_L. If a global time function rises strictly along
every causal link, no chain of links returns to its start. On a finite truss the converse also
holds: having no loops is enough to build a time function (`time_iff_acyclic`). Whether the
truss's dynamics always keeps it loop-free (CJ-1, "lock-up") is an open conjecture. -/

theorem time_increases {V : Type*} (step : V → V → Prop) (t : V → ℝ)
    (ht : ∀ x y, step x y → t x < t y) {x y : V} (h : Relation.TransGen step x y) :
    t x < t y := by
  induction h with
  | single hxy => exact ht _ _ hxy
  | tail _ hyz ih => exact ih.trans (ht _ _ hyz)

theorem no_closed_causal_loop {V : Type*} (step : V → V → Prop) (t : V → ℝ)
    (ht : ∀ x y, step x y → t x < t y) (x : V) : ¬ Relation.TransGen step x x :=
  fun h => lt_irrefl _ (time_increases step t ht h)

/-- Signal speed bounds causality. A link of length ℓ crossed at speed c_L takes ℓ/c_L > 0,
    so arrival time beats departure time. -/
theorem link_delay_pos (ℓ cL : ℝ) (hℓ : 0 < ℓ) (hc : 0 < cL) (t₀ : ℝ) : t₀ < t₀ + ℓ / cL := by
  have : 0 < ℓ / cL := div_pos hℓ hc
  linarith

/-- On a finite network with no loops, counting each node's causal predecessors is a time
    function: every step goes strictly forward. -/
theorem time_of_acyclic {V : Type*} [Fintype V] (step : V → V → Prop)
    (hacyc : ∀ x, ¬ Relation.TransGen step x x) :
    ∃ t : V → ℝ, ∀ x y, step x y → t x < t y := by
  classical
  refine ⟨fun x => ((Finset.univ.filter fun z => Relation.TransGen step z x).card : ℝ), ?_⟩
  intro x y hxy
  have hsub : (Finset.univ.filter fun z => Relation.TransGen step z x) ⊂
      (Finset.univ.filter fun z => Relation.TransGen step z y) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simp [Relation.TransGen.single hxy], by simp [hacyc x]⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.tail hxy
  dsimp only
  exact_mod_cast Finset.card_lt_card hsub

/-- A finite network has a time function iff it has no loops. -/
theorem time_iff_acyclic {V : Type*} [Fintype V] (step : V → V → Prop) :
    (∃ t : V → ℝ, ∀ x y, step x y → t x < t y) ↔ ∀ x, ¬ Relation.TransGen step x x := by
  constructor
  · rintro ⟨t, ht⟩ x h
    have key : ∀ {a b}, Relation.TransGen step a b → t a < t b := by
      intro a b h
      induction h with
      | single hab => exact ht _ _ hab
      | tail _ hbc ih => exact ih.trans (ht _ _ hbc)
    exact lt_irrefl _ (key h)
  · exact time_of_acyclic step

/-! ## §17 Cosmology: the universe as an expanding truss

Scale factor a(t) multiplies every strut length. Hubble rate H = ȧ/a. Flat Friedmann
equation H² = (8πG/3)ρ, with ρ ∝ a^{−3(1+w)} for equation of state w. -/

/-- Power-law expansion a = t^p has Hubble rate H = p/t. -/
theorem powerlaw_hubble (p t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s ^ p) (p / t * t ^ p) t := by
  have := Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
  convert this using 1
  rw [Real.rpow_sub_one ht.ne']; ring

/-- Friedmann for power laws: H = p/t is solved by the density ρ = 3p²/(8πG t²). -/
theorem friedmann_powerlaw (G p t : ℝ) (hG : 0 < G) (ht : 0 < t) :
    (p / t) ^ 2 = 8 * π * G / 3 * (3 * p ^ 2 / (8 * π * G * t ^ 2)) := by
  have := Real.pi_pos; field_simp

/-- Matching ρ ∝ t^{−3p(1+w)} to ρ ∝ t^{−2} fixes p = 2/(3(1+w)):
    matter (w = 0) gives a ∝ t^{2/3}, radiation (w = 1/3) gives a ∝ t^{1/2}. -/
theorem expansion_exponent (p w : ℝ) (hw : -1 < w) :
    3 * p * (1 + w) = 2 ↔ p = 2 / (3 * (1 + w)) := by
  have : 0 < 1 + w := by linarith
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp

theorem matter_era : (2 : ℝ) / (3 * (1 + 0)) = 2 / 3 := by norm_num
theorem radiation_era : (2 : ℝ) / (3 * (1 + 1 / 3)) = 1 / 2 := by norm_num

/-- Deceleration q = −äa/ȧ² = 1/p − 1 for a = t^p. With p = 2/(3(1+w)) this is (1 + 3w)/2,
    so expansion accelerates exactly when w < −1/3. -/
theorem deceleration (w : ℝ) (hw : -1 < w) :
    1 / (2 / (3 * (1 + w))) - 1 = (1 + 3 * w) / 2 := by
  have : 0 < 1 + w := by linarith
  field_simp; ring

theorem accelerates_iff (w : ℝ) : (1 + 3 * w) / 2 < 0 ↔ w < -1 / 3 := by
  constructor <;> intro h <;> linarith

/-- de Sitter: a = e^{Ht} has constant Hubble rate H (vacuum energy, w = −1). -/
theorem deSitter (H t : ℝ) :
    HasDerivAt (fun s => Real.exp (H * s)) (H * Real.exp (H * t)) t := by
  have := ((hasDerivAt_id' t).const_mul H).exp
  convert this using 1; ring

/-- de Sitter always accelerates: ä = H² a > 0. -/
theorem deSitter_accelerates (H t : ℝ) (hH : H ≠ 0) : 0 < H ^ 2 * Real.exp (H * t) := by
  have := Real.exp_pos (H * t); positivity

/-- Λ is constant in de Sitter: ρ ∝ a^{−3(1+w)} with w = −1 has exponent 0. -/
theorem vacuum_density_constant (a ρ₀ : ℝ) : ρ₀ * a ^ (-3 * (1 + (-1 : ℝ))) = ρ₀ := by
  norm_num

/-- Redshift: light emitted at scale factor a arrives with 1 + z = a₀/a. In an expanding
    truss (a < a₀) every distant source is redshifted, z > 0. -/
theorem redshift_pos (a a₀ : ℝ) (ha : 0 < a) (hexp : a < a₀) : 0 < a₀ / a - 1 := by
  rw [sub_pos, one_lt_div ha]; exact hexp

/-! ## §18 Regge dynamics in 3+1D: discrete Einstein equations

Gravity that changes over time. The truss is a 3+1D simplicial complex: edge lengths ℓ are
the variables (timelike edges carry evolution between spatial slices), curvature sits on
triangles h (the hinges), and S_Regge = (1/8πG) Σ_h A_h δ_h. The 3D reduction takes hinges =
edges and A_h = ℓ_h.

**Schläfli's identity** Σ_h A_h ∂δ_h/∂ℓ_k = 0 (Schläfli 1858; Regge 1961) is a classical theorem of
polyhedral geometry that Mathlib does not yet have. Here it enters as a structure field. §98 proves it
in four dimensions and builds the structure for any truss.

**Domain.** Edge lengths must satisfy the (generalised) triangle inequalities. At the edge of
that region areas are not differentiable (`heron_no_global_derivative`), so derivatives and
Schläfli's identity are required only on an open set `admissible` of edge lengths, and every
equation of motion is stated at an admissible point. -/

structure Regge4 (Ed H : Type*) [Fintype Ed] [Fintype H] [DecidableEq Ed] where
  /-- Edge lengths of nondegenerate geometries. -/
  admissible : Set (Ed → ℝ)
  admissible_open : IsOpen admissible
  area : H → (Ed → ℝ) → ℝ
  dArea : H → Ed → (Ed → ℝ) → ℝ
  δ : H → (Ed → ℝ) → ℝ
  dδ : H → Ed → (Ed → ℝ) → ℝ
  hasDerivArea : ∀ h k, ∀ ℓ ∈ admissible,
    HasDerivAt (fun t => area h (Function.update ℓ k (ℓ k + t))) (dArea h k ℓ) 0
  hasDerivδ : ∀ h k, ∀ ℓ ∈ admissible,
    HasDerivAt (fun t => δ h (Function.update ℓ k (ℓ k + t))) (dδ h k ℓ) 0
  schlafli : ∀ k, ∀ ℓ ∈ admissible, ∑ h, area h ℓ * dδ h k ℓ = 0

section ReggeDyn
variable {Ed H : Type*} [Fintype Ed] [Fintype H] [DecidableEq Ed]

noncomputable def Regge4.action (R : Regge4 Ed H) (ℓ : Ed → ℝ) : ℝ :=
  ∑ h, R.area h ℓ * R.δ h ℓ

/-- Regge equation of motion: ∂S/∂ℓ_k = Σ_h (∂A_h/∂ℓ_k) δ_h. Only the area derivatives survive;
    Schläfli cancels every deficit-angle derivative. -/
theorem regge_eom (R : Regge4 Ed H) (ℓ : Ed → ℝ) (hℓ : ℓ ∈ R.admissible) (k : Ed) :
    HasDerivAt (fun t => R.action (Function.update ℓ k (ℓ k + t)))
      (∑ h, R.dArea h k ℓ * R.δ h ℓ) 0 := by
  unfold Regge4.action
  have hterm : ∀ h ∈ (Finset.univ : Finset H), HasDerivAt
      (fun t => R.area h (Function.update ℓ k (ℓ k + t)) *
        R.δ h (Function.update ℓ k (ℓ k + t)))
      (R.dArea h k ℓ * R.δ h ℓ + R.area h ℓ * R.dδ h k ℓ) 0 := by
    intro h _
    have := (R.hasDerivArea h k ℓ hℓ).mul (R.hasDerivδ h k ℓ hℓ)
    simp only [add_zero, Function.update_eq_self] at this
    convert this using 1
  have := HasDerivAt.sum hterm
  rw [Finset.sum_add_distrib, R.schlafli k ℓ hℓ, add_zero] at this
  convert this using 1; funext t; simp [Finset.sum_apply]

/-- Vacuum: a flat truss (all deficits zero) is a solution, the discrete R_μν = 0. -/
theorem regge_flat_stationary (R : Regge4 Ed H) (ℓ : Ed → ℝ) (hℓ : ℓ ∈ R.admissible)
    (hflat : ∀ h, R.δ h ℓ = 0)
    (k : Ed) : HasDerivAt (fun t => R.action (Function.update ℓ k (ℓ k + t))) 0 0 := by
  simpa [hflat] using regge_eom R ℓ hℓ k

/-- Einstein equation with matter: S_R/(8πG) + S_m is stationary along edge k iff
    Σ_h (∂A_h/∂ℓ_k) δ_h = −8πG T_k. The matter action S_m is a function of the whole edge
    configuration, varied along the same edge as the geometry; T_k = ∂S_m/∂ℓ_k. -/
theorem regge_einstein (R : Regge4 Ed H) (ℓ : Ed → ℝ) (hℓ : ℓ ∈ R.admissible) (k : Ed) (G T : ℝ) (hG : 0 < G)
    (Sm : (Ed → ℝ) → ℝ)
    (hm : HasDerivAt (fun t => Sm (Function.update ℓ k (ℓ k + t))) T 0) :
    HasDerivAt (fun t => R.action (Function.update ℓ k (ℓ k + t)) / (8 * π * G) +
      Sm (Function.update ℓ k (ℓ k + t))) 0 0 ↔
      ∑ h, R.dArea h k ℓ * R.δ h ℓ = -(8 * π * G) * T := by
  have hd := ((regge_eom R ℓ hℓ k).div_const (8 * π * G)).add hm
  have h8 : 8 * π * G ≠ 0 := by have := Real.pi_pos; positivity
  set X := ∑ h, R.dArea h k ℓ * R.δ h ℓ
  constructor
  · intro hs
    have h0 : X / (8 * π * G) + T = 0 := hd.unique hs
    have : X = -(8 * π * G) * T := by
      field_simp at h0; linarith
    exact this
  · intro he
    have : X / (8 * π * G) + T = 0 := by rw [he]; field_simp; ring
    rwa [this] at hd

end ReggeDyn

/-! ### Areas of real triangles

Heron's formula is differentiable exactly where `Regge4` now asks for it, and cannot be where
the earlier, unrestricted definition asked for it. -/

/-- 16·(area)² of a triangle with side lengths ℓ. -/
def heronSq (ℓ : Fin 3 → ℝ) : ℝ :=
  2 * (ℓ 0 ^ 2 * ℓ 1 ^ 2 + ℓ 1 ^ 2 * ℓ 2 ^ 2 + ℓ 2 ^ 2 * ℓ 0 ^ 2)
    - (ℓ 0 ^ 4 + ℓ 1 ^ 4 + ℓ 2 ^ 4)

/-- Heron's formula. -/
noncomputable def heronArea (ℓ : Fin 3 → ℝ) : ℝ := Real.sqrt (heronSq ℓ) / 4

/-- Side lengths of nondegenerate triangles: the three strict triangle inequalities. -/
def triangleLengths : Set (Fin 3 → ℝ) :=
  {ℓ | ℓ 0 < ℓ 1 + ℓ 2 ∧ ℓ 1 < ℓ 2 + ℓ 0 ∧ ℓ 2 < ℓ 0 + ℓ 1}

theorem triangleLengths_open : IsOpen triangleLengths := by
  have h : ∀ i j k : Fin 3, IsOpen {ℓ : Fin 3 → ℝ | ℓ i < ℓ j + ℓ k} := fun i j k =>
    isOpen_lt (continuous_apply i) ((continuous_apply j).add (continuous_apply k))
  exact (h 0 1 2).inter ((h 1 2 0).inter (h 2 0 1))

theorem heronSq_pos {ℓ : Fin 3 → ℝ} (h : ℓ ∈ triangleLengths) : 0 < heronSq ℓ := by
  obtain ⟨h0, h1, h2⟩ := h
  have e : heronSq ℓ = (ℓ 0 + ℓ 1 + ℓ 2) * (ℓ 1 + ℓ 2 - ℓ 0) * (ℓ 2 + ℓ 0 - ℓ 1)
      * (ℓ 0 + ℓ 1 - ℓ 2) := by unfold heronSq; ring
  rw [e]
  have a0 : 0 < ℓ 1 + ℓ 2 - ℓ 0 := by linarith
  have a1 : 0 < ℓ 2 + ℓ 0 - ℓ 1 := by linarith
  have a2 : 0 < ℓ 0 + ℓ 1 - ℓ 2 := by linarith
  have a3 : 0 < ℓ 0 + ℓ 1 + ℓ 2 := by linarith
  positivity

/-- ∂A/∂ℓ_k = ℓ_k (|ℓ|² − 2ℓ_k²) / (2√(16A²)). -/
noncomputable def dHeronArea (k : Fin 3) (ℓ : Fin 3 → ℝ) : ℝ :=
  ℓ k * (ℓ 0 ^ 2 + ℓ 1 ^ 2 + ℓ 2 ^ 2 - 2 * ℓ k ^ 2) / (2 * Real.sqrt (heronSq ℓ))

/-- On nondegenerate triangles the area is differentiable in every edge length. -/
theorem hasDerivAt_heronArea (k : Fin 3) (ℓ : Fin 3 → ℝ) (h : ℓ ∈ triangleLengths) :
    HasDerivAt (fun t => heronArea (Function.update ℓ k (ℓ k + t))) (dHeronArea k ℓ) 0 := by
  have hpos := heronSq_pos h
  have hsq : HasDerivAt (fun t => heronSq (Function.update ℓ k (ℓ k + t)))
      (4 * ℓ k * (ℓ 0 ^ 2 + ℓ 1 ^ 2 + ℓ 2 ^ 2 - 2 * ℓ k ^ 2)) 0 := by
    have key : ∀ x S P : ℝ, HasDerivAt
        (fun t : ℝ => 2 * ((x + t) ^ 2 * S + P) - ((x + t) ^ 4 + (S ^ 2 - 2 * P)))
        (4 * x * (S - x ^ 2)) 0 := by
      intro x S P
      have hx : HasDerivAt (fun t : ℝ => x + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add x
      have := ((((hx.pow 2).mul_const S).add_const P).const_mul 2).sub
        ((hx.pow 4).add_const (S ^ 2 - 2 * P))
      convert this using 1
      norm_num; ring
    fin_cases k
    · convert key (ℓ 0) (ℓ 1 ^ 2 + ℓ 2 ^ 2) (ℓ 1 ^ 2 * ℓ 2 ^ 2) using 1
      · funext t; simp [heronSq]; ring
      · simp only [Fin.zero_eta]; ring
    · convert key (ℓ 1) (ℓ 2 ^ 2 + ℓ 0 ^ 2) (ℓ 2 ^ 2 * ℓ 0 ^ 2) using 1
      · funext t; simp [heronSq]; ring
      · simp only [Fin.mk_one]; ring
    · convert key (ℓ 2) (ℓ 0 ^ 2 + ℓ 1 ^ 2) (ℓ 0 ^ 2 * ℓ 1 ^ 2) using 1
      · funext t; simp [heronSq]; ring
      · simp only [Fin.reduceFinMk]; ring
  have h0 : heronSq (Function.update ℓ k (ℓ k + 0)) = heronSq ℓ := by simp
  have := (hsq.sqrt (by rw [h0]; exact hpos.ne')).div_const 4
  unfold heronArea
  convert this using 1
  rw [h0]; unfold dHeronArea
  have hs : Real.sqrt (heronSq ℓ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp

/-- Why `Regge4` needs `admissible`: no function that gives the correct area on nondegenerate
    triangles is differentiable at every edge-length assignment. It already fails for sides
    1, 1, c as c → 2, where the slope of the area is infinite. -/
theorem heron_no_global_derivative :
    ¬ ∃ A : (Fin 3 → ℝ) → ℝ, (∀ ℓ ∈ triangleLengths, A ℓ = heronArea ℓ) ∧
      ∀ k ℓ, DifferentiableAt ℝ (fun t => A (Function.update ℓ k (ℓ k + t))) 0 := by
  rintro ⟨A, hA, hd⟩
  set f : ℝ → ℝ := fun t => A (Function.update ![1, 1, 2] 2 ((![1, 1, 2] : Fin 3 → ℝ) 2 + t))
    with hf
  have hfd : DifferentiableAt ℝ f 0 := hd 2 ![1, 1, 2]
  set g : ℝ → ℝ := fun t => -(t * ((2 + t) ^ 2 * (4 + t))) / 16 with hg
  have hev : (fun t => f t ^ 2) =ᶠ[𝓝[<] 0] g := by
    have : Set.Ioo (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with t ht
    obtain ⟨h1, h2⟩ := ht
    have hmem : Function.update ![1, 1, 2] 2 ((![1, 1, 2] : Fin 3 → ℝ) 2 + t)
        ∈ triangleLengths := by
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
    have hp := heronSq_pos hmem
    simp only [hf, hg]
    rw [hA _ hmem, heronArea, div_pow, Real.sq_sqrt hp.le]
    simp [heronSq]; ring
  have hgd : HasDerivAt g (-1) 0 := by
    have hx : HasDerivAt (fun t : ℝ => 2 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 2
    have hy : HasDerivAt (fun t : ℝ => 4 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 4
    have := (((hasDerivAt_id' (0 : ℝ)).mul ((hx.pow 2).mul hy)).neg).div_const 16
    convert this using 1
    norm_num
  have hf0 : f 0 ^ 2 = g 0 := by
    have l1 : Tendsto (fun t => f t ^ 2) (𝓝[<] 0) (𝓝 (f 0 ^ 2)) :=
      (hfd.continuousAt.pow 2).tendsto.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto g (𝓝[<] 0) (𝓝 (g 0)) :=
      hgd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (l1.congr' hev) l2
  have hf00 : f 0 = 0 := by
    have : f 0 ^ 2 = 0 := by rw [hf0]; simp [hg]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have h1 : HasDerivWithinAt (fun t => f t ^ 2) 0 (Set.Iio 0) 0 := by
    have := (hfd.hasDerivAt.pow 2).hasDerivWithinAt (s := Set.Iio 0)
    convert this using 1
    simp [hf00]
  have h2 : HasDerivWithinAt (fun t => f t ^ 2) (-1) (Set.Iio 0) 0 :=
    hgd.hasDerivWithinAt.congr_of_eventuallyEq hev hf0
  have := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ h1 h2
  norm_num at this

/-! ## §19 Matter: lattice Dirac fermions on the truss (1+1D)

Real (Majorana) gamma matrices. The Clifford algebra makes the Dirac operator square to the
mass shell, so Dirac matter obeys E² = p² + m² and therefore v ≤ c (§11). On the lattice the
naive derivative produces a spurious "doubler" mode, removed by a Wilson term. Hopping
across a strut picks up the strut's U(1) phase, gauge-invariantly. -/

def γ0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def γ1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

theorem clifford_algebra :
    γ0 * γ0 = 1 ∧ γ1 * γ1 = -1 ∧ γ0 * γ1 + γ1 * γ0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [γ0, γ1, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Dirac operator squares to the mass shell: (Eγ⁰ − pγ¹)² = (E² − p²)·1. -/
theorem dirac_square (E p : ℝ) :
    (E • γ0 - p • γ1) * (E • γ0 - p • γ1) = (E ^ 2 - p ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [γ0, γ1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

open Matrix in
/-- Every nonzero solution of the Dirac equation (Eγ⁰ − pγ¹)u = m u is on shell: E² = p² + m². -/
theorem dirac_on_shell (E p m : ℝ) (u : Fin 2 → ℝ) (hu : u ≠ 0)
    (hD : (E • γ0 - p • γ1) *ᵥ u = m • u) : E ^ 2 = p ^ 2 + m ^ 2 := by
  have h2 : (E • γ0 - p • γ1) *ᵥ ((E • γ0 - p • γ1) *ᵥ u) = (m ^ 2) • u := by
    rw [hD, Matrix.mulVec_smul, hD, smul_smul, sq]
  rw [Matrix.mulVec_mulVec, dirac_square, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  have h3 : (E ^ 2 - p ^ 2 - m ^ 2) • u = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h | h
  · linarith
  · exact absurd h hu

/-- Fermion doubling: the naive lattice momentum sin(ka)/a vanishes at the zone edge ka = π,
    so the naive lattice fermion has a second massless particle. -/
theorem naive_fermion_doubler (a : ℝ) : Real.sin π / a = 0 := by simp

/-- Wilson's fix: adding (r/a)(1 − cos ka) to the mass leaves the physical mode (ka = 0)
    untouched and gives the doubler mass m + 2r/a, which diverges as a → 0. -/
theorem wilson_mass (m r a : ℝ) :
    m + r / a * (1 - Real.cos 0) = m ∧ m + r / a * (1 - Real.cos π) = m + 2 * r / a := by
  constructor
  · simp
  · rw [Real.cos_pi]; ring

/-- Gauge-covariant hopping: ψ̄_x U_xy ψ_y carries phase −φ_x + a_xy + φ_y. A gauge
    transformation φ ↦ φ + θ, a_xy ↦ a_xy + θ_x − θ_y leaves it unchanged, so matter couples
    to the strut field of §15 consistently. -/
theorem hopping_gauge_invariant (φx φy axy θx θy : ℝ) :
    -(φx + θx) + (axy + θx - θy) + (φy + θy) = -φx + axy + φy := by ring

/-! ## §20 Quantum states and operators

States are density matrices ρ on a finite Hilbert space (a truncated truss), and observables
are Hermitian operators. Unitary evolution preserves probability, and expectation values are
real. The Kogut–Susskind plaquette operator 2 − W − W† is a genuine observable. Local
operations on one end of an entangled strut cannot change the other end's state: ER=EPR
bridges carry no signal. Unknown states cannot be copied. -/

section QuantumStates
open Matrix

/-- Unitary evolution preserves total probability. -/
theorem unitary_preserves_trace {n : Type*} [Fintype n] [DecidableEq n]
    (U ρ : Matrix n n ℂ) (hU : Uᴴ * U = 1) : (U * ρ * Uᴴ).trace = ρ.trace := by
  rw [Matrix.trace_mul_cycle, hU, one_mul]

/-- Expectation values tr(ρH) of observables in Hermitian states are real. -/
theorem expectation_real {n : Type*} [Fintype n] (ρ H : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) (hH : H.IsHermitian) : star (ρ * H).trace = (ρ * H).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, hH.eq,
    Matrix.trace_mul_comm]

/-- The Kogut–Susskind plaquette operator 2 − W − W† is Hermitian for any W. -/
theorem ks_operator_hermitian {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    (1 + 1 - W - Wᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose]
  abel

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

/-- Bob's reduced state: partial trace over Alice. -/
def reducedB (ρ : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ a, ρ (a, b) (a, b')

/-- Alice applies a unitary U to her end only: ρ ↦ (U ⊗ 1) ρ (U ⊗ 1)†. -/
def localA (U : Matrix A A ℂ) (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun x y => ∑ a1, ∑ a2, U x.1 a1 * ρ (a1, x.2) (a2, y.2) * star (U y.1 a2)

omit [Fintype B] in
/-- No-signaling: nothing Alice does locally changes Bob's state. Entanglement across a
    strut (an ER=EPR bridge) cannot carry a message; a classical channel is required. -/
theorem no_signaling (U : Matrix A A ℂ) (hU : Uᴴ * U = 1) (ρ : Matrix (A × B) (A × B) ℂ) :
    reducedB (localA U ρ) = reducedB ρ := by
  ext b b'
  simp only [reducedB, localA]
  have hcol : ∀ a1 a2 : A, ∑ a, U a a1 * star (U a a2) = if a2 = a1 then 1 else 0 := by
    intro a1 a2
    have := congrFun (congrFun hU a2) a1
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  calc ∑ a, ∑ a1, ∑ a2, U a a1 * ρ (a1, b) (a2, b') * star (U a a2)
      = ∑ a1, ∑ a2, (∑ a, U a a1 * star (U a a2)) * ρ (a1, b) (a2, b') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a1, ρ (a1, b) (a1, b') := by
        refine Finset.sum_congr rfl fun a1 _ => ?_
        simp_rw [hcol, ite_mul, one_mul, zero_mul]
        simp

/-- No-cloning core: a cloner must preserve overlaps and square them, ⟨ψ|φ⟩ = ⟨ψ|φ⟩², so it
    can only copy states that are identical or orthogonal. -/
theorem no_cloning (z : ℂ) (h : z = z ^ 2) : z = 0 ∨ z = 1 := by
  have : z * (1 - z) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · right; linear_combination -h1

end QuantumStates

/-! ## §21 Corrected QTS claims

The corrected form of each QTS page claim that failed: throat stability, vacuum prestress,
RG sign, the node Hamiltonian and the light-speed ceiling. -/

/-- §05: the strut indicator constraint s² − s = 0 forces s ∈ {0, 1}. -/
theorem strut_indicator (s : ℝ) : s ^ 2 - s = 0 ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h
    have : s * (s - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Saddle-node values. A = 0.6, r₀ = 1 gives k_c = 27A/(4r₀³) = 4.05 and
    r_c = 2r₀/3. -/
theorem saddle_node_values : (27 : ℝ) * 0.6 / (4 * 1 ^ 3) = 4.05 ∧ (2 : ℝ) * 1 / 3 = 2 / 3 := by
  norm_num

/-- §08: the chirp phase φ(t) = 2π(f₀t + (f₁ − f₀)t²/(2T)) has instantaneous frequency
    φ′/(2π) = f₀ + (f₁ − f₀)t/T. -/
theorem chirp_frequency (f₀ f₁ T t : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun s => 2 * π * (f₀ * s + (f₁ - f₀) * s ^ 2 / (2 * T)))
      (2 * π * (f₀ + (f₁ - f₀) * t / T)) t := by
  have h := (((hasDerivAt_id' t).const_mul f₀).add
    (((hasDerivAt_pow 2 t).const_mul (f₁ - f₀)).div_const (2 * T))).const_mul (2 * π)
  convert h using 1
  push_cast; field_simp

/-- …and it reaches f₁ exactly at t = T. -/
theorem chirp_reaches_f1 (f₀ f₁ T : ℝ) (hT : T ≠ 0) : f₀ + (f₁ - f₀) * T / T = f₁ := by
  field_simp; ring

/-- §10: positive tension rings. A clamped strut with L = 1 m, τ = 10⁶ N, μ = 10⁻² kg/m has
    fundamental f₁ = (1/2L)√(τ/μ) = 5000 Hz. -/
theorem strut_fundamental : 1 / (2 * 1) * Real.sqrt (10 ^ 6 / (1 / 100)) = (5000 : ℝ) := by
  have : (10 : ℝ) ^ 6 / (1 / 100) = 10000 ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]; norm_num

/-- Negative tension cannot ring. With τ < 0, μω² = τk² has no real ω for any k ≠ 0,
    so the f_n spectrum does not exist for negative-tension throats. -/
theorem negative_tension_no_modes (μ τ k : ℝ) (hμ : 0 < μ) (hτ : τ < 0) (hk : k ≠ 0) :
    ¬ ∃ ω : ℝ, μ * ω ^ 2 = τ * k ^ 2 := by
  rintro ⟨ω, h⟩
  have hk2 : 0 < k ^ 2 := by positivity
  nlinarith [sq_nonneg ω, mul_pos hμ hk2]

/-- Instead each mode grows exponentially, at rate s = k√(−τ/μ): μs² = −τk² > 0.
    A negative-tension throat exists only while the magnetic well (k_mag > k_c, §7) holds
    it. When the well fails, s sets the collapse time τ_collapse ~ 1/s, and the chirp comes
    from the surrounding positive-tension lattice ringing down. -/
theorem negative_tension_grows (μ τ k : ℝ) (hμ : 0 < μ) (hτ : τ < 0) :
    μ * (k * Real.sqrt (-τ / μ)) ^ 2 = -τ * k ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hμ.le)]
  field_simp

/-- Vacuum prestress (the observed "dark energy"): strut tension is negative pressure, p = −τ. Acceleration needs
    ρ + 3p < 0, which is τ > ρ/3: positive mean tension, not ⟨τ⟩ < 0. -/
theorem acceleration_needs_positive_tension (ρ τ : ℝ) :
    ρ + 3 * (-τ) < 0 ↔ ρ / 3 < τ := by
  constructor <;> intro h <;> linarith

/-- With ρ > 0, negative mean tension always decelerates the expansion. -/
theorem negative_tension_decelerates (ρ τ : ℝ) (hρ : 0 < ρ) (hτ : τ < 0) :
    0 < ρ + 3 * (-τ) := by linarith

/-- RG sign: with μ dΔ/dμ = −bΔ (b > 0), Δ = Δ₀e^{−bt} blows up as μ → 0, so anisotropy
    would be relevant, contradicting GRB and GW170817 bounds. The correct law is
    μ dΔ/dμ = +bΔ (`rg_irrelevant`). -/
theorem rg_wrong_sign_grows (Δ₀ b : ℝ) (hΔ : 0 < Δ₀) (hb : 0 < b) :
    Tendsto (fun t => Δ₀ * Real.exp (-b * t)) atBot atTop := by
  have h1 : Tendsto (fun t : ℝ => -b * t) atBot atTop :=
    tendsto_id.const_mul_atBot_of_neg (by linarith)
  exact (Real.tendsto_exp_atTop.comp h1).const_mul_atTop hΔ

/-- Node Hamiltonian: κ(Û − 1) is not Hermitian (take Û = i), so it is not an energy.
    The correct plaquette term is −κ(Ŵ_p + Ŵ_p† − 2) (`ks_operator_hermitian`, §20). -/
theorem naive_hamiltonian_not_hermitian :
    ¬ ((Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) - 1).IsHermitian := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.conjTranspose_apply] at h00
  have := congrArg Complex.im h00
  simp at this
  norm_num at this

/-- Strut tension is negative energy exactly when T > μc². A strut has energy density μc²
    and axial stress −T. An observer moving along it at speed βc measures energy density
    γ²(μc² − β²T). Some subluminal observer sees it negative iff T > μc². This is the
    null-energy violation a traversable throat needs. -/
theorem strut_negative_energy_iff (μ T c : ℝ) (hμ : 0 < μ) (hc : 0 < c) :
    (∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ μ * c ^ 2 - s * T < 0) ↔ μ * c ^ 2 < T := by
  have hm : 0 < μ * c ^ 2 := by positivity
  constructor
  · rintro ⟨s, hs0, hs1, h⟩
    by_contra hT
    push Not at hT
    rcases le_or_gt 0 T with hT0 | hT0
    · nlinarith [mul_le_mul_of_nonneg_right hs1.le hT0]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0 hT0.le]
  · intro hT
    have hTpos : 0 < T := by linarith
    refine ⟨(μ * c ^ 2 + T) / (2 * T), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · have : (μ * c ^ 2 + T) / (2 * T) * T = (μ * c ^ 2 + T) / 2 := by field_simp
      rw [this]; linarith

/-- Tension-dominated struts and vacuum prestress are the same condition. A network of 1D struts (length n
    per volume, mass per length μ, tension T) has ρ = nμc² and isotropic pressure p = −nT/3.
    It accelerates expansion iff T > μc², exactly when each strut carries negative energy
    (`strut_negative_energy_iff`). The cost: free transverse waves on such a strut would
    travel at √(T/μ) > c, so its transverse modes must be frozen (held by the k_mag well),
    and Ford–Roman (§6) limits how much negative energy can persist on cosmic timescales. -/
theorem strut_network_acceleration (n μ T c : ℝ) (hn : 0 < n) (hμ : 0 < μ) :
    n * μ * c ^ 2 + 3 * (-(n * T / 3)) < 0 ↔ c ^ 2 < T / μ := by
  rw [lt_div_iff₀ hμ]
  constructor <;> intro h <;> nlinarith

/-! ## §22 Planck triangles: the bridge to quantum gravity

In 3+1D curvature lives on triangles. Quantize their areas in Planck units, A_h = n_h ℓ_p²
(n_h ∈ ℕ). Because ℓ_p² = ħG/c³, the Regge action over ħ is then a pure number,
Σ n_h δ_h/(8π): ħ is absorbed into counting triangles. Geometry is a quantum state |n⟩, area
is a Hermitian operator with gap ℓ_p², and the sum over histories is a finite sum of unit
phases. Area and deficit angle are conjugate (S = Σ A δ/(8πG)); classical Regge solutions
(§18) are the stationary points of the phase. Compare loop quantum gravity and spin foams. -/

/-- With Planck triangles, S_Regge/ħ = Σ n_h δ_h/(8π): dimensionless, no free ħ. -/
theorem planck_triangle_action {H : Type*} [Fintype H] (n : H → ℕ) (δ : H → ℝ) :
    K.c ^ 3 / (8 * π * K.G) * (∑ h, (n h : ℝ) * lp2 K * δ h) / K.ħ =
      ∑ h, (n h : ℝ) * δ h / (8 * π) := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos; have := Real.pi_pos
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold lp2; field_simp

/-- Area gap: every nonzero Planck triangle has area ≥ ℓ_p². Nothing is smaller. -/
theorem area_gap (n : ℕ) (hn : n ≠ 0) : lp2 K ≤ n * lp2 K := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  nlinarith [lp2_pos K]

/-- Area operator on one triangle with labels n = 0, …, N−1: Â|n⟩ = n ℓ_p² |n⟩. -/
noncomputable def areaOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j => (((j : ℕ) : ℝ) * lp2 K : ℂ)

theorem areaOp_hermitian (N : ℕ) : (areaOp K N).IsHermitian := by
  unfold areaOp Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext j; simp

open Matrix in
/-- Each label state is an area eigenstate with eigenvalue n ℓ_p². -/
theorem areaOp_eigen (N : ℕ) (j : Fin N) :
    areaOp K N *ᵥ Pi.single j 1 = (((j : ℕ) : ℝ) * lp2 K : ℂ) • Pi.single j 1 := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [areaOp, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply]
  · simp [areaOp, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, hij]

/-- On a finite truss the sum over Planck-triangle histories is finite and bounded by the
    number of histories: each contributes a unit phase e^{iS/ħ}, and no triangle is smaller
    than ℓ_p², so there is no ultraviolet divergence. -/
theorem path_integral_bounded {Hist : Type*} [Fintype Hist] (S : Hist → ℝ) :
    ‖∑ x, Complex.exp (S x * Complex.I)‖ ≤ Fintype.card Hist := by
  calc ‖∑ x, Complex.exp (S x * Complex.I)‖
      ≤ ∑ x, ‖Complex.exp (S x * Complex.I)‖ := norm_sum_le _ _
    _ = Fintype.card Hist := by simp [Complex.norm_exp_ofReal_mul_I]

/-! ## §23 Quantum struts (quantum graphity)

Each strut is a qubit: |0⟩ absent, |1⟩ present. The strut-number operator N̂ = |1⟩⟨1| is the
quantum version of the page's indicator s_e (N̂² = N̂ replaces s² = s). A flip operator X̂
creates and destroys struts, and H_e = ε N̂ + g X̂ is a Hermitian strut Hamiltonian: struts
appear and disappear by dynamics, not by hand. Compare Konopka–Markopoulou–Smolin. -/

def strutN : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
def strutX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- N̂ is a Hermitian projector: the quantum strut indicator, N̂² = N̂. -/
theorem strutN_projector : strutN * strutN = strutN ∧ strutN.IsHermitian := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [strutN, Matrix.mul_apply, Fin.sum_univ_two]
  · unfold Matrix.IsHermitian
    ext i j; fin_cases i <;> fin_cases j <;> simp [strutN, Matrix.conjTranspose_apply]

/-- X̂ swaps present and absent: X̂ N̂ X̂ = 1 − N̂. -/
theorem strut_flip : strutX * strutN * strutX = 1 - strutN := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [strutX, strutN, Matrix.mul_apply, Fin.sum_univ_two]

/-- The strut Hamiltonian ε N̂ + g X̂ is Hermitian for real ε, g. -/
theorem strut_hamiltonian_hermitian (ε g : ℝ) :
    ((ε : ℂ) • strutN + (g : ℂ) • strutX).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [strutN, strutX, Matrix.conjTranspose_apply]

/-- The plaquette energy vanishes exactly on flat panels (cos Φ = 1). -/
theorem ks_energy_zero_iff (Φ : ℝ) : ksEnergy Φ = 0 ↔ Real.cos Φ = 1 := by
  unfold ksEnergy; constructor <;> intro h <;> linarith

/-! ## §24 Stars: hydrostatic equilibrium

A star is a compaction held up by pressure against its own gravity:
dP/dr = −G M(r) ρ / r². For uniform density ρ and radius R, M(r) = (4/3)πρr³ and the exact
solution is P(r) = (2π/3)Gρ²(R² − r²). It vanishes at the surface and peaks at the centre
at P_c = 3GM²/(8πR⁴). A compaction whose radius falls to 2GM/c² becomes a black hole (§12). -/

theorem uniform_star (G ρ R r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x => 2 * π / 3 * G * ρ ^ 2 * (R ^ 2 - x ^ 2))
      (-(G * (4 / 3 * π * ρ * r ^ 3) * ρ / r ^ 2)) r := by
  have := ((hasDerivAt_pow 2 r).const_sub (R ^ 2)).const_mul (2 * π / 3 * G * ρ ^ 2)
  convert this using 1
  push_cast; field_simp; ring

theorem uniform_star_surface (G ρ R : ℝ) : 2 * π / 3 * G * ρ ^ 2 * (R ^ 2 - R ^ 2) = 0 := by
  ring

/-- Central pressure in terms of total mass: P_c = 3GM²/(8πR⁴). -/
theorem central_pressure (G ρ R : ℝ) (_hR : R ≠ 0) :
    2 * π / 3 * G * ρ ^ 2 * (R ^ 2 - 0 ^ 2) =
      3 * G * (4 / 3 * π * ρ * R ^ 3) ^ 2 / (8 * π * R ^ 4) := by
  have := Real.pi_pos
  field_simp; ring

/-! ## §25 The quantum truss: one Hamiltonian for geometry, gauge and matter

The bridge from quantum theory to QTS. The full state of a finite truss is one vector in one
Hilbert space: strut qubits (§23) ⊗ Planck-triangle labels (§22) ⊗ gauge and matter modes.
It evolves under H = H_geometry + H_gauge + H_matter. Each piece is Hermitian, so H is too.
Evolution is unitary, so probability is conserved (§20). If the evolution commutes with H,
energy is conserved. And the state space grows exponentially with the truss. -/

section QuantumTruss
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- The total truss Hamiltonian is Hermitian whenever its parts are. -/
theorem truss_hamiltonian_hermitian (Hgeo Hgauge Hmat : Matrix n n ℂ)
    (h1 : Hgeo.IsHermitian) (h2 : Hgauge.IsHermitian) (h3 : Hmat.IsHermitian) :
    (Hgeo + Hgauge + Hmat).IsHermitian :=
  (h1.add h2).add h3

/-- Energy conservation. If the evolution U is unitary and commutes with H, the expected
    energy tr(ρH) is unchanged by ρ ↦ UρU†. -/
theorem truss_energy_conserved (U H ρ : Matrix n n ℂ) (hU : Uᴴ * U = 1)
    (hc : U * H = H * U) : (U * ρ * Uᴴ * H).trace = (ρ * H).trace := by
  have hconj : Uᴴ * H * U = H := by
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  calc (U * ρ * Uᴴ * H).trace = (U * (ρ * Uᴴ * H)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (ρ * Uᴴ * H * U).trace := by
        rw [Matrix.trace_mul_comm]
    _ = (ρ * (Uᴴ * H * U)).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * H).trace := by rw [hconj]

end QuantumTruss

/-- State-space size: E strut qubits and H triangles with N area labels each give a basis of
    2^E · N^H states, so a classical description needs exponentially many amplitudes. -/
theorem twin_state_space_size (E H N : ℕ) :
    Fintype.card ((Fin E → Fin 2) × (Fin H → Fin N)) = 2 ^ E * N ^ H := by
  simp [Fintype.card_prod]

set_option exponentiation.threshold 400 in
theorem qubits_outgrow_atoms : (10 : ℕ) ^ 80 < 2 ^ 300 := by norm_num

/-! ## §26 Schrödinger dynamics, derived

§20 and §25 took a unitary U as given. Here it is derived: for any Hermitian truss
Hamiltonian H, the evolution U(t) = exp(−iHt) is unitary and commutes with H. So probability
and energy are conserved for all t. Nothing is assumed beyond Hermiticity. -/

section Schrodinger
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Time evolution U(t) = exp(−iHt). -/
noncomputable def evolve (t : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp ((-(t : ℂ) * Complex.I) • H)

/-- U(t) is unitary for every Hermitian H and every t. -/
theorem evolve_unitary (t : ℝ) (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    (evolve t H)ᴴ * evolve t H = 1 := by
  unfold evolve
  set A := (-(t : ℂ) * Complex.I) • H with hAdef
  have hA : Aᴴ = -A := by
    rw [hAdef, Matrix.conjTranspose_smul, hH.eq, ← neg_smul]
    congr 1
    apply Complex.ext <;> simp
  rw [← Matrix.exp_conjTranspose, hA,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl A).neg_left), neg_add_cancel,
    NormedSpace.exp_zero]

/-- U(t) commutes with H. -/
theorem evolve_commute (t : ℝ) (H : Matrix n n ℂ) : Commute H (evolve t H) :=
  ((Commute.refl H).smul_right _).exp_right

/-- Probability is conserved: tr(U ρ U†) = tr ρ. -/
theorem schrodinger_probability (t : ℝ) (H ρ : Matrix n n ℂ) (hH : H.IsHermitian) :
    (evolve t H * ρ * (evolve t H)ᴴ).trace = ρ.trace :=
  unitary_preserves_trace _ _ (evolve_unitary t H hH)

/-- Energy is conserved: tr(U ρ U† H) = tr(ρ H) for all t. -/
theorem schrodinger_energy (t : ℝ) (H ρ : Matrix n n ℂ) (hH : H.IsHermitian) :
    (evolve t H * ρ * (evolve t H)ᴴ * H).trace = (ρ * H).trace :=
  truss_energy_conserved _ _ _ (evolve_unitary t H hH) (evolve_commute t H).eq.symm

end Schrodinger

/-! ## §27 Consistency: every structure has a model

A theorem whose hypotheses can never hold is vacuously true. These instances show that each
QTS structure can be satisfied, so the theorems above say something. -/

/-- Real SI constants satisfy `Consts`. -/
noncomputable def SI : Consts :=
  ⟨299792458, 6.67430e-11, 1.054571817e-34, by norm_num, by norm_num, by norm_num⟩

/-- The surface of a regular tetrahedron: 4 vertices, 4 equilateral faces (angles π/3);
    face f has the three vertices other than f. -/
noncomputable def tetSurface : FlatTriangulation (Fin 4) (Fin 4) where
  corner f i := f.succAbove i
  angle _ _ := π / 3
  angle_sum _ := by simp; ring

/-- Discrete Gauss–Bonnet on an actual surface: the tetrahedron's total curvature is
    4π = 2π·χ(sphere). -/
theorem tetSurface_total_curvature : ∑ v, tetSurface.deficit v = 4 * π := by
  rw [tetSurface.gauss_bonnet 6 (by simp)]
  simp; ring

/-- A curved 3+1D Regge model satisfying Schläfli: one edge, one hinge, area = ℓ, constant
    deficit δ₀ ≠ 0. -/
noncomputable def toyRegge (δ₀ : ℝ) : Regge4 (Fin 1) (Fin 1) where
  admissible := Set.univ
  admissible_open := isOpen_univ
  area _ ℓ := ℓ 0
  dArea _ _ _ := 1
  δ _ _ := δ₀
  dδ _ _ _ := 0
  hasDerivArea h k ℓ _ := by
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    simp only [Function.update_self]
    exact (hasDerivAt_id' 0).const_add _
  hasDerivδ _ _ _ _ := hasDerivAt_const _ _
  schlafli _ _ _ := by simp

/-- The Regge equation of motion is non-vacuous: in the toy model ∂S/∂ℓ = δ₀. -/
theorem toyRegge_eom (δ₀ : ℝ) (ℓ : Fin 1 → ℝ) :
    HasDerivAt (fun t => (toyRegge δ₀).action (Function.update ℓ 0 (ℓ 0 + t))) δ₀ 0 := by
  have := regge_eom (toyRegge δ₀) ℓ (Set.mem_univ _) 0
  simpa [toyRegge] using this

open Matrix in
/-- The Dirac equation has nonzero solutions: E = m = 1, p = 0, u = (1, 1). -/
theorem dirac_solution_exists :
    ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ ((1 : ℝ) • γ0 - (0 : ℝ) • γ1) *ᵥ u = (1 : ℝ) • u := by
  refine ⟨![1, 1], ?_, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  · ext i; fin_cases i <;> simp [γ0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]


/-- A Regge model with 3 edges and 2 hinges in which Schläfli's identity holds by genuine
    cancellation between hinges (equal areas, opposite deficit variations), unlike `toyRegge`
    where it holds for a single term. Non-vacuity only: not a triangulation of anything. -/
noncomputable def multiRegge (δ₀ δ₁ : ℝ) : Regge4 (Fin 3) (Fin 2) where
  admissible := Set.univ
  admissible_open := isOpen_univ
  area _ ℓ := ℓ 0 + ℓ 1
  dArea _ k _ := if k = 0 ∨ k = 1 then 1 else 0
  δ h ℓ := if h = 0 then δ₀ + (ℓ 0 - ℓ 1) else δ₁ - (ℓ 0 - ℓ 1)
  dδ h k _ := if h = 0 then (if k = 0 then 1 else if k = 1 then -1 else 0)
    else (if k = 0 then -1 else if k = 1 then 1 else 0)
  hasDerivArea _ k ℓ _ := by
    fin_cases k
    · have h1 : HasDerivAt (fun t : ℝ => (ℓ 0 + t) + ℓ 1) (1 + 0) 0 :=
        ((hasDerivAt_id' (0:ℝ)).const_add (ℓ 0)).add (hasDerivAt_const (0:ℝ) (ℓ 1))
      convert h1 using 1
      · funext t; simp
      · simp
    · have h1 : HasDerivAt (fun t : ℝ => ℓ 0 + (ℓ 1 + t)) (0 + 1) 0 :=
        (hasDerivAt_const (0:ℝ) (ℓ 0)).add ((hasDerivAt_id' (0:ℝ)).const_add (ℓ 1))
      convert h1 using 1
      · funext t; simp
      · simp
    · convert hasDerivAt_const (0:ℝ) (ℓ 0 + ℓ 1) using 1
      · funext t; simp
      · simp
  hasDerivδ h k ℓ _ := by
    fin_cases h <;> fin_cases k
    · have h1 : HasDerivAt (fun t : ℝ => δ₀ + ((ℓ 0 + t) - ℓ 1)) (0 + (1 - 0)) 0 :=
        (hasDerivAt_const (0:ℝ) δ₀).add (((hasDerivAt_id' (0:ℝ)).const_add (ℓ 0)).sub (hasDerivAt_const (0:ℝ) (ℓ 1)))
      convert h1 using 1
      · funext t; simp
      · simp
    · have h1 : HasDerivAt (fun t : ℝ => δ₀ + (ℓ 0 - (ℓ 1 + t))) (0 + (0 - 1)) 0 :=
        (hasDerivAt_const (0:ℝ) δ₀).add ((hasDerivAt_const (0:ℝ) (ℓ 0)).sub ((hasDerivAt_id' (0:ℝ)).const_add (ℓ 1)))
      convert h1 using 1
      · funext t; simp
      · simp
    · convert hasDerivAt_const (0:ℝ) (δ₀ + (ℓ 0 - ℓ 1)) using 1
      · funext t; simp
      · simp
    · have h1 : HasDerivAt (fun t : ℝ => δ₁ - ((ℓ 0 + t) - ℓ 1)) (0 - (1 - 0)) 0 :=
        (hasDerivAt_const (0:ℝ) δ₁).sub (((hasDerivAt_id' (0:ℝ)).const_add (ℓ 0)).sub (hasDerivAt_const (0:ℝ) (ℓ 1)))
      convert h1 using 1
      · funext t; simp
      · simp
    · have h1 : HasDerivAt (fun t : ℝ => δ₁ - (ℓ 0 - (ℓ 1 + t))) (0 - (0 - 1)) 0 :=
        (hasDerivAt_const (0:ℝ) δ₁).sub ((hasDerivAt_const (0:ℝ) (ℓ 0)).sub ((hasDerivAt_id' (0:ℝ)).const_add (ℓ 1)))
      convert h1 using 1
      · funext t; simp
      · simp
    · convert hasDerivAt_const (0:ℝ) (δ₁ - (ℓ 0 - ℓ 1)) using 1
      · funext t; simp
      · simp
  schlafli k ℓ _ := by
    fin_cases k <;> simp [Fin.sum_univ_two]

/-- Edge 2 touches no hinge, so the action does not change when it is varied. (Varying edge 0
    instead picks up both hinges' deficits, which sum to δ₀ + δ₁.) -/
theorem multiRegge_edge2_decouples (δ₀ δ₁ : ℝ) (ℓ : Fin 3 → ℝ) :
    HasDerivAt (fun t => (multiRegge δ₀ δ₁).action (Function.update ℓ 2 (ℓ 2 + t))) 0 0 := by
  have := regge_eom (multiRegge δ₀ δ₁) ℓ (Set.mem_univ _) 2
  convert this using 1
  simp [multiRegge]

/-- A Regge model whose hinge is a real triangle: three edges, area by Heron's formula, defined
    on exactly the nondegenerate triangles. The deficit is a constant δ₀, so Schläfli is
    immediate; a full triangulation with varying deficits still needs the 3D/4D identity. -/
noncomputable def heronRegge (δ₀ : ℝ) : Regge4 (Fin 3) (Fin 1) where
  admissible := triangleLengths
  admissible_open := triangleLengths_open
  area _ ℓ := heronArea ℓ
  dArea _ k ℓ := dHeronArea k ℓ
  δ _ _ := δ₀
  dδ _ _ _ := 0
  hasDerivArea _ k ℓ hℓ := hasDerivAt_heronArea k ℓ hℓ
  hasDerivδ _ _ _ _ := hasDerivAt_const _ _
  schlafli _ _ _ := by simp

/-- The equation of motion on a real triangle: ∂S/∂ℓ_k = (∂A/∂ℓ_k) δ₀. -/
theorem heronRegge_eom (δ₀ : ℝ) (ℓ : Fin 3 → ℝ) (hℓ : ℓ ∈ triangleLengths) (k : Fin 3) :
    HasDerivAt (fun t => (heronRegge δ₀).action (Function.update ℓ k (ℓ k + t)))
      (dHeronArea k ℓ * δ₀) 0 := by
  have := regge_eom (heronRegge δ₀) ℓ hℓ k
  simpa [heronRegge] using this

/-- The domain is not empty: the equilateral triangle is admissible. -/
theorem equilateral_admissible : (fun _ => 1 : Fin 3 → ℝ) ∈ triangleLengths := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ## §28 One truss: gravity, entanglement and mass on a single object

Every earlier section used its own variables. `QTSTruss` bundles one set of joints, one
symmetric strut-weight field, one potential and one mass density, tied by Poisson's
equation. Every gravity and entanglement theorem below is about the same object. -/

structure QTSTruss (V : Type*) [Fintype V] [DecidableEq V] where
  G : ℝ
  G_pos : 0 < G
  w : V → V → ℝ
  w_symm : ∀ x y, w x y = w y x
  w_nonneg : ∀ x y, 0 ≤ w x y
  φ : V → ℝ
  ρ : V → ℝ
  poisson : ∀ x, lap w φ x = 4 * π * G * ρ x

namespace QTSTruss
variable {V : Type*} [Fintype V] [DecidableEq V] (T : QTSTruss V)

noncomputable def entropy (A : Finset V) : ℝ := cutEntropy T.w A
def mass (A : Finset V) : ℝ := ∑ x ∈ A, T.ρ x

theorem gauss (A : Finset V) : boundaryFlux T.w T.φ A = 4 * π * T.G * T.mass A :=
  gauss_law T.G T.w T.w_symm T.φ T.ρ T.poisson A

theorem neutral : T.mass Finset.univ = 0 := by
  unfold mass
  simpa using closed_truss_neutral T.G T.G_pos.ne' T.w T.w_symm T.φ T.ρ T.poisson

/-- What a region holds, its complement owes: M(Aᶜ) = −M(A). -/
theorem mass_compl (A : Finset V) : T.mass Aᶜ = -T.mass A := by
  have h := Finset.sum_add_sum_compl A T.ρ
  have h0 := T.neutral
  unfold mass at *
  linarith

theorem entropy_symm (A : Finset V) : T.entropy Aᶜ = T.entropy A :=
  cut_compl T.w T.w_symm A

theorem entropy_subadd (A B : Finset V) : T.entropy (A ∪ B) ≤ T.entropy A + T.entropy B :=
  cut_subadditive T.w T.w_nonneg A B

theorem mass_bound (A : Finset V) (D : ℝ) (hD : ∀ x y, |T.φ y - T.φ x| ≤ D) :
    |T.mass A| ≤ D * T.entropy A / (4 * π * T.G) :=
  mass_le_entropy T.G T.G_pos T.w T.w_symm T.w_nonneg T.φ T.ρ T.poisson A D hD

/-- The Regge–Newton bridge. Weak-field GR (the Hamiltonian constraint ∫R dV = 16πGM/c²)
    says the Regge curvature Σ_{h∈A} ℓ_h δ_h of a region counts its mass: 8πG·M(A)/c².
    It is taken from GR, not derived from strut mechanics. Given the law, Regge curvature in a region equals 2/c² times the Newtonian flux out of
    it. The law is a hypothesis here, not a Lean proof. -/
theorem regge_newton_bridge (c : ℝ) (curv : Finset V → ℝ)
    (hbridge : ∀ A, curv A = 8 * π * T.G * T.mass A / c ^ 2) (A : Finset V) :
    curv A = 2 * boundaryFlux T.w T.φ A / c ^ 2 := by
  rw [hbridge, T.gauss]; ring

/-- On a closed Newtonian truss, the bridge forces the total Regge curvature to vanish.
    Gauss–Bonnet says a closed 2-sphere carries 4π, so a closed universe cannot be globally
    Newtonian: the weak-field bridge is local, as in GR. -/
theorem bridge_closed_total (c : ℝ) (curv : Finset V → ℝ)
    (hbridge : ∀ A, curv A = 8 * π * T.G * T.mass A / c ^ 2) : curv Finset.univ = 0 := by
  rw [hbridge, T.neutral]; ring

end QTSTruss

/-- A concrete truss: two joints, one strut of weight 1, potentials 0 and 1, G = 1. -/
noncomputable def twoJoint : QTSTruss (Fin 2) where
  G := 1
  G_pos := one_pos
  w _ _ := 1
  w_symm _ _ := rfl
  w_nonneg _ _ := zero_le_one
  φ := ![0, 1]
  ρ := ![1 / (4 * π), -1 / (4 * π)]
  poisson x := by
    have := Real.pi_pos
    fin_cases x <;> simp [lap, Fin.sum_univ_two] <;> field_simp; norm_num

/-! ## §29 Quantum Regge geometry

Basis states |c⟩ are whole truss geometries ℓ(c). The Hamiltonian is H = V + T:
* V = `reggeHamiltonian` is diagonal, with the classical Regge action of ℓ(c) as its entry.
  Using the action as an energy is a modelling choice, not a derivation.
* T is a Hermitian matrix of amplitudes for moves between geometries (e.g. Pachner moves).
  It is an input; nothing here says which T nature uses.

V alone has no dynamics: every sharp geometry is frozen (`regge_diagonal_frozen`). A geometry c
moves as soon as T connects it to some other geometry (`regge_geometry_moves`). That a sharp
state has energy equal to its Regge action (`regge_sharp_energy`) reads back the diagonal of H;
it is not a derivation of classical Regge gravity as a limit. -/

section EvolveDeriv
open Matrix
open scoped Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Schrödinger equation at t = 0: d/dt exp(−iHt) = −iH. -/
theorem hasDerivAt_evolve_zero (H : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => evolve t H) ((-Complex.I) • H) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) ((-Complex.I) • H) (0 : ℝ)
  have e : (fun t : ℝ => evolve t H) =
      fun t : ℝ => NormedSpace.exp (t • ((-Complex.I) • H)) := by
    funext t; unfold evolve; congr 1
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
  rw [e]
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

/-- A state that never changes under exp(−iHt) commutes with H. -/
theorem commute_of_stationary (H ρ : Matrix n n ℂ) (hH : H.IsHermitian)
    (h : ∀ t : ℝ, evolve t H * ρ * (evolve t H)ᴴ = ρ) : H * ρ = ρ * H := by
  have hc : ∀ t : ℝ, evolve t H * ρ = ρ * evolve t H := fun t => by
    calc evolve t H * ρ = evolve t H * ρ * ((evolve t H)ᴴ * evolve t H) := by
          rw [evolve_unitary t H hH, Matrix.mul_one]
      _ = (evolve t H * ρ * (evolve t H)ᴴ) * evolve t H := by simp only [Matrix.mul_assoc]
      _ = ρ * evolve t H := by rw [h t]
  have hd := hasDerivAt_evolve_zero H
  have h1 := hd.mul_const ρ
  have h2 := hd.const_mul ρ
  have e : (fun t : ℝ => evolve t H * ρ) = fun t : ℝ => ρ * evolve t H := funext hc
  rw [e] at h1
  have := h1.unique h2
  rw [Matrix.smul_mul, Matrix.mul_smul] at this
  exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) this

end EvolveDeriv

section QuantumRegge
open Matrix
variable {Ed H Conf : Type*} [Fintype Ed] [Fintype H] [DecidableEq Ed]
  [Fintype Conf] [DecidableEq Conf]

/-- The diagonal part V: the Regge action of each geometry. -/
noncomputable def reggeHamiltonian (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) :
    Matrix Conf Conf ℂ :=
  Matrix.diagonal fun c => (R.action (ℓ c) : ℂ)

/-- The full Hamiltonian H = V + T, with T the amplitudes for moves between geometries. -/
noncomputable def reggeMoveHamiltonian (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) : Matrix Conf Conf ℂ :=
  reggeHamiltonian R ℓ + T

omit [Fintype Conf] in
theorem reggeHamiltonian_hermitian (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) :
    (reggeHamiltonian R ℓ).IsHermitian := by
  unfold reggeHamiltonian Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose]
  congr 1

omit [Fintype Conf] in
theorem reggeMoveHamiltonian_hermitian (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) : (reggeMoveHamiltonian R ℓ T).IsHermitian :=
  (reggeHamiltonian_hermitian R ℓ).add hT

/-- The energy of the sharp geometry |c⟩⟨c| is its Regge action, when moves always change the
    geometry (T c c = 0). True by construction of V. -/
theorem regge_sharp_energy (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) (T : Matrix Conf Conf ℂ)
    (c : Conf) (hT : T c c = 0) :
    (Matrix.single c c (1 : ℂ) * reggeMoveHamiltonian R ℓ T).trace = R.action (ℓ c) := by
  rw [Matrix.trace_single_mul]
  simp [reggeMoveHamiltonian, reggeHamiltonian, hT]

/-- The expected energy tr(ρH) is conserved under exp(−iHt), for all t. -/
theorem quantum_regge_conserved (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) (t : ℝ) (ρ : Matrix Conf Conf ℂ) :
    (evolve t (reggeMoveHamiltonian R ℓ T) * ρ * (evolve t (reggeMoveHamiltonian R ℓ T))ᴴ *
      reggeMoveHamiltonian R ℓ T).trace = (ρ * reggeMoveHamiltonian R ℓ T).trace :=
  schrodinger_energy t _ ρ (reggeMoveHamiltonian_hermitian R ℓ T hT)

/-- Without moves nothing happens: under V alone every sharp geometry is frozen for all time. -/
theorem regge_diagonal_frozen (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) (c : Conf) (t : ℝ) :
    evolve t (reggeHamiltonian R ℓ) * Matrix.single c c (1 : ℂ) *
      (evolve t (reggeHamiltonian R ℓ))ᴴ = Matrix.single c c 1 := by
  have hcomm : Commute (Matrix.single c c (1 : ℂ)) (reggeHamiltonian R ℓ) := by
    unfold reggeHamiltonian
    change _ * _ = _ * _
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; ring
    · simp
  have hU : Commute (Matrix.single c c (1 : ℂ)) (evolve t (reggeHamiltonian R ℓ)) :=
    (hcomm.smul_right _).exp_right
  have hu : evolve t (reggeHamiltonian R ℓ) * (evolve t (reggeHamiltonian R ℓ))ᴴ = 1 :=
    mul_eq_one_comm.mp (evolve_unitary t _ (reggeHamiltonian_hermitian R ℓ))
  rw [← hU.eq, Matrix.mul_assoc, hu, Matrix.mul_one]

/-- With moves geometry evolves: if T connects c to a different geometry d, the sharp geometry
    |c⟩⟨c| does not stay put. -/
theorem regge_geometry_moves (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) (T : Matrix Conf Conf ℂ)
    (hT : T.IsHermitian) (c d : Conf) (hcd : d ≠ c) (hmove : T d c ≠ 0) :
    ∃ t : ℝ, evolve t (reggeMoveHamiltonian R ℓ T) * Matrix.single c c (1 : ℂ) *
      (evolve t (reggeMoveHamiltonian R ℓ T))ᴴ ≠ Matrix.single c c 1 := by
  by_contra hcon
  push Not at hcon
  have h := commute_of_stationary _ _ (reggeMoveHamiltonian_hermitian R ℓ T hT) hcon
  have hdc := congrFun (congrFun h d) c
  simp [Matrix.mul_apply, Matrix.single_apply, reggeMoveHamiltonian, reggeHamiltonian,
    hcd, hcd.symm] at hdc
  exact hmove hdc

end QuantumRegge

/-! ## §30 Schläfli's identity, proved in 2D

In 2D the hinges are vertices (volume 1), and Schläfli says the angle variations sum to
zero. Here that follows from Euclid: along any smooth deformation of a nondegenerate triangle
in the plane, the three angles always sum to π, so their derivatives sum to 0. The 3D and
4D cases remain the structure field of `Regge4`. -/

open EuclideanGeometry in
theorem schlafli_2d (p q r : ℝ → EuclideanSpace ℝ (Fin 2)) (hq : ∀ t, q t ≠ p t)
    (t₀ d₁ d₂ d₃ : ℝ)
    (h₁ : HasDerivAt (fun t => ∠ (p t) (q t) (r t)) d₁ t₀)
    (h₂ : HasDerivAt (fun t => ∠ (q t) (r t) (p t)) d₂ t₀)
    (h₃ : HasDerivAt (fun t => ∠ (r t) (p t) (q t)) d₃ t₀) : d₁ + d₂ + d₃ = 0 := by
  have hsum := (h₁.add h₂).add h₃
  have hπ : HasDerivAt (fun _ : ℝ => π) (d₁ + d₂ + d₃) t₀ := by
    convert hsum using 1
    funext t; simp only [Pi.add_apply]
    exact (angle_add_angle_add_angle_eq_pi (r t) (hq t)).symm
  exact hπ.unique (hasDerivAt_const t₀ π)

/-! ## §31 Matter in 3+1D and non-abelian gauge fields

Weyl-representation gamma matrices: the 3+1D Dirac operator squares to the mass shell, so
3+1D Dirac matter obeys E² = |p|² + m². Struts may carry any matrix group (SU(2), SU(3) for
the weak and strong forces): the Wilson loop around a plaquette transforms by conjugation,
so its trace is gauge invariant. -/

def g0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
def g1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
def g2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0]
def g3 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

/-- 3+1D Dirac operator squares to the mass shell: (Eγ⁰ − p·γ)² = (E² − |p|²)·1. -/
theorem dirac_square_4d (E px py pz : ℂ) :
    (E • g0 - px • g1 - py • g2 - pz • g3) * (E • g0 - px • g1 - py • g2 - pz • g3) =
      (E ^ 2 - px ^ 2 - py ^ 2 - pz ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g0, g1, g2, g3, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Non-abelian holonomy: under joint transformations g_x (with g_x⁻¹ g_x = 1), the plaquette
    Wilson loop U₀₁U₁₂U₂₃U₃₀ is conjugated by g₀. -/
theorem holonomy_conjugates {N : Type*} [Fintype N] [DecidableEq N]
    (g gi : Fin 4 → Matrix N N ℂ) (hinv : ∀ i, gi i * g i = 1)
    (U01 U12 U23 U30 : Matrix N N ℂ) :
    (g 0 * U01 * gi 1) * (g 1 * U12 * gi 2) * (g 2 * U23 * gi 3) * (g 3 * U30 * gi 0) =
      g 0 * (U01 * U12 * U23 * U30) * gi 0 := by
  have h : ∀ i X, gi i * (g i * X) = X := fun i X => by
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  simp only [Matrix.mul_assoc, h]

/-- …so the Wilson-loop trace, the non-abelian plaquette energy, is gauge invariant. -/
theorem wilson_loop_invariant {N : Type*} [Fintype N] [DecidableEq N]
    (W g ginv : Matrix N N ℂ) (hg : ginv * g = 1) : (g * W * ginv).trace = W.trace := by
  rw [Matrix.trace_mul_cycle, hg, Matrix.one_mul]

/-! ## §32 Calibration: the truss fixed by measured constants

With CODATA values of c, G and ħ, the Planck area is pinned numerically. Requiring the truss
signal speed a√s to equal c with spacing a = ℓ_p fixes the stiffness uniquely, and the Regge
prefactor fixes κ from G. The node mass is not fixed by these. -/

theorem SI_planck_area : 2.61e-70 < lp2 SI ∧ lp2 SI < 2.62e-70 := by
  simp only [lp2, SI]; norm_num

/-- Lattice stiffness is fixed by c and the spacing: a√s = c ⇔ s = c²/a² (for s ≥ 0). -/
theorem stiffness_calibrated (a c s : ℝ) (ha : 0 < a) (hc : 0 < c) (hs : 0 ≤ s) :
    a * Real.sqrt s = c ↔ s = c ^ 2 / a ^ 2 := by
  constructor
  · intro h
    have hsq : Real.sqrt s = c / a := by field_simp; linarith
    have := Real.sq_sqrt hs
    rw [hsq] at this; rw [← this]; field_simp
  · intro h
    have e : c ^ 2 / a ^ 2 = (c / a) ^ 2 := by ring
    rw [h, e, Real.sqrt_sq (by positivity)]; field_simp

/-- Truss stiffness κ ↔ Newton's constant: κ = c⁴/(8πG) ⇔ G = c⁴/(8πκ). -/
theorem kappa_calibrated (κ G c : ℝ) (hκ : 0 < κ) (hG : 0 < G) (hc : 0 < c) :
    κ = c ^ 4 / (8 * π * G) ↔ G = c ^ 4 / (8 * π * κ) := by
  have := Real.pi_pos
  constructor <;> intro h <;> rw [h] <;> field_simp

/-! ## §33 Yang–Mills on the truss: bounded action and correct sampling

Two facts that lattice Monte Carlo sampling rests on. (1) For any unitary link product U, Re tr U ≤ N, so every
Wilson-action term β(1 − Re tr U/N) is ≥ 0: the action is bounded below. (2) Metropolis with
a symmetric proposal satisfies detailed balance, so it samples e^{−S}. -/

open Matrix in
/-- Each diagonal entry of a unitary matrix has modulus ≤ 1 (columns are unit vectors). -/
theorem unitary_diag_le {N : Type*} [Fintype N] [DecidableEq N] (U : Matrix N N ℂ)
    (hU : Uᴴ * U = 1) (i : N) : ‖U i i‖ ≤ 1 := by
  have h := congrFun (congrFun hU i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have hc : ∀ k, star (U k i) * U k i = ((‖U k i‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]; rfl
  simp only [hc] at h
  have hsum : ∑ k, ‖U k i‖ ^ 2 = 1 := by exact_mod_cast h
  have hle : ‖U i i‖ ^ 2 ≤ 1 := hsum ▸
    Finset.single_le_sum (f := fun k => ‖U k i‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i i)]

open Matrix in
/-- Wilson-action bound: Re tr U ≤ N for every unitary U. -/
theorem wilson_trace_bound {N : Type*} [Fintype N] [DecidableEq N] (U : Matrix N N ℂ)
    (hU : Uᴴ * U = 1) : (U.trace).re ≤ Fintype.card N := by
  calc (U.trace).re ≤ ‖U.trace‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖U i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : N, (1 : ℝ) := Finset.sum_le_sum fun i _ => unitary_diag_le U hU i
    _ = Fintype.card N := by simp

open Matrix in
/-- Hence each plaquette's Wilson action β(1 − Re tr U/N) is nonnegative. -/
theorem wilson_action_nonneg {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (U : Matrix N N ℂ) (hU : Uᴴ * U = 1) (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ β * (1 - (U.trace).re / Fintype.card N) := by
  have hN : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  have := wilson_trace_bound U hU
  have : (U.trace).re / Fintype.card N ≤ 1 := by rw [div_le_one hN]; exact this
  nlinarith

/-- Metropolis detailed balance: with symmetric proposal q and acceptance min(1, π_y/π_x),
    the flow x → y equals the flow y → x, so e^{−S} is the stationary distribution. -/
theorem metropolis_detailed_balance (πx πy q : ℝ) (hx : 0 < πx) (hy : 0 < πy) :
    πx * q * min 1 (πy / πx) = πy * q * min 1 (πx / πy) := by
  have h1 : πx * min 1 (πy / πx) = min πx πy := by
    rw [mul_min_of_nonneg _ _ hx.le, mul_one, mul_div_cancel₀ _ hx.ne']
  have h2 : πy * min 1 (πx / πy) = min πy πx := by
    rw [mul_min_of_nonneg _ _ hy.le, mul_one, mul_div_cancel₀ _ hy.ne']
  calc πx * q * min 1 (πy / πx) = q * (πx * min 1 (πy / πx)) := by ring
    _ = q * (πy * min 1 (πx / πy)) := by rw [h1, h2, min_comm]
    _ = πy * q * min 1 (πx / πy) := by ring

/-! ## §34 Geometries that actually evolve; struts that interact

Two truss geometries with Regge actions S₁, S₂ and a Pachner/strut-flip amplitude g. The
off-diagonal term makes the Hamiltonian fail to commute with "being in geometry 1" exactly
when g ≠ 0, so amplitude moves between geometries. Two strut qubits interact through J. -/

noncomputable def geomH (S₁ S₂ g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(S₁ : ℂ), (g : ℂ); (g : ℂ), (S₂ : ℂ)]
def geomP : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

theorem geomH_hermitian (S₁ S₂ g : ℝ) : (geomH S₁ S₂ g).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j; fin_cases i <;> fin_cases j <;> simp [geomH, Matrix.conjTranspose_apply]

/-- Geometries mix iff the transition amplitude is nonzero. -/
theorem geometries_mix (S₁ S₂ g : ℝ) :
    geomH S₁ S₂ g * geomP = geomP * geomH S₁ S₂ g ↔ g = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 1) 0
    simpa [geomH, geomP, Matrix.mul_apply, Fin.sum_univ_two] using this
  · rintro rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [geomH, geomP, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two interacting struts, basis |00⟩,|01⟩,|10⟩,|11⟩: cost ε each, interaction J when both
    are present, creation/destruction amplitude g. -/
noncomputable def twoStrutH (ε J g : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, (g : ℂ), (g : ℂ), 0; (g : ℂ), (ε : ℂ), 0, (g : ℂ);
     (g : ℂ), 0, (ε : ℂ), (g : ℂ); 0, (g : ℂ), (g : ℂ), ((2 * ε + J : ℝ) : ℂ)]

theorem twoStrutH_hermitian (ε J g : ℝ) : (twoStrutH ε J g).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoStrutH, Matrix.conjTranspose_apply]

/-- The struts interact: E(11) − E(01) − E(10) + E(00) = J. -/
theorem two_strut_interaction (ε J g : ℝ) :
    twoStrutH ε J g 3 3 - twoStrutH ε J g 1 1 - twoStrutH ε J g 2 2 + twoStrutH ε J g 0 0 = J := by
  simp [twoStrutH]; ring

/-! ## §35 Matter feels curvature; the Higgs mechanism

Transporting a vector around a hinge composes the tetrahedra's rotations into rot(2π − δ) =
rot(−δ): it returns rotated by the deficit angle, and only a flat hinge returns it unchanged.
Spinors are transported at half-angle; a full turn gives −1. The Higgs potential
λ(φ² − v²)² has its minimum at φ = v with curvature V″(v) = 8λv², the Higgs mass². -/

noncomputable def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem rot_add (a b : ℝ) : rot a * rot b = rot (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem hinge_holonomy (δ : ℝ) : rot (2 * π - δ) = rot (-δ) := by
  have : 2 * π - δ = -δ + 2 * π := by ring
  rw [this]; simp [rot, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Matter feels curvature: for |δ| < 2π, parallel transport around a hinge is trivial iff the
    hinge is flat. -/
theorem matter_feels_curvature (δ : ℝ) (h1 : -(2 * π) < δ) (h2 : δ < 2 * π) :
    rot (-δ) = 1 ↔ δ = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [rot] at this
    exact (Real.cos_eq_one_iff_of_lt_of_lt h1 h2).mp this
  · rintro rfl; ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

/-- Spinors: a full 2π turn at half-angle gives −1. -/
theorem spinor_sign : rot (2 * π / 2) = -1 := by
  have : 2 * π / 2 = π := by ring
  rw [this]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

noncomputable def higgsV (lam v φ : ℝ) : ℝ := lam * (φ ^ 2 - v ^ 2) ^ 2

theorem higgs_minimum (lam v φ : ℝ) (hl : 0 ≤ lam) : higgsV lam v v ≤ higgsV lam v φ := by
  unfold higgsV; simp; positivity

theorem higgs_force (lam v φ : ℝ) :
    HasDerivAt (higgsV lam v) (4 * lam * φ * (φ ^ 2 - v ^ 2)) φ := by
  have := (((hasDerivAt_pow 2 φ).sub_const (v ^ 2)).pow 2).const_mul lam
  unfold higgsV; convert this using 1; push_cast; ring

/-- Higgs mass²: the curvature of the potential at its minimum is 8λv². -/
theorem higgs_mass (lam v : ℝ) :
    HasDerivAt (fun φ => 4 * lam * φ * (φ ^ 2 - v ^ 2)) (8 * lam * v ^ 2) v := by
  have := ((hasDerivAt_id' v).mul ((hasDerivAt_pow 2 v).sub_const (v ^ 2))).const_mul (4 * lam)
  convert this using 1
  · ext x; simp only [Pi.mul_apply]; ring
  · push_cast; ring

/-! ## §36 Lorentzian hinges and truss gravity waves

Around a spacelike hinge the tetrahedra are related by boosts, not rotations. Boosts compose
by adding rapidities, so the holonomy around the hinge is boost(Σ η); the hinge is flat iff
Σ η = 0. Waves on a time-stepped truss (leapfrog with any symmetric coupling q) conserve a
discrete energy. That energy bounds the waves only when it is positive definite, which is the
CFL condition. A free truss has a zero mode (uniform drift), so there positivity holds only for
zero-mean displacements; see below. -/

noncomputable def boostM (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh η, -Real.sinh η; -Real.sinh η, Real.cosh η]

theorem boostM_add (a b : ℝ) : boostM a * boostM b = boostM (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boostM, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;> ring

theorem boostM_zero : boostM 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boostM]

/-- Lorentzian holonomy around a hinge is the boost by the total rapidity. -/
theorem lorentz_hinge (l : List ℝ) : (l.map boostM).prod = boostM l.sum := by
  induction l with
  | nil => simp [boostM_zero]
  | cons a t ih => simp [List.prod_cons, ih, boostM_add]

/-- A Lorentzian hinge is flat iff its rapidities sum to zero. -/
theorem lorentz_flat_iff (η : ℝ) : boostM η = 1 ↔ η = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 1
    simpa [boostM] using this
  · rintro rfl; exact boostM_zero

open Matrix in
/-- Discrete energy of the truss wave state (x_n, x_{n−1}) for coupling q = 2 − h²L. -/
def waveQ {n : Type*} [Fintype n] (q : Matrix n n ℝ) (a b : n → ℝ) : ℝ :=
  a ⬝ᵥ a + b ⬝ᵥ b - a ⬝ᵥ (q *ᵥ b)

open Matrix in
/-- Truss gravity waves conserve energy: one leapfrog step x_{n+1} = q x_n − x_{n−1} leaves
    waveQ unchanged whenever the strut coupling is symmetric. -/
theorem wave_energy_conserved {n : Type*} [Fintype n] (q : Matrix n n ℝ) (hq : qᵀ = q)
    (a b : n → ℝ) : waveQ q (q *ᵥ a - b) a = waveQ q a b := by
  have hs : a ⬝ᵥ (q *ᵥ b) = (q *ᵥ a) ⬝ᵥ b := by
    rw [Matrix.dotProduct_mulVec]; congr 1; rw [← Matrix.vecMul_transpose, hq]
  unfold waveQ
  simp only [dotProduct_sub, sub_dotProduct]
  have hc : b ⬝ᵥ (q *ᵥ a) = (q *ᵥ a) ⬝ᵥ b := dotProduct_comm _ _
  linarith [hs, hc]

/-! ### Positivity of the wave energy

A free truss can drift as a whole. The uniform displacement 1 is then a zero mode (q·1 = 2·1),
its wave energy is 0 (`waveQ_uniform`), and no bound s < 2 holds on all displacements
(`free_truss_no_strict_bound`). So the CFL bound is stated on a subspace W:
* W = ⊤ for a truss with a pinned node (`waveQ_lower`, `waveQ_pos`);
* W = `meanZero` for a free truss, which the evolution never leaves (`meanZero_invariant`). -/

section WavePositivity
open Matrix
variable {n : Type*} [Fintype n]

/-- Spectral CFL on a subspace: if q's coupling on W is bounded by s, the discrete wave energy
    of displacements in W is at least (1 − s/2)(|a|² + |b|²). -/
theorem waveQ_lower_on (W : Submodule ℝ (n → ℝ)) (q : Matrix n n ℝ) (s : ℝ) (hs0 : 0 ≤ s)
    (hbound : ∀ a ∈ W, ∀ b ∈ W, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) (ha : a ∈ W) (hb : b ∈ W) :
    (1 - s / 2) * (a ⬝ᵥ a + b ⬝ᵥ b) ≤ waveQ q a b := by
  unfold waveQ
  have hA : 0 ≤ a ⬝ᵥ a := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))
  have hB : 0 ≤ b ⬝ᵥ b := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (b i))
  have hx := hbound a ha b hb
  set x := a ⬝ᵥ (q *ᵥ b); set A := a ⬝ᵥ a; set B := b ⬝ᵥ b
  have hc : 0 ≤ s * (A + B) / 2 := by positivity
  have hAB : s ^ 2 * A * B ≤ (s * (A + B) / 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (A - B))]
  have : x ≤ s * (A + B) / 2 := abs_le_of_sq_le_sq' (hx.trans hAB) hc |>.2
  linarith

/-- With s < 2 the wave energy is positive on every nonzero state in W. -/
theorem waveQ_pos_on (W : Submodule ℝ (n → ℝ)) (q : Matrix n n ℝ) (s : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s < 2)
    (hbound : ∀ a ∈ W, ∀ b ∈ W, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) (ha : a ∈ W) (hb : b ∈ W) (hab : a ⬝ᵥ a + b ⬝ᵥ b ≠ 0) : 0 < waveQ q a b := by
  have hA : 0 ≤ a ⬝ᵥ a := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))
  have hB : 0 ≤ b ⬝ᵥ b := by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (b i))
  have hpos : 0 < a ⬝ᵥ a + b ⬝ᵥ b := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  have := waveQ_lower_on W q s hs0 hbound a b ha hb
  have : 0 < (1 - s / 2) * (a ⬝ᵥ a + b ⬝ᵥ b) := mul_pos (by linarith) hpos
  linarith

/-- Spectral CFL on all displacements. The bound with s < 2 can only hold for a truss with no
    zero mode, i.e. with a pinned node; for a free truss use `waveQ_lower_on` with `meanZero`. -/
theorem waveQ_lower (q : Matrix n n ℝ) (s : ℝ) (hs0 : 0 ≤ s)
    (hbound : ∀ a b : n → ℝ, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) : (1 - s / 2) * (a ⬝ᵥ a + b ⬝ᵥ b) ≤ waveQ q a b :=
  waveQ_lower_on ⊤ q s hs0 (fun a _ b _ => hbound a b) a b trivial trivial

/-- Positivity on all displacements, for a truss with a pinned node (see `waveQ_lower`). -/
theorem waveQ_pos (q : Matrix n n ℝ) (s : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (hbound : ∀ a b : n → ℝ, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) (hab : a ⬝ᵥ a + b ⬝ᵥ b ≠ 0) : 0 < waveQ q a b :=
  waveQ_pos_on ⊤ q s hs0 hs2 (fun a _ b _ => hbound a b) a b trivial trivial hab

/-- A free truss: a uniform displacement stretches no strut, so q·1 = 2·1. -/
def FreeTruss (q : Matrix n n ℝ) : Prop := q *ᵥ (1 : n → ℝ) = (2 : ℝ) • (1 : n → ℝ)

/-- The uniform displacement of a free truss carries no wave energy. -/
theorem waveQ_uniform (q : Matrix n n ℝ) (hq : FreeTruss q) : waveQ q 1 1 = 0 := by
  unfold waveQ; rw [hq, dotProduct_smul, smul_eq_mul]; ring

/-- On a free truss the all-displacements bound forces s ≥ 2, so `waveQ_pos` never applies. -/
theorem free_truss_no_strict_bound [Nonempty n] (q : Matrix n n ℝ) (hq : FreeTruss q) (s : ℝ)
    (hs0 : 0 ≤ s)
    (hbound : ∀ a b : n → ℝ, (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b)) : 2 ≤ s := by
  by_contra hs
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have := waveQ_pos q s hs0 (not_le.mp hs) hbound 1 1 (by simp)
  rw [waveQ_uniform q hq] at this
  exact lt_irrefl _ this

/-- Displacements with zero mean: the truss vibrates but does not drift. -/
def meanZero (n : Type*) [Fintype n] : Submodule ℝ (n → ℝ) where
  carrier := {a | (1 : n → ℝ) ⬝ᵥ a = 0}
  add_mem' ha hb := by
    change (1 : n → ℝ) ⬝ᵥ _ = 0 at ha hb ⊢; rw [dotProduct_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c a ha := by
    change (1 : n → ℝ) ⬝ᵥ _ = 0 at ha ⊢; rw [dotProduct_smul, ha, smul_zero]

/-- The leapfrog step of a free symmetric truss maps zero-mean states to zero-mean states. -/
theorem meanZero_invariant (q : Matrix n n ℝ) (hsym : qᵀ = q) (hq : FreeTruss q)
    (a b : n → ℝ) (ha : a ∈ meanZero n) (hb : b ∈ meanZero n) : q *ᵥ a - b ∈ meanZero n := by
  change (1 : n → ℝ) ⬝ᵥ a = 0 at ha
  change (1 : n → ℝ) ⬝ᵥ b = 0 at hb
  change (1 : n → ℝ) ⬝ᵥ (q *ᵥ a - b) = 0
  have h1 : (1 : n → ℝ) ᵥ* q = (2 : ℝ) • (1 : n → ℝ) := by
    rw [← hq, ← Matrix.vecMul_transpose, hsym]
  rw [dotProduct_sub, Matrix.dotProduct_mulVec, h1, smul_dotProduct, ha, hb]; simp

/-- The leapfrog evolution; the state is (x_n, x_{n−1}). -/
def leapfrog (q : Matrix n n ℝ) (a b : n → ℝ) : ℕ → (n → ℝ) × (n → ℝ)
  | 0 => (a, b)
  | k + 1 => (q *ᵥ (leapfrog q a b k).1 - (leapfrog q a b k).2, (leapfrog q a b k).1)

/-- Stability of a free truss: a zero-mean wave stays bounded by its initial energy forever. -/
theorem free_truss_stable (q : Matrix n n ℝ) (hsym : qᵀ = q) (hq : FreeTruss q) (s : ℝ)
    (hs0 : 0 ≤ s)
    (hbound : ∀ a ∈ meanZero n, ∀ b ∈ meanZero n,
      (a ⬝ᵥ (q *ᵥ b)) ^ 2 ≤ s ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b))
    (a b : n → ℝ) (ha : a ∈ meanZero n) (hb : b ∈ meanZero n) (k : ℕ) :
    (1 - s / 2) * ((leapfrog q a b k).1 ⬝ᵥ (leapfrog q a b k).1 +
      (leapfrog q a b k).2 ⬝ᵥ (leapfrog q a b k).2) ≤ waveQ q a b := by
  have key : (leapfrog q a b k).1 ∈ meanZero n ∧ (leapfrog q a b k).2 ∈ meanZero n ∧
      waveQ q (leapfrog q a b k).1 (leapfrog q a b k).2 = waveQ q a b := by
    induction k with
    | zero => exact ⟨ha, hb, rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      exact ⟨meanZero_invariant q hsym hq _ _ h1 h2, h1,
        (wave_energy_conserved q hsym _ _).trans h3⟩
  rw [← key.2.2]
  exact waveQ_lower_on _ q s hs0 hbound _ _ key.1 key.2.1

end WavePositivity

/-- Two joints, one strut, h²w = 1/2: q = 2 − h²L. -/
noncomputable def twoJointQ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 2, 1 / 2; 1 / 2, 3 / 2]

open Matrix in
/-- The free-truss hypotheses can be met: `twoJointQ` is symmetric and free, and satisfies the
    zero-mean bound with s = 1 < 2. -/
theorem twoJointQ_model : twoJointQᵀ = twoJointQ ∧ FreeTruss twoJointQ ∧
    ∀ a ∈ meanZero (Fin 2), ∀ b ∈ meanZero (Fin 2),
      (a ⬝ᵥ (twoJointQ *ᵥ b)) ^ 2 ≤ 1 ^ 2 * (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [twoJointQ]
  · unfold FreeTruss
    ext i; fin_cases i <;> simp [twoJointQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  · intro a ha b hb
    change (1 : Fin 2 → ℝ) ⬝ᵥ a = 0 at ha
    change (1 : Fin 2 → ℝ) ⬝ᵥ b = 0 at hb
    simp only [dotProduct, Fin.sum_univ_two, Pi.one_apply, one_mul] at ha hb
    have ha' : a 1 = -a 0 := by linarith
    have hb' : b 1 = -b 0 := by linarith
    simp only [twoJointQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ha', hb']
    apply le_of_eq; ring

/-! ## §37 Light bending: GR's isotropic optical index

In isotropic coordinates with u = GM/(2rc²) the Schwarzschild metric has spatial factor
ψ = 1 + u and lapse N = (1 − u)/(1 + u) (both taken from GR). The optical index from the
spatial factor alone is ψ² = 1 + 2u + u²; with the lapse it is ψ²/N = 1 + 4u + u²(7 + u)/(1 − u).
The first-order term, which sets light deflection, doubles. -/

theorem optical_index_spatial (u : ℝ) : (1 + u) ^ 2 = 1 + 2 * u + u ^ 2 := by ring

theorem optical_index_full (u : ℝ) (hu : u ≠ 1) :
    (1 + u) ^ 3 / (1 - u) = 1 + 4 * u + u ^ 2 * (7 + u) / (1 - u) := by
  have : (1 : ℝ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  field_simp; ring

/-! ## §38 Calibration and explicit uncertainty

Λ expressed against the Planck scale is ρ_Λ/ρ_P = Λℓ_p²/(8π); with Λ = 1.1056e-52 m⁻² (Planck
2018) it lies between 10⁻¹²⁴ and 10⁻¹²²: the cosmological-constant problem, quantified, not
explained. DC-1 with explicit O(1) factors α, β, γ gives r² ≤ (β/(αγ)) ℓ_p². -/

theorem cc_ratio (Λ : ℝ) :
    (Λ * K.c ^ 2 / (8 * π * K.G)) / (K.c ^ 5 / (K.ħ * K.G ^ 2)) = Λ * lp2 K / (8 * π) := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos; have := Real.pi_pos
  unfold lp2; field_simp

theorem lambda_hierarchy :
    (1e-124 : ℝ) < 1.1056e-52 * lp2 SI / (8 * π) ∧ 1.1056e-52 * lp2 SI / (8 * π) < 1e-122 := by
  obtain ⟨h1, h2⟩ := SI_planck_area
  have p3 := Real.pi_gt_three; have p4 := Real.pi_le_four
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- DC-1 with explicit O(1) factors: α c⁴ r/G ≤ β ħ /(γ r/c) ⇒ r² ≤ (β/(αγ)) ℓ_p². -/
theorem dc1_general (r α β γ : ℝ) (hr : 0 < r) (hα : 0 < α) (_hβ : 0 < β) (hγ : 0 < γ)
    (h : α * K.c ^ 4 * r / K.G ≤ β * K.ħ / (γ * r / K.c)) :
    r ^ 2 ≤ β / (α * γ) * lp2 K := by
  have hc := K.c_pos; have hG := K.G_pos; have hħ := K.ħ_pos
  rw [div_le_div_iff₀ hG (by positivity)] at h
  have e : α * K.c ^ 4 * r * (γ * r / K.c) = α * γ * K.c ^ 3 * r ^ 2 := by field_simp
  rw [e] at h
  unfold lp2
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  nlinarith [h]

/-! ## §39 Entanglement computed, not assumed; every potential is a truss

The maximally entangled state of two d-level joints has reduced state 1/d · 1, computed
from the state, so its Schmidt weights are 1/d and its entropy is log d (§15). And for any
symmetric strut weights and any potential there is a truss realising them. -/

/-- |Φ⟩⟨Φ| for the maximally entangled state (1/√d) Σ_a |a a⟩. -/
noncomputable def maxEnt (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then (1 / d : ℂ) else 0

theorem maxEnt_reduced (d : ℕ) :
    reducedB (maxEnt d) = (1 / d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext b b'
  simp only [reducedB, maxEnt, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : b = b'
  · subst h; simp [Finset.sum_ite_eq']
  · simp only [h, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with hh
    · exact absurd (hh.1.symm.trans hh.2) h
    · rfl

/-- Every symmetric, nonnegative strut field and every potential define a truss. -/
noncomputable def QTSTruss.ofPotential {V : Type*} [Fintype V] [DecidableEq V] (G : ℝ)
    (hG : 0 < G) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hn : ∀ x y, 0 ≤ w x y)
    (φ : V → ℝ) : QTSTruss V where
  G := G
  G_pos := hG
  w := w
  w_symm := hs
  w_nonneg := hn
  φ := φ
  ρ := fun x => lap w φ x / (4 * π * G)
  poisson x := by have := Real.pi_pos; field_simp

/-! ## §40 Load paths: what reaches far, what averages out

* An uncoupled rule — each node responds only to its own load — leaves every unloaded node
  at zero: it has no far field.
* A member-coupled rule reaches: on a chain, the response to one point load is nonzero at
  every node.
* The cubic (cos 4θ) stiffness pattern of one orientation cancels against the one rotated 45°.
* Roughness √(s/N) halves when the node count is multiplied by four. -/

/-- A response rule is uncoupled if each node's response depends only on its own load. -/
def Uncoupled {V : Type*} (φ ρ : V → ℝ) : Prop := ∃ f : ℝ → ℝ, f 0 = 0 ∧ ∀ x, φ x = f (ρ x)

/-- Uncoupled rules have no reach: an unloaded node carries zero response. -/
theorem uncoupled_no_reach {V : Type*} {φ ρ : V → ℝ} (h : Uncoupled φ ρ) (x : V)
    (hx : ρ x = 0) : φ x = 0 := by
  obtain ⟨f, hf0, hf⟩ := h
  rw [hf x, hx, hf0]

/-- Chain response to a point load at node 0: g i = |i|. -/
def chainResponse (i : ℤ) : ℤ := |i|

/-- g solves the coupled (discrete Laplace) equation with a single point load at 0. -/
theorem chain_point_load (i : ℤ) :
    chainResponse (i + 1) + chainResponse (i - 1) - 2 * chainResponse i
      = if i = 0 then 2 else 0 := by
  unfold chainResponse
  rcases lt_trichotomy i 0 with h | h | h
  · simp only [h.ne, ↓reduceIte]
    rw [abs_of_neg h, abs_of_neg (by omega : i - 1 < 0),
      abs_of_nonpos (by omega : i + 1 ≤ 0)]; ring
  · subst h; simp
  · simp only [h.ne', ↓reduceIte]
    rw [abs_of_pos h, abs_of_pos (by omega : 0 < i + 1),
      abs_of_nonneg (by omega : 0 ≤ i - 1)]; ring

/-- Member coupling reaches: every node away from the load is unloaded yet responds. -/
theorem coupled_reaches (i : ℤ) (hi : i ≠ 0) :
    chainResponse (i + 1) + chainResponse (i - 1) - 2 * chainResponse i = 0 ∧
      chainResponse i ≠ 0 := by
  refine ⟨by rw [chain_point_load]; simp [hi], ?_⟩
  unfold chainResponse; exact abs_ne_zero.mpr hi

/-- Orientation scatter: the cubic stiffness pattern cancels against its 45° rotation. -/
theorem anisotropy_cancels (θ : ℝ) : Real.cos (4 * θ) + Real.cos (4 * (θ + π / 4)) = 0 := by
  have : 4 * (θ + π / 4) = 4 * θ + π := by ring
  rw [this, Real.cos_add_pi]; ring

/-- Averaging: roughness √(s/N) halves when the node count is multiplied by four. -/
theorem averaging_halves_roughness (s N : ℝ) (hN : 0 < N) :
    Real.sqrt (s / (4 * N)) = Real.sqrt (s / N) / 2 := by
  have : s / (4 * N) = (s / N) / 2 ^ 2 := by field_simp; ring
  rw [this, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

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

/-! ## §42 Collapse, vacuum counting

Collapse (Oppenheimer–Snyder interior with an effective density). If the expansion rate obeys
H² = κ·ρ_eff with ρ_eff = ρ(1 − α x), x ≥ 0 the density in units of the member scale, then:
a saturating law (α > 0) can stop collapse, because H² ≥ 0 forces α·x ≤ 1; a non-saturating law
(α ≤ 0) never lets H² reach zero, so there is no turning point and the collapse runs on.
The member law is a hypothesis; QTS has not derived it.

Vacuum counting (Sorkin): Poisson fluctuation √N in N elements gives δN/N = 1/√N; for the past
4-volume of the observable universe, N ≈ 10²⁴⁴, this is 10⁻¹²². That the fluctuation sets Λ is
an assumption (unimodular conjugacy), not proved here. -/

/-- A saturating member law caps density: H² = κρ(1 − αx) ≥ 0 with κ, ρ > 0 forces αx ≤ 1. -/
theorem saturating_caps_density (κ ρ α x : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hH : 0 ≤ κ * (ρ * (1 - α * x))) : α * x ≤ 1 := by
  have h1 : 0 ≤ ρ * (1 - α * x) := by
    by_contra h; push Not at h; nlinarith
  by_contra h; push Not at h; nlinarith

/-- Without saturation there is no bounce: for α ≤ 0, x ≥ 0, ρ > 0 the effective density stays
    at least ρ > 0, so H² = κρ_eff never reaches zero. -/
theorem no_saturation_no_bounce (κ ρ α x : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hα : α ≤ 0)
    (hx : 0 ≤ x) : 0 < κ * (ρ * (1 - α * x)) := by
  have : 0 ≤ -α * x := mul_nonneg (by linarith) hx
  have : 0 < ρ * (1 - α * x) := by nlinarith
  positivity

/-- Poisson counting: √N / N = 1/√N. -/
theorem poisson_relative_fluctuation (N : ℝ) (hN : 0 < N) :
    Real.sqrt N / N = 1 / Real.sqrt N := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  rw [div_eq_div_iff hN.ne' hs.ne', one_mul, Real.mul_self_sqrt hN.le]

/-- At N = 10²⁴⁴ elements the relative fluctuation is 10⁻¹²². -/
theorem sorkin_number : 1 / Real.sqrt ((10 : ℝ) ^ 244) = 1 / (10 : ℝ) ^ 122 := by
  have : (10 : ℝ) ^ 244 = ((10 : ℝ) ^ 122) ^ 2 := by rw [← pow_mul]
  rw [this, Real.sqrt_sq (by positivity)]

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
  curvature (`bridge_exists`, §83), so its content is the meaning given to curvature. The lapse in §37; the
  Schwarzschild effective potentials (`photonV`, `orbitV`, §47); light deflection, Hawking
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
  from stationary action. §102 proves two steps towards that from adding up histories; the step itself is assumed. §101 gets
  Einstein's full equations from short struts point by point, in a freely falling frame. That whole solutions converge to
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

/-! ## §44 The quantum truss: one model for geometry, gauge and matter

A single finite-dimensional quantum model. Its Hilbert space carries the truss's geometry,
gauge and matter degrees of freedom; its Hamiltonian is the sum of a geometry, a gauge and a
matter part, each Hermitian. From that alone: the total Hamiltonian is Hermitian, evolution
exp(−iHt) is unitary, probability and energy are conserved for every t. The geometry-only
instance is built from a Regge model and a Hermitian matrix T of moves between geometries (§29).
Its sharp geometries have the Regge action as energy by construction, and they evolve when T
connects them. What is not shown: which T nature uses, or that classical Regge gravity (§18)
emerges as a limit of this evolution. -/

section QuantumTrussModelSec
open Matrix

structure QuantumTrussModel (n : Type*) [Fintype n] [DecidableEq n] where
  Hgeo : Matrix n n ℂ
  Hgauge : Matrix n n ℂ
  Hmat : Matrix n n ℂ
  geo_herm : Hgeo.IsHermitian
  gauge_herm : Hgauge.IsHermitian
  mat_herm : Hmat.IsHermitian

namespace QuantumTrussModel
variable {n : Type*} [Fintype n] [DecidableEq n] (Q : QuantumTrussModel n)

/-- The total Hamiltonian. -/
def H : Matrix n n ℂ := Q.Hgeo + Q.Hgauge + Q.Hmat

theorem H_hermitian : Q.H.IsHermitian :=
  truss_hamiltonian_hermitian _ _ _ Q.geo_herm Q.gauge_herm Q.mat_herm

theorem evolution_unitary (t : ℝ) : (evolve t Q.H)ᴴ * evolve t Q.H = 1 :=
  evolve_unitary t Q.H Q.H_hermitian

theorem probability_conserved (t : ℝ) (ρ : Matrix n n ℂ) :
    (evolve t Q.H * ρ * (evolve t Q.H)ᴴ).trace = ρ.trace :=
  schrodinger_probability t Q.H ρ Q.H_hermitian

theorem energy_conserved (t : ℝ) (ρ : Matrix n n ℂ) :
    (evolve t Q.H * ρ * (evolve t Q.H)ᴴ * Q.H).trace = (ρ * Q.H).trace :=
  schrodinger_energy t Q.H ρ Q.H_hermitian

end QuantumTrussModel

variable {Ed Hh Conf : Type*} [Fintype Ed] [Fintype Hh] [DecidableEq Ed]
  [Fintype Conf] [DecidableEq Conf]

/-- The geometry-only quantum truss of a Regge model: basis states are whole geometries ℓ(c),
    and T holds the amplitudes for moves between them. -/
noncomputable def QuantumTrussModel.ofRegge (R : Regge4 Ed Hh) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) :
    QuantumTrussModel Conf where
  Hgeo := reggeMoveHamiltonian R ℓ T
  Hgauge := 0
  Hmat := 0
  geo_herm := reggeMoveHamiltonian_hermitian R ℓ T hT
  gauge_herm := Matrix.isHermitian_zero
  mat_herm := Matrix.isHermitian_zero

theorem QuantumTrussModel.ofRegge_H (R : Regge4 Ed Hh) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) :
    (QuantumTrussModel.ofRegge R ℓ T hT).H = reggeMoveHamiltonian R ℓ T := by
  simp [QuantumTrussModel.H, QuantumTrussModel.ofRegge]

/-- The energy of a sharp geometry |c⟩⟨c| is its Regge action (by construction, §29). -/
theorem QuantumTrussModel.ofRegge_sharp (R : Regge4 Ed Hh) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) (c : Conf) (hc : T c c = 0) :
    (Matrix.single c c (1 : ℂ) * (QuantumTrussModel.ofRegge R ℓ T hT).H).trace =
      R.action (ℓ c) := by
  rw [QuantumTrussModel.ofRegge_H]; exact regge_sharp_energy R ℓ T c hc

/-- Geometry evolves in the quantum truss whenever T connects c to another geometry. -/
theorem QuantumTrussModel.ofRegge_moves (R : Regge4 Ed Hh) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) (c d : Conf) (hcd : d ≠ c)
    (hmove : T d c ≠ 0) :
    ∃ t : ℝ, evolve t (QuantumTrussModel.ofRegge R ℓ T hT).H * Matrix.single c c (1 : ℂ) *
      (evolve t (QuantumTrussModel.ofRegge R ℓ T hT).H)ᴴ ≠ Matrix.single c c 1 := by
  rw [QuantumTrussModel.ofRegge_H]; exact regge_geometry_moves R ℓ T hT c d hcd hmove

end QuantumTrussModelSec

/-! ## §45 Field energy: gravity binds

Each strut stores energy w(Δφ)². Summing by parts, the gravitational self-energy ½Σρφ of any
truss is minus that stored energy, so it is never positive: gravity on a truss binds. The mass
distribution fixes the field on every strut. Cauchy–Schwarz on the struts crossing ∂A then bounds
the mass in A by its cut weight and the binding energy, with no potential-difference constant D
as in `mass_le_entropy`. As there, "entropy" means the cut weight of §9. -/

section FieldEnergy
variable {V : Type*} [Fintype V]

/-- Energy stored in the struts; the double sum counts each strut twice. -/
noncomputable def strutEnergy (w : V → V → ℝ) (φ : V → ℝ) : ℝ :=
  (∑ x, ∑ y, w x y * (φ y - φ x) ^ 2) / 2

theorem strutEnergy_nonneg (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) :
    0 ≤ strutEnergy w φ :=
  div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hw x y) (sq_nonneg _)) zero_le_two

/-- Summation by parts: Σ φ·Lφ = −(strut energy). -/
theorem sum_mul_lap (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (φ : V → ℝ) :
    ∑ x, φ x * lap w φ x = -strutEnergy w φ := by
  have h1 : ∑ x, φ x * lap w φ x = ∑ x, ∑ y, φ x * (w x y * (φ y - φ x)) := by
    simp only [lap, Finset.mul_sum]
  have h2 : ∑ x, ∑ y, φ x * (w x y * (φ y - φ x)) = ∑ x, ∑ y, φ y * (w x y * (φ x - φ y)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hw y x]
  have h3 : ∑ x, ∑ y, φ x * (w x y * (φ y - φ x)) + ∑ x, ∑ y, φ y * (w x y * (φ x - φ y))
      = -∑ x, ∑ y, w x y * (φ y - φ x) ^ 2 := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  unfold strutEnergy; rw [h1]; linarith

/-- Superposition: the Laplacian of a difference of potentials is the difference. -/
theorem lap_sub (w : V → V → ℝ) (φ ψ : V → ℝ) (x : V) :
    lap w (fun z => φ z - ψ z) x = lap w φ x - lap w ψ x := by
  unfold lap; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Mass determines gravity: two potentials with the same source give the same pull on every
    strut. -/
theorem field_unique (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (φ ψ : V → ℝ) (h : ∀ x, lap w φ x = lap w ψ x) (x y : V) :
    w x y * (φ y - φ x) = w x y * (ψ y - ψ x) := by
  have h0 := sum_mul_lap w hs (fun z => φ z - ψ z)
  simp only [lap_sub, h, sub_self, mul_zero, Finset.sum_const_zero] at h0
  have hE : ∑ x, ∑ y, w x y * ((φ y - ψ y) - (φ x - ψ x)) ^ 2 = 0 := by
    unfold strutEnergy at h0; linarith
  have hterm : ∀ a b, 0 ≤ w a b * ((φ b - ψ b) - (φ a - ψ a)) ^ 2 := fun a b =>
    mul_nonneg (hw a b) (sq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => hterm a b)).mp hE x (Finset.mem_univ x)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm x b)).mp h1 y (Finset.mem_univ y)
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rw [h3]; ring
  · have := pow_eq_zero_iff (two_ne_zero) |>.mp h3
    have e : φ y - φ x = ψ y - ψ x := by linarith
    rw [e]

/-- No gravity trap in empty space (discrete Earnshaw): at a massless joint tied to another
    joint, the potential is never a strict minimum over the joints it is tied to. -/
theorem no_vacuum_trap (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) (x : V)
    (hvac : lap w φ x = 0) (htied : ∃ y, y ≠ x ∧ 0 < w x y) :
    ¬ ∀ y, y ≠ x → 0 < w x y → φ x < φ y := by
  intro hmin
  obtain ⟨y, hy, hwy⟩ := htied
  have hpos : 0 < lap w φ x := by
    unfold lap
    refine Finset.sum_pos' (fun z _ => ?_) ⟨y, Finset.mem_univ y, ?_⟩
    · by_cases hz : z = x
      · subst hz; simp
      · rcases (hw x z).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_nonneg h0.le (sub_nonneg.mpr (hmin z hz h0).le)
    · exact mul_pos hwy (sub_pos.mpr (hmin y hy hwy))
  linarith

variable [DecidableEq V]

/-- The struts crossing ∂A hold at most the whole strut energy. -/
theorem crossing_energy_le (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (φ : V → ℝ) (A : Finset V) :
    ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * (φ y - φ x) ^ 2 ≤ strutEnergy w φ := by
  have hn : ∀ (B C : Finset V), 0 ≤ ∑ x ∈ B, ∑ y ∈ C, w x y * (φ y - φ x) ^ 2 := fun B C =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hw x y) (sq_nonneg _)
  have hsw : ∑ x ∈ Aᶜ, ∑ y ∈ A, w x y * (φ y - φ x) ^ 2
      = ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * (φ y - φ x) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs y x]; ring
  have htot : ∑ x, ∑ y, w x y * (φ y - φ x) ^ 2
      = (∑ x ∈ A, ∑ y ∈ A, w x y * (φ y - φ x) ^ 2
          + ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * (φ y - φ x) ^ 2)
        + (∑ x ∈ Aᶜ, ∑ y ∈ A, w x y * (φ y - φ x) ^ 2
          + ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, w x y * (φ y - φ x) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_sum_compl A]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => (Finset.sum_add_sum_compl A _).symm
  unfold strutEnergy
  rw [htot, hsw]
  linarith [hn A A, hn Aᶜ Aᶜ]

/-- Cauchy–Schwarz across a cut: flux² ≤ (cut weight) × (strut energy). -/
theorem flux_sq_le (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (φ : V → ℝ) (A : Finset V) :
    boundaryFlux w φ A ^ 2 ≤ cutEntropy w A * strutEnergy w φ := by
  have hcs : boundaryFlux w φ A ^ 2 ≤
      cutEntropy w A * ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * (φ y - φ x) ^ 2 := by
    rw [cut_eq]; unfold boundaryFlux
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => hw _ _)
      (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _)) (fun p _ => le_of_eq (by ring))
  exact hcs.trans (mul_le_mul_of_nonneg_left (crossing_energy_le w hs hw φ A) (cut_nonneg w hw A))

namespace QTSTruss
variable (T : QTSTruss V)

/-- Gravitational self-energy ½Σρφ. It does not depend on the zero of φ, as total mass is 0. -/
noncomputable def selfEnergy : ℝ := (∑ x, T.ρ x * T.φ x) / 2

theorem selfEnergy_eq : T.selfEnergy = -strutEnergy T.w T.φ / (8 * π * T.G) := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  have h := sum_mul_lap T.w T.w_symm T.φ
  simp only [T.poisson] at h
  have e : ∑ x, T.φ x * (4 * π * T.G * T.ρ x) = 4 * π * T.G * ∑ x, T.ρ x * T.φ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e] at h
  unfold selfEnergy
  rw [← h]; field_simp; ring

/-- Gravity binds: the self-energy of every truss is ≤ 0. -/
theorem gravity_binds : T.selfEnergy ≤ 0 := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  rw [T.selfEnergy_eq]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (strutEnergy_nonneg T.w T.w_nonneg T.φ)) (by positivity)

/-- Mass, entropy and binding energy: M(A)² ≤ S(A)·|W| / (2πG) for every region A, where
    W ≤ 0 is the self-energy and S the cut weight. -/
theorem mass_sq_le_entropy_binding (A : Finset V) :
    T.mass A ^ 2 ≤ T.entropy A * (-T.selfEnergy) / (2 * π * T.G) := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  have h := flux_sq_le T.w T.w_symm T.w_nonneg T.φ A
  rw [T.gauss A] at h
  have e : strutEnergy T.w T.φ = 8 * π * T.G * (-T.selfEnergy) := by
    rw [T.selfEnergy_eq]; field_simp
  rw [e] at h
  rw [le_div_iff₀ (by positivity)]
  have h8 : 0 < 8 * π * T.G := by positivity
  refine le_of_mul_le_mul_left ?_ h8
  unfold entropy
  nlinarith [h]

end QTSTruss

/-- The bound is sharp: the two-joint truss of §28 attains equality. -/
theorem twoJoint_saturates :
    twoJoint.mass {0} ^ 2 = twoJoint.entropy {0} * (-twoJoint.selfEnergy) / (2 * π * twoJoint.G) := by
  have := Real.pi_pos
  have hc : (Finset.univ.filter fun x : Fin 2 => ¬x = 0).card = 1 := by decide
  simp [hc, QTSTruss.mass, QTSTruss.entropy, QTSTruss.selfEnergy, twoJoint, cutEntropy,
    Fin.sum_univ_two]
  field_simp; norm_num

end FieldEnergy

/-! ## §46 Shells: inverse-square gravity and rotation curves

`inverse_square` (§9b) assumed the flux through a sphere. Here it follows from the strut law. Take
shells n = 0, 1, 2, … a distance a apart, with total conductance w n between shells n and n + 1,
and mass m n on shell n. Balance at each shell gives w n·(φ(n+1) − φ n) = 4πG·(mass inside).

How gravity falls off is then set by how strut capacity grows with radius:
* w ∝ r² (struts spread evenly over the sphere): g = GM/r², and orbital speeds fall as 1/√r.
* w ∝ r: g ∝ 1/r and orbital speeds are constant.

`flat_rotation_iff` makes this exact: outside the mass, rotation curves are flat iff w ∝ r. This
is a conditional statement. QTS has not derived w ∝ r at any scale, and nothing here says that
galaxies work this way rather than by unseen mass. -/

/-- A spherically symmetric truss reduced to its shells. -/
structure ShellTruss where
  G : ℝ
  G_pos : 0 < G
  /-- shell spacing -/
  a : ℝ
  a_pos : 0 < a
  /-- radius of the gap between shells n and n + 1 -/
  r : ℕ → ℝ
  r_pos : ∀ n, 0 < r n
  /-- total strut conductance between shells n and n + 1 -/
  w : ℕ → ℝ
  w_pos : ∀ n, 0 < w n
  φ : ℕ → ℝ
  m : ℕ → ℝ
  poisson_zero : w 0 * (φ 1 - φ 0) = 4 * π * G * m 0
  poisson_succ : ∀ n, w (n + 1) * (φ (n + 2) - φ (n + 1)) - w n * (φ (n + 1) - φ n)
    = 4 * π * G * m (n + 1)

namespace ShellTruss
variable (T : ShellTruss)

/-- Mass on shells 0, …, n. -/
def enclosed (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), T.m i

/-- Field strength between shells n and n + 1. -/
noncomputable def g (n : ℕ) : ℝ := (T.φ (n + 1) - T.φ n) / T.a

/-- Squared speed of a circular orbit, v² = g·r. -/
noncomputable def orbitalSpeedSq (n : ℕ) : ℝ := T.g n * T.r n

/-- Gauss's law for shells, from the strut law alone. -/
theorem shell_gauss (n : ℕ) :
    T.w n * (T.φ (n + 1) - T.φ n) = 4 * π * T.G * T.enclosed n := by
  induction n with
  | zero => simpa [enclosed] using T.poisson_zero
  | succ n ih =>
    have h := T.poisson_succ n
    have e : T.enclosed (n + 1) = T.enclosed n + T.m (n + 1) := by
      unfold enclosed; rw [Finset.sum_range_succ]
    rw [e, mul_add, ← ih, ← h]; ring

theorem field_eq (n : ℕ) : T.g n = 4 * π * T.G * T.enclosed n / (T.w n * T.a) := by
  have ha := T.a_pos; have hw := T.w_pos n
  rw [← T.shell_gauss n]; unfold g; field_simp

/-- Newton's shell theorem, inside: a hollow truss has no field in its cavity. -/
theorem hollow_no_field (n : ℕ) (h : ∀ i ≤ n, T.m i = 0) : T.g n = 0 := by
  have : T.enclosed n = 0 := Finset.sum_eq_zero fun i hi => h i (by
    have := Finset.mem_range.mp hi; omega)
  rw [T.field_eq, this]; simp

/-- Inverse-square law from struts: if they fill the sphere evenly, w = 4πr²/a, then
    g = G·M(inside)/r². -/
theorem inverse_square_of_area (n : ℕ) (hw : T.w n = 4 * π * T.r n ^ 2 / T.a) :
    T.g n = T.G * T.enclosed n / T.r n ^ 2 := by
  have ha := T.a_pos; have hr := T.r_pos n; have := Real.pi_pos
  rw [T.field_eq, hw]; field_simp

/-- No mass outside shell N: the enclosed mass stays constant. -/
theorem enclosed_const (N : ℕ) (hvac : ∀ i, N < i → T.m i = 0) (n : ℕ) (hn : N ≤ n) :
    T.enclosed n = T.enclosed N := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have e : T.enclosed (n + 1) = T.enclosed n + T.m (n + 1) := by
      unfold enclosed; rw [Finset.sum_range_succ]
    rw [e, ih, hvac (n + 1) (by omega), add_zero]

/-- Outside the mass, rotation curves are flat iff strut conductance grows in proportion to r. -/
theorem flat_rotation_iff (N : ℕ) (hM : 0 < T.enclosed N) (hvac : ∀ i, N < i → T.m i = 0) :
    (∀ n ≥ N, T.orbitalSpeedSq n = T.orbitalSpeedSq N) ↔
      ∀ n ≥ N, T.w n / T.r n = T.w N / T.r N := by
  have hG := T.G_pos; have hπ := Real.pi_pos; have ha := T.a_pos
  refine forall₂_congr fun n hn => ?_
  have hv : ∀ k, T.enclosed k = T.enclosed N →
      T.orbitalSpeedSq k = 4 * π * T.G * T.enclosed N / T.a * (T.w k / T.r k)⁻¹ := by
    intro k hk
    have := T.w_pos k; have := T.r_pos k
    unfold orbitalSpeedSq; rw [T.field_eq, hk]; field_simp
  rw [hv n (T.enclosed_const N hvac n hn), hv N rfl]
  have hc : 4 * π * T.G * T.enclosed N / T.a ≠ 0 := by positivity
  rw [mul_right_inj' hc, inv_inj]

/-- With evenly spread struts, speeds outside the mass obey v² = GM/r (Keplerian fall-off). -/
theorem keplerian_speed (N n : ℕ) (hvac : ∀ i, N < i → T.m i = 0) (hn : N ≤ n)
    (hw : T.w n = 4 * π * T.r n ^ 2 / T.a) :
    T.orbitalSpeedSq n = T.G * T.enclosed N / T.r n := by
  have hr := T.r_pos n
  unfold orbitalSpeedSq
  rw [T.inverse_square_of_area n hw, T.enclosed_const N hvac n hn]; field_simp

end ShellTruss

/-- A shell truss with one unit of mass at the centre and any positive conductances, so the
    theorems above are not vacuous. -/
noncomputable def pointMassShells (r w : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hw : ∀ n, 0 < w n) :
    ShellTruss where
  G := 1
  G_pos := one_pos
  a := 1
  a_pos := one_pos
  r := r
  r_pos := hr
  w := w
  w_pos := hw
  φ n := ∑ i ∈ Finset.range n, 4 * π / w i
  m n := if n = 0 then 1 else 0
  poisson_zero := by
    have := (hw 0).ne'
    simp; field_simp
  poisson_succ n := by
    have h1 := (hw n).ne'; have h2 := (hw (n + 1)).ne'
    simp only [Finset.sum_range_succ, add_sub_cancel_left, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    field_simp; ring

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

/-! ## §48 Nested cuts and escape

Surround a mass by surfaces that share no strut. Each one costs energy M²/S, and the costs add:
|W| ≥ 2πG Σ_i M(A_i)²/S(A_i). In electrical networks this is the Nash–Williams inequality; here
flux is gravity and conductance is cut weight.

For shells the same sum decides escape. The climb out of an isolated mass costs 4πGM Σ 1/w n, so
finite energy reaches every shell iff Σ 1/w n converges (`escape_iff`). Area-law cuts, w ∝ r²,
allow escape. If rotation curves stayed flat for ever through w ∝ r (§46), nothing could escape. -/

section NestedCuts
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Cauchy–Schwarz on one cut, keeping only the energy of the crossing struts. -/
theorem flux_sq_le_crossing (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ)
    (A : Finset V) : boundaryFlux w φ A ^ 2 ≤
      cutEntropy w A * cutEntropy (fun x y => w x y * (φ y - φ x) ^ 2) A := by
  rw [cut_eq, cut_eq]; unfold boundaryFlux
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => hw _ _)
    (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _)) (fun p _ => le_of_eq (by ring))

/-- Cuts that share no strut hold at most the whole strut energy between them. -/
theorem disjoint_cuts_energy_le (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) (A : ι → Finset V)
    (hdis : ∀ i j, i ≠ j → ∀ x y, ¬(x ∈ A i ↔ y ∈ A i) → ¬(x ∈ A j ↔ y ∈ A j) → w x y = 0) :
    ∑ i, cutEntropy (fun x y => w x y * (φ y - φ x) ^ 2) (A i) ≤ strutEnergy w φ := by
  classical
  set f : V → V → ℝ := fun x y => w x y * (φ y - φ x) ^ 2 with hf
  have hfs : ∀ x y, f x y = f y x := fun x y => by simp only [hf]; rw [hs x y]; ring
  have hf0 : ∀ x y, 0 ≤ f x y := fun x y => mul_nonneg (hw x y) (sq_nonneg _)
  have hpt : ∀ x y, ∑ i, (if ¬(x ∈ A i ↔ y ∈ A i) then f x y else 0) ≤ f x y := by
    intro x y
    by_cases hex : ∃ i, ¬(x ∈ A i ↔ y ∈ A i)
    · obtain ⟨i, hi⟩ := hex
      by_cases hwz : w x y = 0
      · have : f x y = 0 := by simp only [hf]; rw [hwz, zero_mul]
        simp [this]
      · rw [Finset.sum_eq_single i]
        · rw [ite_eq_left hi]
        · intro j _ hji
          exact ite_eq_right fun hj => hwz (hdis i j hji.symm x y hi hj)
        · intro h; exact absurd (Finset.mem_univ i) h
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right (not_not.mpr (hex i))]
      exact hf0 x y
  have h2 : ∀ i, 2 * cutEntropy f (A i) =
      ∑ x, ∑ y, (if ¬(x ∈ A i ↔ y ∈ A i) then f x y else 0) := by
    intro i
    have h := cut_compl f hfs (A i)
    have : 2 * cutEntropy f (A i) = cutEntropy f (A i) + cutEntropy f (A i)ᶜ := by
      rw [h]; ring
    rw [this]; unfold cutEntropy
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ A i <;> by_cases hy : y ∈ A i <;> simp [hx, hy]
  have h3 : 2 * ∑ i, cutEntropy f (A i) ≤ ∑ x, ∑ y, f x y := by
    rw [Finset.mul_sum]; simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun y _ => hpt x y
  unfold strutEnergy; linarith

/-- Nested-surface bound: for regions whose boundaries share no strut,
    Σ_i M(A_i)²/S(A_i) ≤ |W|/(2πG). One region gives `mass_sq_le_entropy_binding`. -/
theorem QTSTruss.nested_binding (T : QTSTruss V) (A : ι → Finset V)
    (hdis : ∀ i j, i ≠ j → ∀ x y, ¬(x ∈ A i ↔ y ∈ A i) → ¬(x ∈ A j ↔ y ∈ A j) → T.w x y = 0) :
    ∑ i, T.mass (A i) ^ 2 / T.entropy (A i) ≤ -T.selfEnergy / (2 * π * T.G) := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  have h1 : ∀ i, (4 * π * T.G) ^ 2 * (T.mass (A i) ^ 2 / T.entropy (A i)) ≤
      cutEntropy (fun x y => T.w x y * (T.φ y - T.φ x) ^ 2) (A i) := by
    intro i
    have h := flux_sq_le_crossing T.w T.w_nonneg T.φ (A i)
    rw [T.gauss, mul_pow] at h
    rw [← mul_div_assoc]
    refine div_le_of_le_mul₀ (cut_nonneg _ T.w_nonneg _)
      (cut_nonneg _ (fun x y => mul_nonneg (T.w_nonneg x y) (sq_nonneg _)) _) ?_
    unfold QTSTruss.entropy; linarith
  have h2 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i).trans
    (disjoint_cuts_energy_le T.w T.w_symm T.w_nonneg T.φ A hdis)
  rw [← Finset.mul_sum] at h2
  have e : strutEnergy T.w T.φ = 8 * π * T.G * (-T.selfEnergy) := by
    rw [T.selfEnergy_eq]; field_simp
  rw [e] at h2
  rw [le_div_iff₀ (by positivity)]
  have h8 : 0 < 8 * π * T.G := by positivity
  refine le_of_mul_le_mul_left ?_ h8
  linarith

end NestedCuts

namespace ShellTruss
variable (T : ShellTruss)

/-- Outside the mass, climbing m shells from shell N costs 4πGM Σ 1/w. -/
theorem climb (N : ℕ) (hvac : ∀ i, N < i → T.m i = 0) (m : ℕ) :
    T.φ (N + m) - T.φ N =
      4 * π * T.G * T.enclosed N * ∑ k ∈ Finset.range m, 1 / T.w (k + N) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hg := T.shell_gauss (N + m)
    rw [T.enclosed_const N hvac (N + m) (by omega)] at hg
    have hw := (T.w_pos (m + N)).ne'
    rw [Finset.sum_range_succ, mul_add, ← ih, ← hg, add_comm m N, ← add_assoc]
    rw [add_comm m N] at hw
    field_simp; ring

/-- Escape is possible if a finite potential energy per unit mass reaches every outer shell. -/
def Escapable (N : ℕ) : Prop := ∃ E, ∀ m, T.φ (N + m) - T.φ N ≤ E

/-- Escape criterion: an isolated mass can be escaped iff Σ 1/w n converges. -/
theorem escape_iff (N : ℕ) (hM : 0 < T.enclosed N) (hvac : ∀ i, N < i → T.m i = 0) :
    T.Escapable N ↔ Summable fun n => 1 / T.w n := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  have hc : 0 < 4 * π * T.G * T.enclosed N := by positivity
  have h0 : ∀ k, 0 ≤ 1 / T.w (k + N) := fun k => (one_div_pos.mpr (T.w_pos _)).le
  rw [← summable_nat_add_iff N]
  constructor
  · rintro ⟨E, hE⟩
    refine summable_of_sum_range_le (c := E / (4 * π * T.G * T.enclosed N)) h0 fun m => ?_
    rw [le_div_iff₀ hc, mul_comm, ← T.climb N hvac m]; exact hE m
  · intro hs
    refine ⟨4 * π * T.G * T.enclosed N * ∑' k, 1 / T.w (k + N), fun m => ?_⟩
    rw [T.climb N hvac m]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun k _ => h0 k) hc.le

/-- If orbital speeds outside a mass stayed constant for ever on equally spaced shells, nothing
    could escape it. So a truss with flat rotation curves from w ∝ r must stop being flat, or
    end, before escape is possible. -/
theorem flat_rotation_no_escape (N : ℕ) (hM : 0 < T.enclosed N)
    (hvac : ∀ i, N < i → T.m i = 0) (hr : ∀ n, T.r n = (n + 1) * T.a)
    (hflat : ∀ n ≥ N, T.orbitalSpeedSq n = T.orbitalSpeedSq N) : ¬ T.Escapable N := by
  rw [T.escape_iff N hM hvac]
  intro hs
  have hκ := (T.flat_rotation_iff N hM hvac).mp hflat
  have hq : 0 < T.w N / T.r N := div_pos (T.w_pos N) (T.r_pos N)
  have ha := T.a_pos
  have hs1 := ((summable_nat_add_iff N).mpr hs).mul_left (T.w N / T.r N * T.a)
  have e : (fun k : ℕ => T.w N / T.r N * T.a * (1 / T.w (k + N))) =
      fun k : ℕ => 1 / ((k + (N + 1) : ℕ) : ℝ) := by
    funext k
    have h1 := hκ (k + N) (by omega)
    have hrk := T.r_pos (k + N); have hwk := T.w_pos (k + N)
    rw [← h1, hr (k + N)]
    push_cast
    have : (0 : ℝ) < k + N + 1 := by positivity
    field_simp; ring
  rw [e] at hs1
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) (N + 1)).mp hs1)

/-- With area-law cuts, w = κ(n+1)², escape is possible. -/
theorem area_law_escape (N : ℕ) (hM : 0 < T.enclosed N) (hvac : ∀ i, N < i → T.m i = 0)
    (κ : ℝ) (hw : ∀ n, T.w n = κ * (n + 1) ^ 2) : T.Escapable N := by
  rw [T.escape_iff N hM hvac]
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine (h.mul_left κ⁻¹).congr fun n => ?_
  rw [hw n]; push_cast; rw [one_div, one_div, mul_inv]

end ShellTruss

/-! ## §49 Galaxies as a test of the truss

Two facts are measured in galaxies: outer rotation curves are flat, and M ∝ v^β with β close to 4
(the baryonic Tully–Fisher relation; Lelli et al. 2019 find β = 3.85 ± 0.09). Without unseen
mass, a truss would have to produce both from its struts.

**No-go.** If each strut's pull is proportional to its potential difference and the struts are
the same for every galaxy, then v² ∝ M at a given radius, i.e. β = 2
(`linear_truss_not_tully_fisher`). Making curves flat through w ∝ r (§46) does not help.

**Slope–entropy relation.** Let cut weight grow as S = C·r^d and let struts respond as a power,
flux = S·g^p. Then curves are flat iff p = d (`flat_iff_response_eq_dimension`), and then
M = C·v^(2d) (`tully_fisher_slope`): the Tully–Fisher slope is twice the exponent with which
entanglement grows, β = 2d. The measured slope gives d = 1.93 ± 0.05, near the area law d = 2 and
far from d = 1. So if QTS is to explain galaxies without unseen mass, cuts must keep the area law
and it is the strut response that must change, to flux ∝ g² at weak field.

With d = p = 2 this is the deep limit of Milgrom's MOND (1983), and `softField` is MOND's "simple"
interpolating function. MOND has its own known problems (galaxy clusters, cosmology), the law is
an input here (§56 tests one origin for it, which fails), `softField` conflicts with solar-system
tracking (§56), and ordinary struts plus unseen mass remain possible. Generalized deep-MOND laws
with an adjustable slope are already in the literature: a 2026 paper (doi
10.3389/fspas.2026.1890948, seen only in a search summary) gives slope 2(1 + p) for its own
parameter p. What is specific here is reading d as the growth exponent of the cut weight. -/

/-- With linear struts, v² at a given shell is a constant of the truss times the mass inside. -/
theorem ShellTruss.speedSq_linear (T : ShellTruss) (n : ℕ) :
    T.orbitalSpeedSq n = 4 * π * T.G * T.r n / (T.w n * T.a) * T.enclosed n := by
  unfold ShellTruss.orbitalSpeedSq; rw [T.field_eq]; ring

/-- No-go: two different masses in the same linear truss cannot both obey v⁴ = K·M. -/
theorem linear_truss_not_tully_fisher (T₁ T₂ : ShellTruss) (n : ℕ) (K : ℝ) (hK : 0 < K)
    (hG : T₁.G = T₂.G) (ha : T₁.a = T₂.a) (hr : T₁.r n = T₂.r n) (hw : T₁.w n = T₂.w n)
    (h₁ : 0 < T₁.enclosed n) (h₂ : 0 < T₂.enclosed n) (hne : T₁.enclosed n ≠ T₂.enclosed n) :
    ¬ (T₁.orbitalSpeedSq n ^ 2 = K * T₁.enclosed n ∧
       T₂.orbitalSpeedSq n ^ 2 = K * T₂.enclosed n) := by
  rintro ⟨e1, e2⟩
  rw [T₁.speedSq_linear, hG, ha, hr, hw] at e1
  rw [T₂.speedSq_linear] at e2
  set c := 4 * π * T₂.G * T₂.r n / (T₂.w n * T₂.a)
  have k1 : c ^ 2 * T₁.enclosed n = K := by
    apply mul_right_cancel₀ h₁.ne'; linarith
  have k2 : c ^ 2 * T₂.enclosed n = K := by
    apply mul_right_cancel₀ h₂.ne'; linarith
  have hc : c ^ 2 ≠ 0 := by
    intro h; rw [h, zero_mul] at k1; exact hK.ne k1
  exact hne (mul_left_cancel₀ hc (k1.trans k2.symm))

/-- Field at radius r when cut weight is C·r^d and flux = (cut weight)·g^p carries mass M
    (units absorbed in C). -/
noncomputable def powerField (C d p M r : ℝ) : ℝ := (M / (C * r ^ d)) ^ (1 / p)

/-- `powerField` solves the strut law C·r^d·g^p = M. -/
theorem powerField_law (C d p M r : ℝ) (hC : 0 < C) (hM : 0 < M) (hr : 0 < r) (hp : p ≠ 0) :
    C * r ^ d * powerField C d p M r ^ p = M := by
  have hrd := Real.rpow_pos_of_pos hr d
  unfold powerField
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp, Real.rpow_one]
  field_simp

theorem powerSpeedSq_eq (C d p M r : ℝ) (hC : 0 < C) (hM : 0 < M) (hr : 0 < r) :
    r * powerField C d p M r = (M / C) ^ (1 / p) * r ^ (1 - d / p) := by
  have e : M / (C * r ^ d) = M / C * r ^ (-d) := by
    rw [Real.rpow_neg hr.le, div_mul_eq_div_div, div_eq_mul_inv (M / C)]
  unfold powerField
  rw [e, Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  have e2 : 1 - d / p = 1 + -d * (1 / p) := by ring
  rw [e2, Real.rpow_add hr, Real.rpow_one]; ring

/-- Rotation curves are flat iff the response exponent equals the entropy exponent. -/
theorem flat_iff_response_eq_dimension (C d p M : ℝ) (hC : 0 < C) (hM : 0 < M) (hp : p ≠ 0) :
    (∀ r > 0, r * powerField C d p M r = 1 * powerField C d p M 1) ↔ p = d := by
  have hk : 0 < (M / C) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  constructor
  · intro h
    have h2 := h 2 two_pos
    rw [powerSpeedSq_eq C d p M 2 hC hM two_pos, powerSpeedSq_eq C d p M 1 hC hM one_pos,
      Real.one_rpow] at h2
    have h3 : (2 : ℝ) ^ (1 - d / p) = 1 := mul_left_cancel₀ hk.ne' h2
    have h4 : (1 - d / p) * Real.log 2 = 0 := by
      rw [← Real.log_rpow two_pos, h3, Real.log_one]
    have h5 : 1 - d / p = 0 :=
      (mul_eq_zero.mp h4).resolve_right (Real.log_pos one_lt_two).ne'
    have h6 : d / p = 1 := by linarith
    exact ((div_eq_one_iff_eq hp).mp h6).symm
  · rintro rfl r hr
    rw [powerSpeedSq_eq C p p M r hC hM hr, powerSpeedSq_eq C p p M 1 hC hM one_pos,
      div_self hp, sub_self, Real.rpow_zero, Real.rpow_zero]

/-- Slope–entropy relation: when curves are flat (p = d), M = C·(v²)^d = C·v^(2d). -/
theorem tully_fisher_slope (C d M r : ℝ) (hC : 0 < C) (hM : 0 < M) (hr : 0 < r) (hd : d ≠ 0) :
    M = C * (r * powerField C d d M r) ^ d := by
  rw [powerSpeedSq_eq C d d M r hC hM hr, div_self hd, sub_self, Real.rpow_zero, mul_one,
    ← Real.rpow_mul (by positivity), one_div_mul_cancel hd, Real.rpow_one]
  field_simp

/-- The measured slope 3.85 ± 0.09 puts the entropy exponent d = β/2 between 1.88 and 1.97. -/
theorem entropy_exponent_from_slope (β d : ℝ) (hβ : β = 2 * d) (h1 : 3.85 - 0.09 ≤ β)
    (h2 : β ≤ 3.85 + 0.09) : 1.88 ≤ d ∧ d ≤ 1.97 := by
  constructor <;> norm_num at * <;> linarith

/-- Struts that are ordinary at strong field and soft below a₀: flux ∝ g²/(g + a₀). Given the
    Newtonian field gN, this is the resulting field. -/
noncomputable def softField (gN a₀ : ℝ) : ℝ := (gN + Real.sqrt (gN ^ 2 + 4 * gN * a₀)) / 2

/-- `softField` is the only positive solution of g²/(g + a₀) = gN. -/
theorem softField_iff (gN a₀ g : ℝ) (hN : 0 < gN) (ha : 0 < a₀) (hg : 0 < g) :
    g ^ 2 / (g + a₀) = gN ↔ g = softField gN a₀ := by
  have hD : 0 ≤ gN ^ 2 + 4 * gN * a₀ := by positivity
  rw [div_eq_iff (by positivity)]
  unfold softField
  constructor
  · intro h
    have h1 : (2 * g - gN) ^ 2 = gN ^ 2 + 4 * gN * a₀ := by nlinarith
    have h2 : 0 ≤ 2 * g - gN := by
      by_contra hn
      push Not at hn
      nlinarith [mul_pos hN ha, mul_pos hg hg]
    rw [← h1, Real.sqrt_sq h2]; ring
  · intro h
    have hs := Real.sq_sqrt hD
    have : Real.sqrt (gN ^ 2 + 4 * gN * a₀) = 2 * g - gN := by rw [h]; ring
    rw [this] at hs; linarith

/-- Exact rotation law for soft struts: v⁴ = GM(a₀ + v²/r). The slope-4 law v⁴ = GMa₀ holds far
    out; once this response is chosen, the correction at finite radius is fixed. -/
theorem soft_rotation_law (G M a₀ r g : ℝ) (hr : 0 < r) (ha : 0 < a₀) (hg : 0 < g)
    (law : g ^ 2 / (g + a₀) = G * M / r ^ 2) :
    (g * r) ^ 2 = G * M * (a₀ + g * r / r) := by
  rw [div_eq_div_iff (by positivity) (by positivity)] at law
  rw [mul_div_assoc, div_self hr.ne', mul_one, mul_pow, law]; ring

/-! ## §50 Limits set by the spacing

**Jeans collapse on a truss.** Pressure resists collapse with ω² = 4s sin²(ka/2) (§3), gravity
drives it with −4πGρ. In the continuum short waves always win. On a truss the pressure term is at
most 4s, so above ρ = s/(πG) every wavelength collapses (`all_modes_collapse_iff`). With c = a√s
and a = ℓ_p that density is c⁵/(πħG²), the Planck density over π (`critical_density_planck`).
This uses the usual Jeans assumption of a uniform background and linear, Newtonian gravity, which
cannot be trusted at that density; it says where the model's own pressure support ends.

**Light timing.** Truss light has group speed c·cos(ka/2), so high-energy light lags by a
fraction at most (ka)²/8. Quadratic-dispersion limits quote v = c(1 − (3/2)(E/E₂)²), which makes
the truss value E₂ = √12·ħc/a. LHAASO's GRB 221009A limit, E₂ > 6 × 10⁻⁸ E_P, then requires
a < 6 × 10⁷ ℓ_p along a truss axis (`spacing_bound`). A Planck-scale truss passes easily. -/

/-- Squared frequency of a density wave on a self-gravitating truss. -/
noncomputable def jeansSq (s a G ρ k : ℝ) : ℝ :=
  4 * s * Real.sin (k * a / 2) ^ 2 - 4 * π * G * ρ

/-- Every wavelength collapses iff the density exceeds s/(πG). -/
theorem all_modes_collapse_iff (s a G ρ : ℝ) (hs : 0 ≤ s) (ha : a ≠ 0) :
    (∀ k, jeansSq s a G ρ k < 0) ↔ s < π * G * ρ := by
  unfold jeansSq
  constructor
  · intro h
    have h1 := h (π / a)
    have e : π / a * a / 2 = π / 2 := by field_simp
    rw [e, Real.sin_pi_div_two] at h1
    linarith
  · intro h k
    have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one (k * a / 2)) hs
    linarith

/-- With truss signal speed c = a√s and a = ℓ_p, the critical density s/(πG) is c⁵/(πħG²). -/
theorem critical_density_planck (K : Consts) (s : ℝ) (hs : s = K.c ^ 2 / lp K ^ 2) :
    s / (π * K.G) = K.c ^ 5 / (K.ħ * K.G ^ 2) / π := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos; have := Real.pi_pos
  rw [hs, lp_sq]; unfold lp2; field_simp

/-- Group speed of truss light: dω/dk = c·cos(ka/2) for ω = (2c/a) sin(ka/2). -/
theorem truss_group_speed (c a k : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun k => 2 * c / a * Real.sin (k * a / 2)) (c * Real.cos (k * a / 2)) k := by
  have h := ((((hasDerivAt_id' k).mul_const a).div_const 2).sin).const_mul (2 * c / a)
  refine h.congr_deriv ?_
  field_simp

/-- The fractional lag 1 − v/c of truss light lies between 0 and (ka)²/8. -/
theorem truss_light_lag (a k : ℝ) :
    0 ≤ 1 - Real.cos (k * a / 2) ∧ 1 - Real.cos (k * a / 2) ≤ (k * a) ^ 2 / 8 := by
  refine ⟨by linarith [Real.cos_le_one (k * a / 2)], ?_⟩
  have := Real.one_sub_sq_div_two_le_cos (x := k * a / 2)
  nlinarith

/-- Matching (E·a/ħc)²/8 to (3/2)(E/E₂)² gives E₂² = 12(ħc/a)²; a limit E₂ > 6 × 10⁻⁸ ħc/ℓ_p
    then gives a < 6 × 10⁷ ℓ_p. -/
theorem spacing_bound (hc a l E₂ : ℝ) (h0 : 0 < hc) (ha : 0 < a) (hl : 0 < l)
    (hmatch : E₂ ^ 2 = 12 * (hc / a) ^ 2) (hlim : 6e-8 * (hc / l) < E₂) : a < 6e7 * l := by
  have h1 : (6e-8 * (hc / l)) ^ 2 < 12 * (hc / a) ^ 2 := by
    rw [← hmatch]; exact pow_lt_pow_left₀ hlim (by positivity) two_ne_zero
  have h2 : (6e-8 * (hc / l)) ^ 2 = hc ^ 2 * (36e-16 / l ^ 2) := by ring
  have h3 : 12 * (hc / a) ^ 2 = hc ^ 2 * (12 / a ^ 2) := by ring
  rw [h2, h3] at h1
  have h4 := lt_of_mul_lt_mul_left h1 (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h4
  by_contra hn
  push Not at hn
  have h5 : (6e7 * l) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
  have : 0 < l ^ 2 := by positivity
  norm_num at h4 h5
  nlinarith

/-! ## §51 Lensing, evaporation, inspiral

Standard results whose input laws are taken from GR and Hawking (1974), not from the truss. -/

/-- Einstein ring: deflection 4GM/(c²b) with impact parameter b = θ·D_L, on a source straight
    behind the lens, gives θ² = 4GM·D_LS/(c²·D_L·D_S). -/
theorem einstein_ring (G M c θ DL DS DLS : ℝ) (hc : c ≠ 0) (hθ : θ ≠ 0) (hL : DL ≠ 0)
    (hS : DS ≠ 0) (lens : θ = 4 * G * M / (c ^ 2 * (θ * DL)) * DLS / DS) :
    θ ^ 2 = 4 * G * M * DLS / (c ^ 2 * DL * DS) := by
  have h : θ * θ = θ * (4 * G * M / (c ^ 2 * (θ * DL)) * DLS / DS) := by rw [← lens]
  rw [sq, h]; field_simp

/-- Hawking evaporation Ṁ = −k/M² burns M³ at the constant rate 3k, so lifetime ∝ M³. -/
theorem evaporation_rate (M : ℝ → ℝ) (k t : ℝ) (hM : M t ≠ 0)
    (law : HasDerivAt M (-k / M t ^ 2) t) : HasDerivAt (fun s => M s ^ 3) (-3 * k) t := by
  refine (law.fun_pow 3).congr_deriv ?_
  push_cast; field_simp

/-- Gravitational-wave inspiral ṙ = −β/r³ (Peters 1964) shrinks r⁴ at the constant rate 4β, so
    the time to merge is r⁴/(4β). -/
theorem inspiral_rate (r : ℝ → ℝ) (β t : ℝ) (hr : r t ≠ 0)
    (law : HasDerivAt r (-β / r t ^ 3) t) : HasDerivAt (fun s => r s ^ 4) (-4 * β) t := by
  refine (law.fun_pow 4).congr_deriv ?_
  push_cast; field_simp

/-! ## §52 Clearing space junk

Four questions for a clean-up campaign.

**How much?** In the simplest Kessler model the number N of objects changes at the rate
L − (1/τ + ρ)N + βN²: launches L, natural decay in time τ, active removal of a fraction ρ per
year, and collisions β. A steady state exists iff 1/τ + ρ ≥ 2√(βL) (`removal_needed`). Below that
the population grows from every starting point.

**Which first?** Let w x y be the collision risk of the pair x, y. Removing a set A removes the
risk inside A plus the *cut* between A and the rest, the same cut as in §9 (`removedRisk_eq`).
Taking the objects of highest individual risk removes at least half of what the best possible
choice of the same size would (`greedy_half`).

**What does it cost?** Lowering perigee from r₁ to r₂ takes
Δv = √(μ/r₁)(1 − √(2r₂/(r₁ + r₂))), and propellant follows the rocket equation.

**How long without an engine?** With constant air density, √(radius) falls at a constant rate, so
a drag sail that multiplies area-to-mass divides the time by the same factor.

These are standard models with one kind of object, one altitude band and averaged risk. Real
planning needs measured L, τ, β and w, and a full simulation; NASA's (Liou et al.) find that
removing about five large objects a year roughly stabilises low Earth orbit. -/

/-- Rate of change of the debris count; k = 1/τ + ρ is the total clearing rate. -/
noncomputable def debrisRate (L k β N : ℝ) : ℝ := L - k * N + β * N ^ 2

/-- Too little clearing: the population grows whatever its size. -/
theorem kessler_runaway (L k β N : ℝ) (hβ : 0 < β) (h : k ^ 2 < 4 * β * L) :
    0 < debrisRate L k β N := by
  unfold debrisRate
  have h1 : 0 < 4 * β * (L - k * N + β * N ^ 2) := by nlinarith [sq_nonneg (2 * β * N - k)]
  exact pos_of_mul_pos_right h1 (by positivity)

/-- A steady population exists iff k² ≥ 4βL. -/
theorem steady_iff (L k β : ℝ) (hk : 0 < k) (hβ : 0 < β) :
    (∃ N > 0, debrisRate L k β N = 0) ↔ 4 * β * L ≤ k ^ 2 := by
  constructor
  · rintro ⟨N, _, hN⟩
    by_contra h
    exact (kessler_runaway L k β N hβ (not_le.mp h)).ne' hN
  · intro h
    have hs := Real.sq_sqrt (sub_nonneg.mpr h)
    refine ⟨(k + Real.sqrt (k ^ 2 - 4 * β * L)) / (2 * β), by positivity, ?_⟩
    unfold debrisRate
    generalize Real.sqrt (k ^ 2 - 4 * β * L) = q at hs ⊢
    field_simp
    linarith

/-- Removal needed: with decay time τ, the smallest removal fraction per year that allows a
    steady population is 2√(βL) − 1/τ. -/
theorem removal_needed (L τ ρ β : ℝ) (hL : 0 < L) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hβ : 0 < β) :
    (∃ N > 0, debrisRate L (1 / τ + ρ) β N = 0) ↔ 2 * Real.sqrt (β * L) - 1 / τ ≤ ρ := by
  have hk : 0 < 1 / τ + ρ := by positivity
  rw [steady_iff L _ β hk hβ]
  have e : 4 * β * L = (2 * Real.sqrt (β * L)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [e, sq_le_sq₀ (by positivity) hk.le, sub_le_iff_le_add, add_comm ρ]

/-- Tipping point: above N₊ = (k + √(k² − 4βL))/(2β) collisions outrun clearing, even when a
    steady state exists. Clean-up has to happen before N₊ is passed. -/
theorem tipping_point (L k β N : ℝ) (hβ : 0 < β) (h : 4 * β * L ≤ k ^ 2)
    (hN : (k + Real.sqrt (k ^ 2 - 4 * β * L)) / (2 * β) < N) : 0 < debrisRate L k β N := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr h)
  have h0 := Real.sqrt_nonneg (k ^ 2 - 4 * β * L)
  rw [div_lt_iff₀ (by positivity)] at hN
  have h1 : 0 < 4 * β * (L - k * N + β * N ^ 2) := by
    nlinarith [mul_pos (sub_pos.mpr hN) (sub_pos.mpr hN)]
  exact pos_of_mul_pos_right h1 (by positivity)

section Targets
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Collision risk among the objects of B, each pair counted once (w x x = 0 is intended). -/
noncomputable def pairRisk (w : V → V → ℝ) (B : Finset V) : ℝ :=
  (∑ x ∈ B, ∑ y ∈ B, w x y) / 2

/-- Risk that disappears when the objects of A are removed. -/
noncomputable def removedRisk (w : V → V → ℝ) (A : Finset V) : ℝ :=
  pairRisk w Finset.univ - pairRisk w Aᶜ

/-- One object's own risk: the sum over everything it could hit. -/
def objectRisk (w : V → V → ℝ) (x : V) : ℝ := ∑ y, w x y

/-- Removed risk = risk inside A + the cut between A and the rest. -/
theorem removedRisk_eq (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (A : Finset V) :
    removedRisk w A = pairRisk w A + cutEntropy w A := by
  have hsw : ∑ x ∈ Aᶜ, ∑ y ∈ A, w x y = ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hs y x
  have htot : ∑ x, ∑ y, w x y = (∑ x ∈ A, ∑ y ∈ A, w x y + ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y)
      + (∑ x ∈ Aᶜ, ∑ y ∈ A, w x y + ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, w x y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_sum_compl A]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => (Finset.sum_add_sum_compl A _).symm
  rw [cut_eq]; unfold removedRisk pairRisk
  rw [htot, hsw]; ring

/-- Adding up individual risks counts the pairs inside A twice. -/
theorem sum_objectRisk (w : V → V → ℝ) (A : Finset V) :
    ∑ x ∈ A, objectRisk w x = 2 * pairRisk w A + cutEntropy w A := by
  rw [cut_eq]; unfold objectRisk pairRisk
  rw [mul_div_cancel₀ _ two_ne_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_add_sum_compl A _).symm

omit [Fintype V] in
/-- If every object of T scores at least as high as every object outside T, then T has the
    largest total score among sets of its size. -/
theorem top_sum_max (f : V → ℝ) (S T : Finset V) (hc : S.card = T.card)
    (htop : ∀ t ∈ T, ∀ s, s ∉ T → f s ≤ f t) : ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x := by
  have h1 : (S \ T).card = (T \ S).card := by
    have a := Finset.card_sdiff_add_card_inter S T
    have b := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at b; omega
  have h2 : ∑ x ∈ S \ T, f x ≤ ∑ x ∈ T \ S, f x := by
    let e := Finset.equivOfCardEq h1
    rw [← Finset.sum_coe_sort (S \ T), ← Finset.sum_coe_sort (T \ S), ← e.sum_comp]
    exact Finset.sum_le_sum fun x _ =>
      htop _ (Finset.mem_sdiff.mp (e x).2).1 _ (Finset.mem_sdiff.mp x.2).2
  have a := Finset.sum_inter_add_sum_sdiff S T f
  have b := Finset.sum_inter_add_sum_sdiff T S f
  rw [Finset.inter_comm] at b; linarith

/-- Greedy guarantee: removing the objects of highest individual risk removes at least half as
    much risk as any other choice of the same number of objects. -/
theorem greedy_half (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (S T : Finset V) (hc : S.card = T.card)
    (htop : ∀ t ∈ T, ∀ s, s ∉ T → objectRisk w s ≤ objectRisk w t) :
    removedRisk w S / 2 ≤ removedRisk w T := by
  have h := top_sum_max (objectRisk w) S T hc htop
  rw [sum_objectRisk, sum_objectRisk] at h
  rw [removedRisk_eq w hs, removedRisk_eq w hs]
  have p : 0 ≤ pairRisk w S := div_nonneg
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hw x y) zero_le_two
  linarith [cut_nonneg w hw T]

end Targets

/-- Speed change to drop perigee from a circular orbit of radius r₁ to radius r₂. -/
noncomputable def deorbitDv (μ r₁ r₂ : ℝ) : ℝ :=
  Real.sqrt (μ / r₁) * (1 - Real.sqrt (2 * r₂ / (r₁ + r₂)))

/-- `deorbitDv` from orbital energy: the transfer ellipse has semi-major axis (r₁ + r₂)/2, and its
    speed v at r₁ obeys v² = μ(2/r₁ − 2/(r₁ + r₂)). -/
theorem deorbitDv_eq (μ r₁ r₂ vc v : ℝ) (hμ : 0 < μ) (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hc : 0 ≤ vc)
    (hv : 0 ≤ v) (circ : vc ^ 2 = μ / r₁) (visviva : v ^ 2 = μ * (2 / r₁ - 2 / (r₁ + r₂))) :
    vc - v = deorbitDv μ r₁ r₂ := by
  have e1 : vc = Real.sqrt (μ / r₁) := by rw [← circ, Real.sqrt_sq hc]
  have e2 : v = Real.sqrt (μ / r₁) * Real.sqrt (2 * r₂ / (r₁ + r₂)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hv, visviva]
    congr 1; field_simp; ring
  unfold deorbitDv; rw [mul_sub, mul_one, ← e1]; rw [← e1] at e2; rw [e2]

/-- From 800 km altitude to a 50 km perigee costs between 207 and 209 m/s. -/
theorem deorbit_800km : 207 < deorbitDv (SI.G * 5.972e24) 7171000 6421000 ∧
    deorbitDv (SI.G * 5.972e24) 7171000 6421000 < 209 := by
  have a1 : 7455 < Real.sqrt (SI.G * 5.972e24 / 7171000) := by
    apply Real.lt_sqrt_of_sq_lt; norm_num [SI]
  have a2 : Real.sqrt (SI.G * 5.972e24 / 7171000) < 7456 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [SI]
  have b1 : 0.972 < Real.sqrt (2 * 6421000 / (7171000 + 6421000)) := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have b2 : Real.sqrt (2 * 6421000 / (7171000 + 6421000)) < 0.9721 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold deorbitDv
  constructor <;> nlinarith

/-- Rocket equation: burning from total mass m₀ to m₁ gives Δv = u ln(m₀/m₁), so the propellant
    is m₁(e^(Δv/u) − 1). -/
theorem propellant_needed (m₀ m₁ u dv : ℝ) (h0 : 0 < m₀) (h1 : 0 < m₁) (hu : 0 < u)
    (rocket : dv = u * Real.log (m₀ / m₁)) : m₀ - m₁ = m₁ * (Real.exp (dv / u) - 1) := by
  rw [rocket, mul_div_cancel_left₀ _ hu.ne', Real.exp_log (by positivity)]; field_simp

/-- Drag decay ṙ = −Bδ√(μr), with area-to-mass factor B and air density δ, lowers √r at the
    constant rate Bδ√μ/2. -/
theorem drag_decay (r : ℝ → ℝ) (μ B δ t : ℝ) (hμ : 0 < μ) (hr : 0 < r t)
    (law : HasDerivAt r (-(B * δ * Real.sqrt (μ * r t))) t) :
    HasDerivAt (fun s => Real.sqrt (r s)) (-(B * δ * Real.sqrt μ / 2)) t := by
  refine (law.sqrt hr.ne').congr_deriv ?_
  have := Real.sqrt_pos.mpr hr
  rw [Real.sqrt_mul hμ.le]; field_simp

/-- Catching debris: when a catcher of mass M grabs mass m at relative speed u, the net or arm
    must absorb energy ½·mM/(m + M)·u². -/
theorem capture_energy (m M u v : ℝ) (hm : 0 < m) (hM : 0 < M)
    (momentum : (m + M) * v = m * u) :
    m * u ^ 2 / 2 - (m + M) * v ^ 2 / 2 = m * M / (m + M) * u ^ 2 / 2 := by
  have e : v = m * u / (m + M) := by field_simp; linarith
  rw [e]; field_simp; ring

/-- With the usual 40 J/g threshold, an impact at 10 km/s shatters a satellite of mass M iff the
    impactor weighs at least M/1250. -/
theorem shatter_mass (m M : ℝ) (hM : 0 < M) :
    40000 ≤ m * 10000 ^ 2 / 2 / M ↔ M / 1250 ≤ m := by
  rw [le_div_iff₀ hM]; constructor <;> intro h <;> linarith

/-! ## §53 ER = EPR: wormholes as entangled struts

Maldacena and Susskind (2013) conjectured that an Einstein–Rosen bridge (ER) and an entangled
pair (EPR) are the same thing. What is proved here, and what is not:

* **ER.** The Schwarzschild slice has two mirror-image outside regions joined at a throat of
  radius 2m, the narrowest place there is (`throat_mirror`, `throat_narrowest`).
* **EPR.** The thermofield-double state is pure, but each side alone is exactly thermal
  (`tfd_reduced`), with entropy β⟨E⟩ + log Z. Its strongest correlations exceed every shared
  classical plan: 2√2 against 2 (`chsh_quantum`, `chsh_classical`).
* **The equality on a truss.** Two joints are connected by a chain of struts iff every cut
  between them carries entanglement (`connected_iff_entangled`). An EPR pair of dimension d adds
  exactly log d to every cut it crosses (`bridge_entropy`), and the pull of gravity through a
  lone bridge is set by that bridge's entanglement (`bridge_mass`).
* **Size.** A throat of horizon area is N entangled qubit pairs with N log 2 = A/(4ℓ_p²)
  (`throat_from_pairs`).

In QTS a strut's weight *is* its entanglement, so the truss equality follows from that modelling
choice together with graph theory. It does not prove the conjecture about nature. That no message
crosses the bridge is `no_signaling` (§20). -/

section ThroatGeometry

/-- Areal radius of the Schwarzschild slice in isotropic coordinate s; m = GM/c². -/
noncomputable def arealRadius (m s : ℝ) : ℝ := s * (1 + m / (2 * s)) ^ 2

/-- The two sides are mirror images: s and m²/(4s) have the same areal radius. -/
theorem throat_mirror (m s : ℝ) (hm : 0 < m) (hs : 0 < s) :
    arealRadius m (m ^ 2 / (4 * s)) = arealRadius m s := by
  unfold arealRadius; field_simp; ring

theorem arealRadius_sub (m s : ℝ) (hs : 0 < s) :
    arealRadius m s - 2 * m = s * (1 - m / (2 * s)) ^ 2 := by
  unfold arealRadius; field_simp; ring

/-- The throat is the horizon: the radius is never below 2m, and equals 2m only at s = m/2. -/
theorem throat_narrowest (m s : ℝ) (hs : 0 < s) :
    2 * m ≤ arealRadius m s ∧ (arealRadius m s = 2 * m ↔ s = m / 2) := by
  have h := arealRadius_sub m s hs
  constructor
  · have : 0 ≤ s * (1 - m / (2 * s)) ^ 2 := by positivity
    linarith
  · rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right hs.ne', sq_eq_zero_iff, sub_eq_zero,
      eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith

end ThroatGeometry

section Thermofield
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- |TFD⟩⟨TFD| for |TFD⟩ = Σ_a √p_a |a a⟩. With p_a = 1/d this is `maxEnt`. -/
noncomputable def tfd (p : n → ℝ) : Matrix (n × n) (n × n) ℂ :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then ((Real.sqrt (p x.1) * Real.sqrt (p y.1) : ℝ) : ℂ) else 0

/-- One side of the thermofield double is the mixed state with probabilities p. -/
theorem tfd_reduced (p : n → ℝ) (hp : ∀ a, 0 ≤ p a) :
    reducedB (tfd p) = Matrix.diagonal fun a => (p a : ℂ) := by
  ext b b'
  simp only [reducedB, tfd, Matrix.diagonal_apply]
  by_cases h : b = b'
  · subst h
    simp [Finset.sum_ite_eq', -Complex.ofReal_mul, Real.mul_self_sqrt (hp b)]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun hh => h (hh.1.symm.trans hh.2)

omit [DecidableEq n] in
/-- For thermal probabilities e^(−βE)/Z the entanglement entropy is β⟨E⟩ + log Z. -/
theorem tfd_entropy [Nonempty n] (β : ℝ) (E : n → ℝ) (Z : ℝ)
    (hZ : Z = ∑ a, Real.exp (-β * E a)) :
    ∑ a, Real.negMulLog (Real.exp (-β * E a) / Z)
      = β * ∑ a, Real.exp (-β * E a) / Z * E a + Real.log Z := by
  have hZ0 : 0 < Z := by
    rw [hZ]; exact Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  have h1 : ∑ a, Real.exp (-β * E a) / Z = 1 := by
    rw [← Finset.sum_div, ← hZ, div_self hZ0.ne']
  have h2 : ∀ a, Real.negMulLog (Real.exp (-β * E a) / Z)
      = β * (Real.exp (-β * E a) / Z * E a) + Real.exp (-β * E a) / Z * Real.log Z := by
    intro a
    rw [Real.negMulLog, Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]; ring
  simp only [h2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]

end Thermofield

section Bell

/-- Two-valued measurement along direction θ. -/
noncomputable def spinObs (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ]

/-- ⟨Φ| O(a) ⊗ O(b) |Φ⟩ in the qubit pair |Φ⟩ = (|00⟩ + |11⟩)/√2. -/
noncomputable def pairCorr (a b : ℝ) : ℝ :=
  (∑ i, ∑ j, spinObs a i j * spinObs b i j) / 2

/-- `pairCorr` is the expectation value in the state with amplitudes δᵢⱼ/√2. -/
theorem pairCorr_from_state (a b : ℝ) :
    ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
      (if i = i' then 1 / Real.sqrt 2 else 0) * (spinObs a i j * spinObs b i' j') *
        (if j = j' then 1 / Real.sqrt 2 else 0) = pairCorr a b := by
  have h : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two, one_mul]
  unfold pairCorr
  simp only [Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul,
    mul_zero, add_zero, zero_add]
  linear_combination (spinObs a 0 0 * spinObs b 0 0 + spinObs a 0 1 * spinObs b 0 1 +
    spinObs a 1 0 * spinObs b 1 0 + spinObs a 1 1 * spinObs b 1 1) * h

theorem pairCorr_eq (a b : ℝ) : pairCorr a b = Real.cos (a - b) := by
  unfold pairCorr spinObs
  simp [Fin.sum_univ_two, Real.cos_sub]; ring

/-- The entangled pair reaches 2√2. -/
theorem chsh_quantum :
    pairCorr 0 (π / 4) + pairCorr 0 (-(π / 4)) + pairCorr (π / 2) (π / 4)
      - pairCorr (π / 2) (-(π / 4)) = 2 * Real.sqrt 2 := by
  simp only [pairCorr_eq]
  have e1 : (0 : ℝ) - π / 4 = -(π / 4) := by ring
  have e2 : (0 : ℝ) - -(π / 4) = π / 4 := by ring
  have e3 : π / 2 - π / 4 = π / 4 := by ring
  have e4 : π / 2 - -(π / 4) = π / 4 + π / 2 := by ring
  rw [e1, e2, e3, e4, Real.cos_neg, Real.cos_add_pi_div_two, Real.cos_pi_div_four,
    Real.sin_pi_div_four]; ring

/-- Bell–CHSH: answers ±1 fixed by any shared classical plan l, drawn with probability p l, never
    exceed 2. So an EPR strut is not a classical member with hidden settings. -/
theorem chsh_classical {Λ : Type*} [Fintype Λ] (p A A' B B' : Λ → ℝ) (hp : ∀ l, 0 ≤ p l)
    (h1 : ∑ l, p l = 1) (hA : ∀ l, A l = 1 ∨ A l = -1) (hA' : ∀ l, A' l = 1 ∨ A' l = -1)
    (hB : ∀ l, B l = 1 ∨ B l = -1) (hB' : ∀ l, B' l = 1 ∨ B' l = -1) :
    |∑ l, p l * (A l * B l + A l * B' l + A' l * B l - A' l * B' l)| ≤ 2 := by
  have hpt : ∀ l, |A l * B l + A l * B' l + A' l * B l - A' l * B' l| ≤ 2 := by
    intro l
    rcases hA l with a | a <;> rcases hA' l with a' | a' <;> rcases hB l with b | b <;>
      rcases hB' l with b' | b' <;> rw [a, a', b, b'] <;> norm_num
  calc |∑ l, p l * (A l * B l + A l * B' l + A' l * B l - A' l * B' l)|
      ≤ ∑ l, |p l * (A l * B l + A l * B' l + A' l * B l - A' l * B' l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, p l * 2 := Finset.sum_le_sum fun l _ => by
        rw [abs_mul, abs_of_nonneg (hp l)]; exact mul_le_mul_of_nonneg_left (hpt l) (hp l)
    _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]

end Bell

section Bridges
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Zero entropy across ∂A means no strut leaves A. -/
theorem cut_zero_iff (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (A : Finset V) :
    cutEntropy w A = 0 ↔ ∀ x ∈ A, ∀ y, y ∉ A → w x y = 0 := by
  rw [cut_eq, Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => Finset.sum_nonneg fun y _ => hw x y)]
  refine forall₂_congr fun x _ => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw x y)]
  simp only [Finset.mem_compl]

/-- ER = EPR on a truss: a chain of struts joins a to b iff every region holding a but not b is
    entangled with its outside. Cut all the entanglement and space comes apart. -/
theorem connected_iff_entangled (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a b : V) :
    Relation.ReflTransGen (fun x y => 0 < w x y) a b ↔
      ∀ A : Finset V, a ∈ A → b ∉ A → 0 < cutEntropy w A := by
  classical
  constructor
  · intro h A ha hb
    refine (cut_nonneg w hw A).lt_of_ne fun h0 => hb ?_
    have hz := (cut_zero_iff w hw A).mp h0.symm
    clear hb
    induction h with
    | refl => exact ha
    | @tail y z _ hstep ih =>
      by_contra hc
      exact hstep.ne' (hz _ ih _ hc)
  · intro h
    by_contra hnot
    have hpos := h (Finset.univ.filter fun y => Relation.ReflTransGen (fun x y => 0 < w x y) a y)
      (by simp [Relation.ReflTransGen.refl]) (by simpa using hnot)
    refine hpos.ne' ((cut_zero_iff w hw _).mpr fun x hx y hy => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_contra hne
    exact hy (hx.tail ((hw x y).lt_of_ne (Ne.symm hne)))

/-- Join joints a and b by a bridge of entanglement e. -/
def addBridge (w : V → V → ℝ) (a b : V) (e : ℝ) : V → V → ℝ :=
  fun x y => w x y + if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then e else 0

/-- A bridge adds exactly its own entanglement to any cut that separates its mouths. -/
theorem bridge_entropy (w : V → V → ℝ) (a b : V) (e : ℝ) (A : Finset V) (ha : a ∈ A)
    (hb : b ∉ A) : cutEntropy (addBridge w a b e) A = cutEntropy w A + e := by
  unfold cutEntropy
  have h : ∀ x y, (if x ∈ A ∧ y ∉ A then addBridge w a b e x y else 0)
      = (if x ∈ A ∧ y ∉ A then w x y else 0) + if x = a then (if y = b then e else 0) else 0 := by
    intro x y
    unfold addBridge
    by_cases hx : x = a <;> by_cases hy : y = b
    · subst hx; subst hy; simp [ha, hb]
    · subst hx
      have : ¬ (x = b ∧ y = x) := fun h => hb (h.1 ▸ ha)
      simp [hy, this]
    · subst hy
      by_cases hxA : x ∈ A
      · have : x ≠ y := fun h => hb (h ▸ hxA)
        simp [hx, this]
      · simp [hx, hxA]
    · by_cases hc : x = b ∧ y = a
      · obtain ⟨rfl, rfl⟩ := hc; simp [hb, hx]
      · simp [hx, hc]
  simp only [h, Finset.sum_add_distrib]
  congr 1
  simp

omit [Fintype V] in
/-- An EPR pair of dimension d ≥ 2 connects its two ends, however far apart they were. -/
theorem epr_pair_connects (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a b : V) (d : ℕ)
    (hd : 2 ≤ d) : Relation.ReflTransGen (fun x y => 0 < addBridge w a b (Real.log d) x y) a b := by
  refine Relation.ReflTransGen.single ?_
  have : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd)
  have := hw a b
  simp only [addBridge, true_or, and_self, ↓reduceIte]
  linarith

/-- Mutual information of two regions, I = S(A) + S(B) − S(A ∪ B). -/
noncomputable def mutualInfo (w : V → V → ℝ) (A B : Finset V) : ℝ :=
  cutEntropy w A + cutEntropy w B - cutEntropy w (A ∪ B)

/-- For separate regions it is twice the entanglement of the struts running directly between. -/
theorem mutualInfo_eq (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (A B : Finset V)
    (hd : Disjoint A B) : mutualInfo w A B = 2 * ∑ x ∈ A, ∑ y ∈ B, w x y := by
  have hc : ∀ C : Finset V, cutEntropy w C =
      ∑ x ∈ C, objectRisk w x - ∑ x ∈ C, ∑ y ∈ C, w x y := by
    intro C; rw [sum_objectRisk]; unfold pairRisk; ring
  have hsw : ∑ x ∈ B, ∑ y ∈ A, w x y = ∑ x ∈ A, ∑ y ∈ B, w x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hs y x
  unfold mutualInfo
  simp only [hc, Finset.sum_union hd, Finset.sum_add_distrib]
  rw [hsw]; ring

/-- Monogamy: a region sharing all of its entanglement with B (I = 2S) shares none with C, so a
    fully used bridge has no third mouth. -/
theorem bridge_monogamy (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (A B C : Finset V) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hmax : mutualInfo w A B = 2 * cutEntropy w A) : mutualInfo w A C = 0 := by
  rw [mutualInfo_eq w hs A B hAB, cut_eq] at hmax
  rw [mutualInfo_eq w hs A C hAC]
  have hsub : B ∪ C ⊆ Aᶜ := by
    intro x hx
    rw [Finset.mem_compl]
    rcases Finset.mem_union.mp hx with h | h
    · exact fun ha => Finset.disjoint_left.mp hAB ha h
    · exact fun ha => Finset.disjoint_left.mp hAC ha h
  have h1 : ∑ x ∈ A, ∑ y ∈ B, w x y + ∑ x ∈ A, ∑ y ∈ C, w x y ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_union hBC]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hw x y
  have h2 : 0 ≤ ∑ x ∈ A, ∑ y ∈ C, w x y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hw x y
  linarith

/-- Gravity through a lone bridge: if a–b is the only strut between A and the rest, the net mass
    of A is (bridge entanglement) × (potential difference)/(4πG). No entanglement, no pull. -/
theorem QTSTruss.bridge_mass (T : QTSTruss V) (A : Finset V) (a b : V) (ha : a ∈ A) (hb : b ∉ A)
    (hlone : ∀ x ∈ A, ∀ y, y ∉ A → ¬(x = a ∧ y = b) → T.w x y = 0) :
    T.mass A = T.w a b * (T.φ b - T.φ a) / (4 * π * T.G) ∧ T.entropy A = T.w a b := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  have key : ∀ f : V → V → ℝ, (∀ x ∈ A, ∀ y, y ∉ A → ¬(x = a ∧ y = b) → f x y = 0) →
      ∑ x ∈ A, ∑ y ∈ Aᶜ, f x y = f a b := by
    intro f hf
    rw [Finset.sum_eq_single_of_mem a ha, Finset.sum_eq_single_of_mem b (Finset.mem_compl.mpr hb)]
    · exact fun y hy hne => hf a ha y (Finset.mem_compl.mp hy) fun h => hne h.2
    · exact fun x hx hne => Finset.sum_eq_zero fun y hy =>
        hf x hx y (Finset.mem_compl.mp hy) fun h => hne h.1
  constructor
  · have h := T.gauss A
    unfold boundaryFlux at h
    rw [key (fun x y => T.w x y * (T.φ y - T.φ x)) fun x hx y hy hn => by
      rw [hlone x hx y hy hn, zero_mul]] at h
    rw [eq_div_iff (by positivity)]; linarith
  · unfold QTSTruss.entropy; rw [cut_eq]; exact key T.w hlone

end Bridges

/-- N entangled qubit pairs, each worth log 2, carry a black hole's entropy iff its throat has
    area 4 log 2·ℓ_p² per pair. The area law is an input (§12). -/
theorem throat_from_pairs (K : Consts) (M N : ℝ) :
    N * Real.log 2 = bhEntropy K M ↔
      4 * π * (2 * K.G * M / K.c ^ 2) ^ 2 = 4 * Real.log 2 * lp2 K * N := by
  have := lp2_pos K
  rw [bhEntropy_area_law, eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- A black hole of one solar mass corresponds to about 1.5 × 10⁷⁷ entangled qubit pairs. -/
theorem solar_wormhole_pairs :
    1.4e77 < bhEntropy SI 1.989e30 / Real.log 2 ∧ bhEntropy SI 1.989e30 / Real.log 2 < 1.6e77 := by
  have hl := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
  have a := Real.log_two_gt_d9; have b := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d2; have p2 := Real.pi_lt_d2
  have e : bhEntropy SI 1.989e30 = π * (4 * SI.G * 1.989e30 ^ 2 / (SI.ħ * SI.c)) := by
    unfold bhEntropy; ring
  have c1 : 3.33e76 < 4 * SI.G * 1.989e30 ^ 2 / (SI.ħ * SI.c) := by norm_num [SI]
  have c2 : 4 * SI.G * 1.989e30 ^ 2 / (SI.ħ * SI.c) < 3.35e76 := by norm_num [SI]
  rw [e, lt_div_iff₀ hl, div_lt_iff₀ hl]
  constructor <;> nlinarith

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

/-! ## §55 Are we alone?

Let n be the number of other suitable planets and p the chance that one of them hosts what we are
looking for, independently. We are alone with probability (1 − p)^n. Nobody knows p, so no theorem
answers the question. What can be proved is how the answer depends on what we do not know.

* Everything turns on the product np: alone is likely when np ≪ 1, unlikely when np ≫ 1
  (`alone_lower`, `alone_upper`).
* Averaging hides loneliness: being unsure of p always makes "alone" at least as likely as the
  average estimate suggests (`uncertainty_favours_alone`), and an average of a million neighbours
  is compatible with a 99% chance of none (`crowded_average_empty_sky`). This is the core of
  Sandberg, Drexler and Ord, "Dissolving the Fermi Paradox" (2018).
* If observers are bound to find life at home, our own existence is no evidence that life is common
  (`own_existence_neutral`); that reading is debated, and the "self-indication" view disagrees. A
  second, independent case nearby would be strong evidence (`second_case_unlikely`).
* Silence from n planets limits p to 3/n at 95% confidence (`silence_bound`).
* Conversation needs long-lived neighbours: 4R² ≤ c²BL³ (`conversation_iff`).

This section does not use the truss. -/

/-- Chance that none of n independent planets hosts life, each doing so with probability p. -/
noncomputable def probAlone (p : ℝ) (n : ℕ) : ℝ := (1 - p) ^ n

/-- Drake's equation as a balance: if civilisations appear at rate B and each lasts a time L, the
    number N is steady exactly when N = B·L. -/
theorem drake_steady (B L N : ℝ) (hL : 0 < L) : B - N / L = 0 ↔ N = B * L := by
  rw [sub_eq_zero, eq_div_iff hL.ne']; exact eq_comm

/-- If np is small we are probably alone: P(alone) ≥ 1 − np. -/
theorem alone_lower (p : ℝ) (n : ℕ) (hp : p ≤ 1) : 1 - n * p ≤ probAlone p n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) n
  unfold probAlone
  calc 1 - n * p = 1 + n * (-p) := by ring
    _ ≤ (1 + -p) ^ n := h
    _ = (1 - p) ^ n := by rw [← sub_eq_add_neg]

/-- If np is large we are almost surely not alone: P(alone) ≤ e^(−np). -/
theorem alone_upper (p : ℝ) (n : ℕ) (hp : p ≤ 1) : probAlone p n ≤ Real.exp (-(n * p)) := by
  unfold probAlone
  calc (1 - p) ^ n ≤ (Real.exp (-p)) ^ n :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) n
    _ = Real.exp (-(n * p)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- Uncertainty favours loneliness (Jensen). If the expected number of neighbours is lam i with
    credence c i, the overall chance of none, Σ c·e^(−lam), is at least e^(−average). -/
theorem uncertainty_favours_alone {ι : Type*} [Fintype ι] (c lam : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h1 : ∑ i, c i = 1) : Real.exp (-∑ i, c i * lam i) ≤ ∑ i, c i * Real.exp (-lam i) := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := c) (p := fun i => -lam i)
    (fun i _ => hc i) h1 (fun i _ => Set.mem_univ _)
  simpa only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib] using h

/-- A crowded average with an empty sky: for any average m there are beliefs with that average
    number of neighbours and still at least a 99% chance of none. -/
theorem crowded_average_empty_sky (m : ℝ) :
    ∃ c lam : Fin 2 → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ ∑ i, c i * lam i = m ∧
      0.99 ≤ ∑ i, c i * Real.exp (-lam i) := by
  refine ⟨![0.99, 0.01], ![0, 100 * m], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]; ring
  · have := Real.exp_pos (-(100 * m))
    simp [Fin.sum_univ_two]; positivity

/-- If every observer is bound to find life at home, whether life is common or rare, both hypotheses
    give that observation probability 1 and the odds do not move. -/
theorem own_existence_neutral (common rare : ℝ) :
    common * 1 / (common * 1 + rare * 1) = common / (common + rare) := by simp

/-- If life is rare, a second independent case among k nearby worlds has probability at most kp.
    Finding one would therefore all but rule out small p. -/
theorem second_case_unlikely (p : ℝ) (k : ℕ) (hp : p ≤ 1) : 1 - probAlone p k ≤ k * p := by
  linarith [alone_lower p k hp]

/-- What silence says: if a perfect search of n planets finding nothing is to be no worse than a
    1-in-20 surprise, then p ≤ 3/n. -/
theorem silence_bound (p : ℝ) (n : ℕ) (hn : 0 < n) (hp : p ≤ 1) (h : 1 / 20 ≤ probAlone p n) :
    p ≤ 3 / n := by
  have h1 : 1 / 20 ≤ Real.exp (-(n * p)) := h.trans (alone_upper p n hp)
  have e3 : (20 : ℝ) < Real.exp 3 := by
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (three_ne_zero)
    rw [e]; refine lt_trans ?_ this; norm_num
  have h2 : Real.exp (-3) < Real.exp (-(n * p)) := by
    refine lt_of_lt_of_le ?_ h1
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) e3
  have h3 := Real.exp_lt_exp.mp h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn']; linarith

/-- Conversation: with N = BL civilisations spread over a disc of radius R, neighbours are about
    R/√N apart. A question and its answer fit in a lifetime L iff 4R² ≤ c²BL³. -/
theorem conversation_iff (R c B L : ℝ) (hR : 0 < R) (hc : 0 < c) (hB : 0 < B) (hL : 0 < L) :
    2 * (R / Real.sqrt (B * L)) / c ≤ L ↔ 4 * R ^ 2 ≤ c ^ 2 * B * L ^ 3 := by
  have hs : 0 < Real.sqrt (B * L) := Real.sqrt_pos.mpr (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ B * L by positivity)
  have e : 2 * (R / Real.sqrt (B * L)) / c = 2 * R / (Real.sqrt (B * L) * c) := by field_simp
  rw [e, div_le_iff₀ (by positivity), ← sq_le_sq₀ (by positivity) (by positivity)]
  have e2 : (L * (Real.sqrt (B * L) * c)) ^ 2 = c ^ 2 * B * L ^ 3 := by
    rw [mul_pow, mul_pow, hsq]; ring
  rw [e2, mul_pow]; norm_num

/-- For a galaxy of radius 50 000 light-years where one civilisation appears per century, they must
    last at least 10 000 years to exchange messages with a neighbour. -/
theorem galaxy_conversation (L : ℝ) (hL : 0 < L) :
    2 * (50000 / Real.sqrt (0.01 * L)) / 1 ≤ L ↔ 10000 ≤ L := by
  rw [conversation_iff 50000 1 0.01 L (by norm_num) one_pos (by norm_num) hL]
  have h : (10000 : ℝ) ^ 3 ≤ L ^ 3 ↔ 10000 ≤ L :=
    pow_le_pow_iff_left₀ (by norm_num) hL.le three_ne_zero
  rw [← h]; constructor <;> intro h <;> linarith

/-- Fermi's point: hopping between stars d apart at speed v, pausing time s at each, crosses a
    distance D in (D/d)(d/v + s). At 1% of light speed, 10 light-years a hop and 1000-year pauses,
    the whole 100 000 light-year galaxy takes 20 million years, a small part of its age. -/
theorem galaxy_crossing : (100000 / 10 : ℝ) * (10 / 0.01 + 1000) = 20000000 := by norm_num

/-! ## §56 How struts respond to weak gravity

§49 left one question open: does QTS force struts to answer weak gravity with flux ∝ g², as galaxies
without unseen mass require?

**The rules as they stand say no.** A strut storing energy ½wg² pulls with wg
(`strut_pull_linear`), and any continuous response that obeys superposition is proportional to g
(`superposition_linear`). With area-law cuts such curves are not flat
(`superposed_curves_not_flat`).

**A candidate extra rule.** Suppose a strut pulls through its thermal vibrations, at the temperature
kT = ħg/(2πc) that goes with acceleration g (Unruh; equipartition as in Verlinde 2010). When g is
small, vibrations freeze. A body with D-dimensional vibrations keeps the fraction (g/a_D)^D, so the
flux goes as g^(D+1), and with area-law cuts rotation curves are flat iff D = 1
(`flat_iff_one_dimensional`). Struts *are* one-dimensional. The full Debye formula confirms it: the
weak-field response is exactly quadratic in the limit (`debye_weak_field`). That one-dimensional
Debye vibrations give MOND was found by Li and Chang (2010, arXiv:1005.1169); the truss adds a
reason for the one dimension, and a strut length to test it with.

**It fails two tests.**
* *Scale.* Strut length L sets a_D = 4πc²/L. Fitting galaxies needs struts longer than
  4.4 × 10²⁷ m, ten times the radius of the observable universe (`galaxy_strut_length`). Planck-length
  struts give a_D > 10⁵² m/s², so ordinary gravity would be frozen too (`planck_struts_frozen`).
* *Solar system.* At strong field the Debye response leaves an extra pull of at least a_D/6
  (`debye_solar_excess`). Planet tracking allows only about 10⁻⁴ a₀. The "simple" MOND law of §49
  leaves at least a₀/2 and fails in the same way (`soft_solar_excess`).

Vibrations of the whole truss avoid the scale problem but are three-dimensional, D = 3, and then
curves are not flat. So neither the present rules nor this extension replaces unseen mass. -/

section ExistingRules

/-- Existing rule: a strut storing energy ½wg² pulls with wg. -/
theorem strut_pull_linear (w g : ℝ) : HasDerivAt (fun x => w * x ^ 2 / 2) (w * g) g := by
  refine (((hasDerivAt_pow 2 g).const_mul w).div_const 2).congr_deriv ?_
  push_cast; ring

/-- Superposition forces the ordinary response: if fields add and the response is continuous, it is
    proportional to g. -/
theorem superposition_linear (f : ℝ → ℝ) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hc : Continuous f) (g : ℝ) : f g = f 1 * g := by
  have h := ((AddMonoidHom.mk' f hadd).toRealLinearMap hc).map_smul g 1
  simp only [smul_eq_mul, mul_one] at h
  have h' : f g = g * f 1 := h
  rw [h']; ring

/-- Under the area law that response (p = 1) does not give flat rotation curves. -/
theorem superposed_curves_not_flat (C M : ℝ) (hC : 0 < C) (hM : 0 < M) :
    ¬ ∀ r > 0, r * powerField C 2 1 M r = 1 * powerField C 2 1 M 1 := by
  rw [flat_iff_response_eq_dimension C 2 1 M hC hM one_ne_zero]; norm_num

end ExistingRules

section FreezeOut

/-- A strut of evenly spaced vibration frequencies δ, 2δ, …, Nδ has min(N, ⌊ω/δ⌋) of them at or
    below ω: in one dimension the number of active modes grows in proportion to ω. -/
theorem strut_mode_count (N : ℕ) (δ ω : ℝ) (hδ : 0 < δ) (hω : 0 ≤ ω) :
    ((Finset.Icc 1 N).filter fun j : ℕ => (j : ℝ) * δ ≤ ω).card = min N ⌊ω / δ⌋₊ := by
  have h : ((Finset.Icc 1 N).filter fun j : ℕ => (j : ℝ) * δ ≤ ω)
      = Finset.Icc 1 (min N ⌊ω / δ⌋₊) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hδ, and_assoc]
  rw [h, Nat.card_Icc, Nat.add_sub_cancel]

/-- Fraction of D-dimensional vibrations still active at field g, with freezing field a. -/
noncomputable def activeFraction (D : ℕ) (a g : ℝ) : ℝ := min 1 ((g / a) ^ D)

/-- Above the freezing field the response is the ordinary one. -/
theorem strong_response (D : ℕ) (S a g : ℝ) (ha : 0 < a) (hg : a ≤ g) :
    S * g * activeFraction D a g = S * g := by
  have h : 1 ≤ (g / a) ^ D := one_le_pow₀ ((one_le_div₀ ha).mpr hg)
  unfold activeFraction; rw [min_eq_left h, mul_one]

/-- Below it the flux is S·g^(D+1)/a^D. -/
theorem weak_response (D : ℕ) (S a g : ℝ) (ha : 0 < a) (hg0 : 0 ≤ g) (hg : g ≤ a) :
    S * g * activeFraction D a g = S / a ^ D * g ^ (D + 1) := by
  have h : (g / a) ^ D ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one₀ ha).mpr hg)
  unfold activeFraction; rw [min_eq_right h, div_pow, pow_succ]; field_simp

/-- With area-law cuts, frozen-out response gives flat rotation curves iff the vibrations are
    one-dimensional. -/
theorem flat_iff_one_dimensional (D : ℕ) (C M : ℝ) (hC : 0 < C) (hM : 0 < M) :
    (∀ r > 0, r * powerField C 2 ((D : ℝ) + 1) M r = 1 * powerField C 2 ((D : ℝ) + 1) M 1) ↔
      D = 1 := by
  rw [flat_iff_response_eq_dimension C 2 _ M hC hM (by positivity)]
  constructor
  · intro h
    have : (D : ℝ) = 1 := by linarith
    exact_mod_cast this
  · rintro rfl; norm_num

end FreezeOut

section Debye
open MeasureTheory

/-- Planck's share of energy in a vibration with ħω = t·kT, relative to equipartition. -/
noncomputable def planckShare (t : ℝ) : ℝ := t / (Real.exp t - 1)

/-- One-dimensional Debye fraction at x = a_D/g. -/
noncomputable def debyeOne (x : ℝ) : ℝ := (∫ t in (0 : ℝ)..x, planckShare t) / x

/-- The limiting constant ∫₀^∞ t/(eᵗ − 1) dt. (Its value is π²/6; only 0 < · ≤ 2 is used.) -/
noncomputable def debyeConst : ℝ := ∫ t in Set.Ioi (0 : ℝ), planckShare t

theorem planckShare_pos (t : ℝ) (ht : 0 < t) : 0 < planckShare t :=
  div_pos ht (by linarith [Real.add_one_lt_exp ht.ne'])

theorem planckShare_le_exp (t : ℝ) (ht : 0 < t) : planckShare t ≤ Real.exp (-(1 / 2) * t) := by
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ t / 2 by positivity)
  rw [Real.sinh_eq] at h
  have h1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht.ne']
  unfold planckShare
  rw [div_le_iff₀ h1, mul_sub, mul_one, ← Real.exp_add]
  have e1 : -(1 / 2) * t + t = t / 2 := by ring
  have e2 : -(1 / 2) * t = -(t / 2) := by ring
  rw [e1, e2]; linarith

theorem planckShare_le_quad (t : ℝ) (ht : 0 < t) : planckShare t ≤ 1 - t / 2 + t ^ 2 / 4 := by
  have h := Real.quadratic_le_exp_of_nonneg ht.le
  have h1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht.ne']
  have h2 : 0 ≤ 1 - t / 2 + t ^ 2 / 4 := by nlinarith [sq_nonneg (t - 1)]
  unfold planckShare
  rw [div_le_iff₀ h1]
  have h3 := mul_le_mul_of_nonneg_left (show t + t ^ 2 / 2 ≤ Real.exp t - 1 by linarith) h2
  have h4 : 0 < t ^ 4 := by positivity
  nlinarith

theorem planckShare_integrable : IntegrableOn planckShare (Set.Ioi 0) := by
  have hg := exp_neg_integrableOn_Ioi 0 (show (0 : ℝ) < 1 / 2 by norm_num)
  refine Integrable.mono' hg ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_id.div (Real.continuous_exp.continuousOn.sub continuousOn_const) ?_
    intro t ht
    have ht0 : 0 < t := ht
    have h1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht0.ne']
    exact h1.ne'
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    rw [Real.norm_of_nonneg (planckShare_pos t ht).le]
    exact planckShare_le_exp t ht

theorem debyeConst_bounds : 0 < debyeConst ∧ debyeConst ≤ 2 := by
  constructor
  · unfold debyeConst
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ planckShare_integrable]
    · have : Set.Ioi (0 : ℝ) ⊆ Function.support planckShare ∩ Set.Ioi 0 :=
        fun t ht => ⟨(planckShare_pos t ht).ne', ht⟩
      exact lt_of_lt_of_le (by simp) (measure_mono this)
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun t ht => (planckShare_pos t ht).le)
  · have h := setIntegral_mono_on planckShare_integrable
      (exp_neg_integrableOn_Ioi 0 (show (0 : ℝ) < 1 / 2 by norm_num)) measurableSet_Ioi
      fun t ht => planckShare_le_exp t ht
    rw [integral_exp_mul_Ioi (by norm_num)] at h
    refine h.trans (le_of_eq ?_)
    norm_num

/-- Weak field, exactly: flux per unit strut capacity, g·D₁(a/g), divided by g² tends to
    debyeConst/a as g → 0. One-dimensional struts answer weak gravity quadratically. -/
theorem debye_weak_field (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => g * debyeOne (a / g) / g ^ 2) (𝓝[>] 0) (𝓝 (debyeConst / a)) := by
  have hx : Tendsto (fun g : ℝ => a / g) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ha
  have h := (intervalIntegral_tendsto_integral_Ioi 0 planckShare_integrable hx).div_const a
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : 0 < g := hg
  unfold debyeOne; field_simp

theorem debyeOne_le (x : ℝ) (hx : 0 < x) : debyeOne x ≤ 1 - x / 4 + x ^ 2 / 12 := by
  have hi : IntervalIntegrable planckShare volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    exact planckShare_integrable.mono_set Set.Ioc_subset_Ioi_self
  have hq : IntervalIntegrable (fun t : ℝ => 1 - t / 2 + t ^ 2 / 4) volume 0 x :=
    (by fun_prop : Continuous fun t : ℝ => 1 - t / 2 + t ^ 2 / 4).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hx.le hi hq
    fun t ht => planckShare_le_quad t ht.1
  have e : ∫ t in (0 : ℝ)..x, (1 - t / 2 + t ^ 2 / 4) = x - x ^ 2 / 4 + x ^ 3 / 12 := by
    have hd : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun s : ℝ => s - s ^ 2 / 4 + s ^ 3 / 12)
        (1 - t / 2 + t ^ 2 / 4) t := by
      intro t _
      refine (((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 4)).add
        ((hasDerivAt_pow 3 t).div_const 12)).congr_deriv ?_
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hq]; ring
  unfold debyeOne
  rw [div_le_iff₀ hx]
  rw [e] at h
  refine h.trans (le_of_eq ?_); ring

/-- Solar-system test: at any field g ≥ a the Debye response leaves an extra pull, beyond Newton's
    gN = g·D₁(a/g), of at least a/6. -/
theorem debye_solar_excess (a g : ℝ) (ha : 0 < a) (hg : a ≤ g) :
    a / 6 ≤ g - g * debyeOne (a / g) := by
  have hg0 : 0 < g := ha.trans_le hg
  have hx : 0 < a / g := by positivity
  have hx1 : a / g ≤ 1 := (div_le_one₀ hg0).mpr hg
  have h := debyeOne_le (a / g) hx
  have h1 : a / g / 6 ≤ 1 - debyeOne (a / g) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hg0.le
  have e : g * (a / g / 6) = a / 6 := by field_simp
  rw [e] at h2; linarith

end Debye

/-- The "simple" law of §49 leaves an extra pull of at least a₀/2 at any field g ≥ a₀. -/
theorem soft_solar_excess (gN a₀ g : ℝ) (ha : 0 < a₀) (hg : a₀ ≤ g)
    (law : g ^ 2 / (g + a₀) = gN) : a₀ / 2 ≤ g - gN := by
  have hg0 : 0 < g := ha.trans_le hg
  have e : g - gN = g * a₀ / (g + a₀) := by rw [← law]; field_simp; ring
  rw [e, div_le_div_iff₀ two_pos (by positivity)]; nlinarith

/-- A strut of length L has top frequency 2c/L (§3); the field whose Unruh temperature matches it,
    2πcω, is 4πc²/L. -/
theorem freezing_field (c L : ℝ) : 2 * π * c * (2 * c / L) = 4 * π * c ^ 2 / L := by ring

/-- Matching the galaxy scale a₀ = 1.2 × 10⁻¹⁰ m/s² requires a_D = debyeConst·a₀, hence struts over
    4.4 × 10²⁷ m long: ten times the radius of the observable universe. -/
theorem galaxy_strut_length (L : ℝ) (hL : 0 < L)
    (hfit : 4 * π * SI.c ^ 2 / L = debyeConst * 1.2e-10) : 4.4e27 < L := by
  have hC := debyeConst_bounds.2
  have hπ := Real.pi_gt_d2
  rw [div_eq_iff hL.ne'] at hfit
  have hc : (8.98e16 : ℝ) < SI.c ^ 2 := by norm_num [SI]
  have h1 : 4 * 3.14 * 8.98e16 < 4 * π * SI.c ^ 2 := by nlinarith
  have h2 : debyeConst * 1.2e-10 * L ≤ 2 * 1.2e-10 * L := by
    refine mul_le_mul_of_nonneg_right ?_ hL.le
    linarith
  have h3 : 4 * 3.14 * 8.98e16 < 2 * 1.2e-10 * L := by linarith
  norm_num at h3 ⊢
  linarith

/-- Planck-length struts freeze below 10⁵² m/s², so every field in ordinary astronomy would count
    as weak and Newton's law would fail on Earth. -/
theorem planck_struts_frozen : 1e52 < 4 * π * SI.c ^ 2 / lp SI := by
  have hl : 0 < lp SI := Real.sqrt_pos.mpr (lp2_pos SI)
  have hu : lp SI < 1e-34 := by
    unfold lp
    rw [Real.sqrt_lt' (by norm_num)]
    unfold lp2; norm_num [SI]
  have hπ := Real.pi_gt_three
  have hc : (8.98e16 : ℝ) < SI.c ^ 2 := by norm_num [SI]
  rw [lt_div_iff₀ hl]
  have h1 : 1e52 * lp SI < 1e52 * 1e-34 := by linarith
  have h2 : 4 * 3 * 8.98e16 < 4 * π * SI.c ^ 2 := by nlinarith
  norm_num at h1 h2 ⊢
  linarith

/-! ## §57 Negative energy

**The Casimir effect on a truss.** A row of N links between fixed ends vibrates at
ω_j = 2√s·sin(πj/2N), j = 1, …, N − 1, and each mode holds ½ħω even in its ground state. On a truss
that sum is finite and can be done exactly (`zero_point_sum`):

  E(N) = ½ħ√s·(cot(π/4N) − 1).

Take away the part proportional to length and the constant cost of the two ends, and what is left
is negative for every N (`casimir_negative`). For long rows it tends to −πħc/(24ℓ), ℓ the length:
the standard one-dimensional Casimir energy, with no infinity ever subtracted (`casimir_limit`).
The result is known; the lattice route is standard too.

**Where else it appears, and its limits.** Quantum superpositions can have negative energy density
(`negative_expectation`), gravity's binding energy is negative (§45) but cannot outweigh the mass
outside a horizon (`total_energy_positive`), and a positive–negative mass pair would run away
(`runaway_pair`). Quantum inequalities keep negative energy small and brief
(`negative_energy_budget`); a one-metre wormhole would want over 10⁴⁴ J of it
(`metre_wormhole`). -/

section TrussCasimir

/-- Standing wave: u(n) = sin(nθ) obeys the truss equation of motion with ω² = 4s·sin²(θ/2). -/
theorem standing_wave (s θ n : ℝ) :
    s * (Real.sin ((n + 1) * θ) - 2 * Real.sin (n * θ) + Real.sin ((n - 1) * θ))
      = -(4 * s * Real.sin (θ / 2) ^ 2) * Real.sin (n * θ) := by
  have h1 : (n + 1) * θ = n * θ + θ := by ring
  have h2 : (n - 1) * θ = n * θ - θ := by ring
  have h3 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have h := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  rw [h1, h2, Real.sin_add, Real.sin_sub, h3]; ring

/-- With θ = πj/N the wave vanishes at both ends, n = 0 and n = N. -/
theorem standing_wave_ends (N j : ℕ) (hN : N ≠ 0) :
    Real.sin ((0 : ℝ) * (π * j / N)) = 0 ∧ Real.sin ((N : ℝ) * (π * j / N)) = 0 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  refine ⟨by simp, ?_⟩
  rw [show (N : ℝ) * (π * j / N) = j * π by field_simp]
  exact Real.sin_nat_mul_pi j

/-- Telescoping sum of sines: 2 sin h · Σ_{j<m} sin(2h(j+1)) = cos h − cos((2m+1)h). -/
theorem sine_sum (h : ℝ) (m : ℕ) :
    2 * Real.sin h * ∑ j ∈ Finset.range m, Real.sin (2 * h * (j + 1))
      = Real.cos h - Real.cos ((2 * m + 1) * h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e1 : (2 * (m : ℝ) + 1) * h = 2 * h * (m + 1) - h := by ring
    have e2 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * h = 2 * h * (m + 1) + h := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring

/-- Zero-point energy ½ħΣω_j of a row of N links with fixed ends. -/
noncomputable def zeroPoint (ħ s : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N - 1), ħ * (2 * Real.sqrt s * Real.sin (π * (j + 1) / (2 * N))) / 2

/-- The sum, exactly: E(N) = ½ħ√s(cot(π/4N) − 1). -/
theorem zero_point_sum (ħ s : ℝ) (N : ℕ) (hN : 0 < N) :
    zeroPoint ħ s N = ħ * Real.sqrt s / 2 *
      (Real.cos (π / (4 * N)) / Real.sin (π / (4 * N)) - 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  set h := π / (4 * N) with hh
  have hsin : 0 < Real.sin h := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [hh, div_lt_iff₀ (by positivity)]; nlinarith
  have hs := sine_sum h (N - 1)
  have ec : (2 * ((N - 1 : ℕ) : ℝ) + 1) * h = π / 2 - h := by
    rw [Nat.cast_sub hN, Nat.cast_one, hh]; field_simp; ring
  rw [ec, Real.cos_pi_div_two_sub] at hs
  have e : zeroPoint ħ s N =
      ħ * Real.sqrt s * ∑ j ∈ Finset.range (N - 1), Real.sin (2 * h * (j + 1)) := by
    unfold zeroPoint; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : 2 * h * ((j : ℝ) + 1) = π * (j + 1) / (2 * N) := by rw [hh]; field_simp; ring
    rw [this]; ring
  have hS : ∑ j ∈ Finset.range (N - 1), Real.sin (2 * h * (j + 1))
      = (Real.cos h - Real.sin h) / (2 * Real.sin h) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [e, hS]; field_simp

/-- Casimir energy: the zero-point energy less its bulk part (2ħ√s/π per link) and the cost of the
    two ends (−½ħ√s). -/
noncomputable def casimirEnergy (ħ s : ℝ) (N : ℕ) : ℝ :=
  zeroPoint ħ s N - 2 * ħ * Real.sqrt s / π * N + ħ * Real.sqrt s / 2

theorem casimir_eq (ħ s : ℝ) (N : ℕ) (hN : 0 < N) :
    casimirEnergy ħ s N = ħ * Real.sqrt s / 2 *
      (Real.cos (π / (4 * N)) / Real.sin (π / (4 * N)) - 1 / (π / (4 * N))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have := Real.pi_pos
  unfold casimirEnergy; rw [zero_point_sum ħ s N hN, one_div_div]; ring

/-- Empty space between two walls of a truss has negative energy, whatever their distance. -/
theorem casimir_negative (ħ s : ℝ) (hħ : 0 < ħ) (hs : 0 < s) (N : ℕ) (hN : 0 < N) :
    casimirEnergy ħ s N < 0 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  rw [casimir_eq ħ s N hN]
  set h := π / (4 * N) with hh
  have h0 : 0 < h := by positivity
  have h1 : h < π / 2 := by rw [hh]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have hc : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsin : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ht := Real.lt_tan h0 h1
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  refine mul_neg_of_pos_of_neg (by have := Real.sqrt_pos.mpr hs; positivity) ?_
  rw [sub_neg, div_lt_div_iff₀ hsin h0]; linarith

/-- (x cos x − sin x)/x³ is within x of −1/3 for 0 < x ≤ 1. -/
theorem cot_remainder (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) :
    |(x * Real.cos x - Real.sin x) / x ^ 3 + 1 / 3| ≤ x := by
  have hx : |x| ≤ 1 := by rw [abs_of_pos h0]; exact h1
  have hs := abs_le.mp (Real.sin_bound hx)
  have hc := abs_le.mp (Real.cos_bound hx)
  rw [abs_of_pos h0] at hs hc
  have e : (x * Real.cos x - Real.sin x) / x ^ 3 + 1 / 3
      = (x * (Real.cos x - (1 - x ^ 2 / 2)) - (Real.sin x - (x - x ^ 3 / 6))) / x ^ 3 := by
    field_simp; ring
  have h4 : 0 < x ^ 4 := by positivity
  have p1 := mul_le_mul_of_nonneg_left hc.1 h0.le
  have p2 := mul_le_mul_of_nonneg_left hc.2 h0.le
  have p3 : x * x ^ 4 ≤ x ^ 4 := by nlinarith
  rw [e, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- For long rows N·E tends to −πħ√s/24. With link length a, c = a√s and ℓ = Na this says
    E ≈ −πħc/(24ℓ), the continuum Casimir energy. -/
theorem casimir_limit (ħ s : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * casimirEnergy ħ s N) atTop
      (𝓝 (-(π * (ħ * Real.sqrt s) / 24))) := by
  have hπ := Real.pi_pos
  have hh : Tendsto (fun N : ℕ => π / (4 * (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hA : Tendsto (fun N : ℕ => (π / (4 * (N : ℝ)) * Real.cos (π / (4 * N)) -
      Real.sin (π / (4 * N))) / (π / (4 * N)) ^ 3) atTop (𝓝 (-(1 / 3))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have := cot_remainder (π / (4 * N)) (by positivity) (by
      rw [div_le_one₀ (by positivity)]; linarith [Real.pi_lt_four])
    rwa [Real.norm_eq_abs, sub_neg_eq_add]
  have hB : Tendsto (fun N : ℕ => (Real.sinc (π / (4 * (N : ℝ))))⁻¹) atTop (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto 0).comp hh
    rw [Real.sinc_zero] at this
    simpa using this.inv₀ one_ne_zero
  have h := ((hA.mul hB).const_mul (ħ * Real.sqrt s * π / 8))
  have e : ħ * Real.sqrt s * π / 8 * (-(1 / 3) * 1) = -(π * (ħ * Real.sqrt s) / 24) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 < π / (4 * (N : ℝ)) := by positivity
  have hsin : 0 < Real.sin (π / (4 * (N : ℝ))) := by
    refine Real.sin_pos_of_pos_of_lt_pi hx ?_
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  rw [casimir_eq ħ s N hN, Real.sinc_of_ne_zero hx.ne']
  have hNx : (N : ℝ) = π / (4 * (π / (4 * (N : ℝ)))) := by field_simp
  generalize π / (4 * (N : ℝ)) = x at *
  rw [hNx]; field_simp; ring

end TrussCasimir

/-- Negative energy from superposition: if an energy density has zero average in the vacuum but
    mixes it with another state (b ≠ 0), some superposition has negative average. -/
theorem negative_expectation (b d : ℝ) (hb : b ≠ 0) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ 2 * b * x * y + d * y ^ 2 < 0 := by
  have hb2 : 0 < b ^ 2 := by positivity
  obtain ⟨u, v, huv⟩ : ∃ u v : ℝ, 2 * b * u * v + d * v ^ 2 < 0 := by
    refine ⟨|d| + 1, -b, ?_⟩
    have h := le_abs_self d
    nlinarith [abs_nonneg d]
  have hpos : 0 < u ^ 2 + v ^ 2 := by
    by_contra hn
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    rw [hu, hv] at huv; norm_num at huv
  have hs := Real.sqrt_pos.mpr hpos
  have hsq := Real.sq_sqrt hpos.le
  refine ⟨u / Real.sqrt (u ^ 2 + v ^ 2), v / Real.sqrt (u ^ 2 + v ^ 2), ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, hsq, div_self hpos.ne']
  · have e : 2 * b * (u / Real.sqrt (u ^ 2 + v ^ 2)) * (v / Real.sqrt (u ^ 2 + v ^ 2))
        + d * (v / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2
        = (2 * b * u * v + d * v ^ 2) / Real.sqrt (u ^ 2 + v ^ 2) ^ 2 := by
      field_simp
    rw [e]; exact div_neg_of_neg_of_pos huv (by positivity)

/-- Newtonian estimate: a shell of mass M outside its horizon keeps at least ¾ of Mc² after its
    binding energy GM²/(2R) is paid, so its total energy is positive. -/
theorem total_energy_positive (G M c R : ℝ) (hG : 0 < G) (hM : 0 < M) (hc : 0 < c)
    (hR : 2 * G * M / c ^ 2 ≤ R) : 3 / 4 * (M * c ^ 2) ≤ M * c ^ 2 - G * M ^ 2 / (2 * R) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [div_le_iff₀ (by positivity)] at hR
  have : G * M ^ 2 / (2 * R) ≤ M * c ^ 2 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-- Runaway pair (Bondi 1957): masses m₁ and m₂ a distance d apart accelerate together, by the same
    amount in the same direction, iff m₂ = −m₁. -/
theorem runaway_pair (G m₁ m₂ d : ℝ) (hG : 0 < G) (hd : 0 < d) :
    G * m₂ / d ^ 2 = -(G * m₁ / d ^ 2) ↔ m₂ = -m₁ := by
  rw [← neg_div, div_left_inj₀ (by positivity), ← mul_neg, mul_right_inj' hG.ne']

/-- Budget: the Ford–Roman inequality ρ ≥ −3ħ/(32π²c³τ⁴) lets a region of size cτ hold negative
    energy E for a time τ only with E·τ ≥ −(3/32π²)ħ, less than 1% of ħ. This sharpens the scaling
    used in §6 by a factor of about 100. -/
theorem negative_energy_budget (K : Consts) (u τ : ℝ) (hτ : 0 < τ)
    (ford_roman : -(3 * K.ħ / (32 * π ^ 2 * K.c ^ 3 * τ ^ 4)) ≤ u) :
    -(K.ħ / 100) ≤ u * (K.c * τ) ^ 3 * τ := by
  have hc := K.c_pos; have hħ := K.ħ_pos; have hπ := Real.pi_gt_d2
  have h := mul_le_mul_of_nonneg_right ford_roman (show 0 ≤ (K.c * τ) ^ 3 * τ by positivity)
  have e : -(3 * K.ħ / (32 * π ^ 2 * K.c ^ 3 * τ ^ 4)) * ((K.c * τ) ^ 3 * τ)
      = -(3 * K.ħ / (32 * π ^ 2)) := by field_simp
  rw [e] at h
  have h2 : 3 * K.ħ / (32 * π ^ 2) ≤ K.ħ / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hħ (show 0 < π - 3.14 by linarith)]
  calc -(K.ħ / 100) ≤ -(3 * K.ħ / (32 * π ^ 2)) := by linarith
    _ ≤ u * ((K.c * τ) ^ 3 * τ) := h
    _ = u * (K.c * τ) ^ 3 * τ := by ring

/-- Between real plates one micrometre apart the energy density is −π²ħc/(720a⁴): less than half a
    thousandth of a joule per cubic metre. -/
theorem casimir_plates : 4.3e-4 < π ^ 2 * SI.ħ * SI.c / (720 * 1e-6 ^ 4) ∧
    π ^ 2 * SI.ħ * SI.c / (720 * 1e-6 ^ 4) < 4.4e-4 := by
  have a := Real.pi_gt_d4; have b := Real.pi_lt_d4
  have h1 : 9.869 < π ^ 2 := by nlinarith
  have h2 : π ^ 2 < 9.87 := by nlinarith
  have e : π ^ 2 * SI.ħ * SI.c / (720 * 1e-6 ^ 4) = π ^ 2 * (SI.ħ * SI.c / (720 * 1e-6 ^ 4)) := by
    ring
  have c1 : 4.39e-5 < SI.ħ * SI.c / (720 * 1e-6 ^ 4) := by norm_num [SI]
  have c2 : SI.ħ * SI.c / (720 * 1e-6 ^ 4) < 4.4e-5 := by norm_num [SI]
  rw [e]; constructor <;> nlinarith

/-- A one-metre wormhole throat needs exotic energy c⁴r/G (§6) of over 1.2 × 10⁴⁴ J. -/
theorem metre_wormhole : 1.2e44 < SI.c ^ 4 * 1 / SI.G := by norm_num [SI]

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
(`cosmic_ray_lag`). That passes the first limit; §59 takes up the second.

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

/-! ## §59 The cosmic-ray test

Can Planck-length struts survive the arrival of 10²⁰ eV cosmic rays (§58)? That depends on whether
matter follows the same wave rule as light and gravity, E² = m² + Σᵢ(2 sin(kᵢa/2)/a)² (ħ = c = 1).

**Same rule: a single particle is safe, exactly.** It can never shed a quantum with energy left
over, in any number of dimensions and at any energy (`no_radiation`, `no_radiation_strict`).

**Different rules: ruled out by light, not by gravity.** If matter kept to E = pc while waves lag,
leading-order rates (inputs here, not derived from the truss) give stopping lengths of about
24192·ℓ_p/x⁷ for gravity and 240·ℓ_p/(αx³) for light, x being the energy in Planck units. At 10²⁰ eV
these are over 10²⁶ m (`gravity_stopping`) and about a micrometre (`light_stopping`).

**What the matter of §19 does.** Along one strut direction the Wilson rule equals the wave rule iff
r² = 1 (`wilson_matches_iff`), so this test fixes a number that was free. Off the axes of a cubic
truss it does not match even then (`wilson_mismatch`), so on such a truss Wilson matter fails.
A repair exists: Dirac matter built on half-steps, pᵢ = 2 sin(kᵢa/2)/a, obeys the wave rule in every
direction (`half_step_dirac`). Its extra species ("doublers") are not dealt with here.

**Still open.** A proton shares its momentum among quarks, and a shared bundle holds more energy
than one quantum with the same total (`bundle_excess`): at 10²⁰ eV enough to make over 200 GeV of
new mass (`bundle_mass`). §60 takes up whether protons survive that. -/

section OneRule

theorem abs_sin_add_le' (x y : ℝ) : |Real.sin (x + y)| ≤ |Real.sin x| + |Real.sin y| := by
  rw [Real.sin_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y, abs_nonneg (Real.sin x),
    abs_nonneg (Real.sin y), abs_nonneg (Real.cos x), abs_nonneg (Real.cos y)]

/-- Energy of a truss quantum of mass m and wavevector k on a truss with orthogonal directions ι,
    spacing a. -/
noncomputable def trussEnergy {ι : Type*} [Fintype ι] (a m : ℝ) (k : ι → ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + ∑ i, (2 / a * Real.sin (k i * a / 2)) ^ 2)

/-- Triangle inequality for root-sum-squares. -/
theorem root_sum_triangle {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    Real.sqrt (∑ i, (f i + g i) ^ 2) ≤ Real.sqrt (∑ i, f i ^ 2) + Real.sqrt (∑ i, g i ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℝ ι) (WithLp.toLp 2 g)
  simpa [EuclideanSpace.norm_eq, sq_abs] using h

/-- One rule for everything means no radiation: a particle with total wavevector p + k never has
    more energy than the same particle with p plus a massless quantum with k. -/
theorem no_radiation {ι : Type*} [Fintype ι] (a m : ℝ) (p k : ι → ℝ) :
    trussEnergy a m (fun i => p i + k i) ≤ trussEnergy a m p + trussEnergy a 0 k := by
  set P := fun i => 2 / a * Real.sin (p i * a / 2) with hP
  set Q := fun i => 2 / a * Real.sin (k i * a / 2) with hQ
  have h1 : ∑ i, (2 / a * Real.sin ((p i + k i) * a / 2)) ^ 2 ≤ ∑ i, (|P i| + |Q i|) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have e : (p i + k i) * a / 2 = p i * a / 2 + k i * a / 2 := by ring
    rw [e, hP, hQ, abs_mul, abs_mul, abs_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sin_add_le' _ _) (abs_nonneg _)
  have h2 := root_sum_triangle (fun i => |P i|) (fun i => |Q i|)
  simp only [sq_abs] at h2
  have hA := Real.sqrt_nonneg (∑ i, P i ^ 2)
  have hB := Real.sqrt_nonneg (∑ i, Q i ^ 2)
  have sA := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (P i))
  have hAB : ∑ i, (|P i| + |Q i|) ^ 2
      ≤ (Real.sqrt (∑ i, P i ^ 2) + Real.sqrt (∑ i, Q i ^ 2)) ^ 2 := by
    have h0 : 0 ≤ ∑ i, (|P i| + |Q i|) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  have hR := Real.sqrt_nonneg (m ^ 2 + ∑ i, P i ^ 2)
  have sR := Real.sq_sqrt (show 0 ≤ m ^ 2 + ∑ i, P i ^ 2 by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (P i); positivity)
  have hAR : Real.sqrt (∑ i, P i ^ 2) ≤ Real.sqrt (m ^ 2 + ∑ i, P i ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg m])
  have e0 : trussEnergy a 0 k = Real.sqrt (∑ i, Q i ^ 2) := by simp [trussEnergy, hQ]
  rw [e0]
  change Real.sqrt _ ≤ Real.sqrt (m ^ 2 + ∑ i, P i ^ 2) + _
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hAR hB]

/-- Along one direction the shortfall is strict: splitting always costs energy. -/
theorem no_radiation_strict (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ π) :
    Real.sin (x + y) < Real.sin x + Real.sin y := by
  have sx := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy := Real.sin_pos_of_pos_of_lt_pi hy (by linarith)
  have cx : Real.cos x < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hx
    rwa [Real.cos_zero] at this
  have cy : Real.cos y < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hy
    rwa [Real.cos_zero] at this
  rw [Real.sin_add]; nlinarith

end OneRule

section MatterRule

/-- Massless Wilson matter of §19 along one strut direction, x = ka, against the wave rule. -/
theorem wilson_versus_truss (r x : ℝ) :
    Real.sin x ^ 2 + (r * (1 - Real.cos x)) ^ 2 - (2 * Real.sin (x / 2)) ^ 2
      = (r ^ 2 - 1) * (1 - Real.cos x) ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have h' := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith
  have h3 : (2 * Real.sin (x / 2)) ^ 2 = 2 * (1 - Real.cos x) := by rw [h2]; ring
  rw [h3]; linear_combination h1

/-- Matter and waves follow one rule along a strut iff the Wilson coefficient has r² = 1. -/
theorem wilson_matches_iff (r : ℝ) :
    (∀ x, Real.sin x ^ 2 + (r * (1 - Real.cos x)) ^ 2 = (2 * Real.sin (x / 2)) ^ 2) ↔
      r ^ 2 = 1 := by
  constructor
  · intro h
    have := wilson_versus_truss r π
    rw [h π, Real.cos_pi] at this
    linarith
  · intro h x
    have := wilson_versus_truss r x
    rw [h] at this; linarith

/-- With r = 1 on a cubic truss, a wave running along two directions at once (x = k₁a, y = k₂a)
    still travels slower than the matter: the squared energies differ by 2(1 − cos x)(1 − cos y). -/
theorem wilson_mismatch (x y : ℝ) :
    Real.sin x ^ 2 + Real.sin y ^ 2 + ((1 - Real.cos x) + (1 - Real.cos y)) ^ 2
      - ((2 * Real.sin (x / 2)) ^ 2 + (2 * Real.sin (y / 2)) ^ 2)
      = 2 * (1 - Real.cos x) * (1 - Real.cos y) := by
  have hx := wilson_versus_truss 1 x
  have hy := wilson_versus_truss 1 y
  linear_combination hx + hy

/-- Dirac matter built on half-steps squares exactly to the wave rule, in all three directions. -/
theorem half_step_dirac (E a k₁ k₂ k₃ : ℝ) :
    let q : ℝ → ℂ := fun k => ((2 / a * Real.sin (k * a / 2) : ℝ) : ℂ)
    ((E : ℂ) • g0 - q k₁ • g1 - q k₂ • g2 - q k₃ • g3) *
        ((E : ℂ) • g0 - q k₁ • g1 - q k₂ • g2 - q k₃ • g3) =
      ((E ^ 2 - trussEnergy a 0 ![k₁, k₂, k₃] ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  intro q
  rw [dirac_square_4d]
  congr 1
  unfold trussEnergy
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  simp only [q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

end MatterRule

section StoppingLengths

/-- Energy lost to gravitational waves, summed over the share z carried off: the factor 1/168. -/
theorem gravity_share : ∫ z in (0 : ℝ)..1, z ^ 5 * (1 - z) ^ 2 = 1 / 168 := by
  have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun z : ℝ => z ^ 6 / 6 - 2 * (z ^ 7 / 7) + z ^ 8 / 8) (z ^ 5 * (1 - z) ^ 2) z := by
    intro z _
    refine ((((hasDerivAt_pow 6 z).div_const 6).sub
      (((hasDerivAt_pow 7 z).div_const 7).const_mul 2)).add
      ((hasDerivAt_pow 8 z).div_const 8)).congr_deriv ?_
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun z : ℝ => z ^ 5 * (1 - z) ^ 2).intervalIntegrable _ _)]
  norm_num

/-- 10²⁰ eV (16.02 J) in Planck units, for struts of length ℓ_p. -/
theorem cosmic_energy (x : ℝ) (hx : 0 < x) (h : x ^ 2 = (16.02 / (SI.ħ * SI.c)) ^ 2 * lp2 SI) :
    8.18e-9 < x ∧ x < 8.2e-9 := by
  have h1 : (8.18e-9 : ℝ) ^ 2 < x ^ 2 := by rw [h]; unfold lp2; norm_num [SI]
  have h2 : x ^ 2 < (8.2e-9 : ℝ) ^ 2 := by rw [h]; unfold lp2; norm_num [SI]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hx.le h1, lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2⟩

theorem planck_length_bounds : 1.61e-35 < lp SI ∧ lp SI < 1.62e-35 := by
  unfold lp
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; unfold lp2; norm_num [SI]
  · rw [Real.sqrt_lt' (by norm_num)]; unfold lp2; norm_num [SI]

/-- Gravity alone would let such a particle cross over 10²⁶ m, some ten billion light-years. -/
theorem gravity_stopping (x : ℝ) (hx : 0 < x)
    (h : x ^ 2 = (16.02 / (SI.ħ * SI.c)) ^ 2 * lp2 SI) : 1e26 < 24192 * lp SI / x ^ 7 := by
  have hb := (cosmic_energy x hx h).2
  have h7 : x ^ 7 < (8.2e-9) ^ 7 := pow_lt_pow_left₀ hb hx.le (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  have := planck_length_bounds.1
  norm_num at h7 this ⊢; linarith

/-- Light would stop a charged particle in under two micrometres (1/α < 138). -/
theorem light_stopping (x : ℝ) (hx : 0 < x)
    (h : x ^ 2 = (16.02 / (SI.ħ * SI.c)) ^ 2 * lp2 SI) :
    240 * 138 * lp SI / x ^ 3 < 2e-6 := by
  have hb := (cosmic_energy x hx h).1
  have h3 : (8.18e-9) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hb (by norm_num) (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  have := planck_length_bounds.2
  norm_num at h3 this ⊢; linarith

end StoppingLengths

/-- Three quanta sharing a wavevector equally hold more energy than one quantum carrying it all, by
    4 sin³(x/3) in units of 2/a, x = ka/2. -/
theorem bundle_excess (x : ℝ) : 3 * Real.sin (x / 3) - Real.sin x = 4 * Real.sin (x / 3) ^ 3 := by
  have h := Real.sin_three_mul (x / 3)
  rw [show 3 * (x / 3) = x by ring] at h
  rw [h]; ring

/-- At 10²⁰ eV that excess, a fraction (8/9)(ka)²/24 of the energy, could create a mass
    M² = 2E·ΔE above (200 GeV)², in joules. -/
theorem bundle_mass :
    (200 * 1.602176634e-10) ^ 2 <
      2 * 16.02 ^ 2 * (8 / 9 * ((16.02 / (SI.ħ * SI.c)) ^ 2 * lp2 SI / 24)) := by
  unfold lp2; norm_num [SI]

/-! ## §60 The proton test

§59 left open whether protons survive on Planck-length struts. Take motion along one strut
direction, every constituent obeying the wave rule, and x = ka/2.

**A proton cannot be stopped this way.** No break-up rate is needed. Its three quarks start with at
most 3 sin(X/3) of energy, and energy and momentum are conserved. So however it breaks up, into
however many pieces, one quantum always keeps at least a third of the total momentum
(`leading_fragment`). Interaction and mass energies are neglected: at 10²⁰ eV they are about
10⁻⁵ of the terms kept.

**It is remodelled.** Model a body as N equal parts of mass M/N sharing momentum equally. The equal
split resists every transfer of momentum between two parts iff 3h⁴Λ² ≤ m² (`equal_split_stable`),
that is, up to the energy E = √(2·N·M·E_P) (`remodelling_energy`). Above it one part takes over the
momentum. For a proton that is 8.3 × 10¹⁸ eV (`proton_remodelling`). Longer struts lower it as 1/√a.

**Protons would ignore the cosmic microwave background.** Normally protons above about 5 × 10¹⁹ eV
lose energy by making pions on that light (the GZK effect). On the truss the split into proton and
pion costs energy, exactly as in `splitting_cost`, and at that energy no share of momentum makes it
affordable (`pion_production_shut`; the remodelled proton is treated as a single quantum).

**Status.** These are predictions of the model, not observations. That Lorentz violation can switch
off GZK losses is known (Coleman and Glashow 1999). Maccione and others (2009, arXiv:0902.1756)
bound such terms for protons at 10⁻⁶ in Planck units, or 10⁻³ if pion and proton terms are negative
and nearly equal; the truss has 1/12 for a single quantum. If the observed fall in cosmic rays near
5 × 10¹⁹ eV is the GZK effect on protons, Planck-length struts are ruled out. If it is due to
heavier nuclei or to the sources running out, they are not. -/

section Survival

/-- sin y / y decreases on (0, π]: for 0 < y < m ≤ π, y·sin m < m·sin y. -/
theorem sine_ratio (y m : ℝ) (hy : 0 < y) (hym : y < m) (hm : m ≤ π) :
    y * Real.sin m < m * Real.sin y := by
  have hm0 : 0 < m := hy.trans hym
  have h := strictConcaveOn_sin_Icc.2 (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, Real.pi_pos.le⟩)
    (show m ∈ Set.Icc 0 π from ⟨hm0.le, hm⟩) hm0.ne
    (show 0 < 1 - y / m by rw [sub_pos, div_lt_one₀ hm0]; exact hym)
    (show 0 < y / m by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, Real.sin_zero, zero_add] at h
  rw [div_mul_cancel₀ _ hm0.ne'] at h
  have h2 := mul_lt_mul_of_pos_left h hm0
  have e : m * (y / m * Real.sin m) = y * Real.sin m := by field_simp
  rwa [e] at h2

/-- The leading fragment. A body starts with N equal shares of the wavevector X, hence energy
    N sin(X/N) in units of 2/a. If its pieces y_i carry the same X with no more energy, some piece
    carries at least X/N. -/
theorem leading_fragment {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N) (X : ℝ) (hX : 0 < X)
    (hz : X / N ≤ π) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (momentum : ∑ i, y i = X)
    (energy : ∑ i, Real.sin (y i) ≤ N * Real.sin (X / N)) : ∃ i, X / N ≤ y i := by
  by_contra hn
  push Not at hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : 0 < X / N := by positivity
  have hle : ∀ i, y i * Real.sin (X / N) ≤ X / N * Real.sin (y i) := fun i => by
    rcases (hy i).eq_or_lt with h | h
    · rw [← h]; simp
    · exact (sine_ratio _ _ h (hn i) hz).le
  obtain ⟨j, hj⟩ : ∃ j, 0 < y j := by
    by_contra h; push Not at h
    have : ∑ i, y i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  have hlt : ∑ i, y i * Real.sin (X / N) < ∑ i, X / N * Real.sin (y i) :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ _, sine_ratio _ _ hj (hn j) hz⟩
  rw [← Finset.sum_mul, ← Finset.mul_sum, momentum] at hlt
  have h2 := mul_le_mul_of_nonneg_left energy hm.le
  have e : X / N * (N * Real.sin (X / N)) = X * Real.sin (X / N) := by field_simp
  rw [e] at h2; linarith

/-- For a proton: three quarks, so a third of the momentum always stays together. -/
theorem proton_survives {ι : Type*} [Fintype ι] (X : ℝ) (hX : 0 < X) (hz : X / 3 ≤ π)
    (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (momentum : ∑ i, y i = X)
    (energy : ∑ i, Real.sin (y i) ≤ 3 * Real.sin (X / 3)) : ∃ i, X / 3 ≤ y i := by
  have := leading_fragment 3 (by norm_num) X hX (by exact_mod_cast hz) y hy momentum
    (by exact_mod_cast energy)
  exact_mod_cast this

end Survival

section Remodelling

/-- In leading order a part with momentum share z costs m²/z − Λ²z³ (times 1/2E), where
    Λ² = E⁴/(12E_P²). Moving t from one of two equal shares h to the other changes the cost by
    exactly this much. -/
theorem transfer_cost (m Λ h t : ℝ) (hh : 0 < h) (ht : 0 < t) (hth : t < h) :
    (m ^ 2 / (h + t) - Λ ^ 2 * (h + t) ^ 3) + (m ^ 2 / (h - t) - Λ ^ 2 * (h - t) ^ 3)
      - 2 * (m ^ 2 / h - Λ ^ 2 * h ^ 3)
      = t ^ 2 * (2 * m ^ 2 / (h * (h ^ 2 - t ^ 2)) - 6 * h * Λ ^ 2) := by
  have h1 : h + t ≠ 0 := by positivity
  have h2 : h - t ≠ 0 := by linarith
  have h3 : h ^ 2 - t ^ 2 ≠ 0 := by
    rw [sq_sub_sq]; exact mul_ne_zero h1 h2
  field_simp
  ring

/-- Equal shares resist every such transfer iff 3h⁴Λ² ≤ m². -/
theorem equal_split_stable (m Λ h : ℝ) (hh : 0 < h) :
    (∀ t, 0 < t → t < h → 0 ≤ t ^ 2 * (2 * m ^ 2 / (h * (h ^ 2 - t ^ 2)) - 6 * h * Λ ^ 2)) ↔
      3 * h ^ 4 * Λ ^ 2 ≤ m ^ 2 := by
  constructor
  · intro H
    by_contra hn
    push Not at hn
    have hL : 0 < Λ ^ 2 := by
      by_contra h0
      have : Λ ^ 2 = 0 := le_antisymm (not_lt.mp h0) (sq_nonneg _)
      rw [this] at hn; nlinarith [sq_nonneg m]
    set d := 3 * h ^ 4 * Λ ^ 2 - m ^ 2 with hd
    have hd0 : 0 < d := by linarith
    have hs : 0 < d / (6 * h ^ 2 * Λ ^ 2) := by positivity
    have hsh : d / (6 * h ^ 2 * Λ ^ 2) < h ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 0 < h ^ 4 * Λ ^ 2 := by positivity
      nlinarith [sq_nonneg m]
    set t := Real.sqrt (d / (6 * h ^ 2 * Λ ^ 2)) with ht
    have t0 : 0 < t := Real.sqrt_pos.mpr hs
    have tsq : t ^ 2 = d / (6 * h ^ 2 * Λ ^ 2) := Real.sq_sqrt hs.le
    have tlt : t < h := by rw [ht, Real.sqrt_lt' hh]; exact hsh
    have k := H t t0 tlt
    have k2 := nonneg_of_mul_nonneg_right k (by positivity)
    have hpos : 0 < h * (h ^ 2 - t ^ 2) := mul_pos hh (by rw [tsq]; linarith)
    rw [sub_nonneg, le_div_iff₀ hpos] at k2
    have e : 6 * h ^ 2 * Λ ^ 2 * t ^ 2 = d := by
      rw [tsq, ← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt (by positivity))]
    nlinarith
  · intro H t t0 tlt
    have hpos : 0 < h ^ 2 - t ^ 2 := by nlinarith
    refine mul_nonneg (sq_nonneg _) ?_
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    have : 0 ≤ h ^ 2 * Λ ^ 2 * t ^ 2 := by positivity
    nlinarith

/-- For N equal parts of a body of mass M (m = M/N, h = 1/N, energies in units with c = 1), the
    equal split holds iff E² ≤ 2·N·M·E_P. -/
theorem remodelling_energy (N M E EP : ℝ) (hN : 0 < N) (hM : 0 < M) (hP : 0 < EP) :
    3 * (1 / N) ^ 4 * (E ^ 4 / (12 * EP ^ 2)) ≤ (M / N) ^ 2 ↔ E ^ 2 ≤ 2 * N * M * EP := by
  have e1 : 3 * (1 / N) ^ 4 * (E ^ 4 / (12 * EP ^ 2)) = (E ^ 2) ^ 2 / (4 * N ^ 4 * EP ^ 2) := by
    field_simp; ring
  have e2 : (M / N) ^ 2 = (2 * N * M * EP) ^ 2 / (4 * N ^ 4 * EP ^ 2) := by field_simp; ring
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity),
    pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) two_ne_zero]

/-- For a proton (N = 3, Mc² = 1.50328 × 10⁻¹⁰ J) on Planck-length struts the energy is between
    8.2 and 8.4 × 10¹⁸ eV. -/
theorem proton_remodelling (E EP : ℝ) (hE : 0 < E) (hP : 0 < EP)
    (planck : EP ^ 2 = SI.ħ * SI.c ^ 5 / SI.G)
    (h : E ^ 2 = 2 * 3 * 1.50328e-10 * EP) :
    8.2e18 * 1.602176634e-19 < E ∧ E < 8.4e18 * 1.602176634e-19 := by
  have p1 : (1.95e9 : ℝ) < EP := by
    refine lt_of_pow_lt_pow_left₀ 2 hP.le ?_
    rw [planck]; norm_num [SI]
  have p2 : EP < 1.96e9 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [planck]; norm_num [SI]
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 hE.le ?_
    rw [h]; norm_num at p1 ⊢; linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [h]; norm_num at p2 ⊢; linarith

end Remodelling

section PionProduction

/-- Exact cost, in units of 2/a, of splitting one quantum into two. -/
theorem splitting_cost (x y : ℝ) :
    Real.sin x + Real.sin y - Real.sin (x + y)
      = 4 * Real.sin (x / 2) * Real.sin (y / 2) * Real.sin ((x + y) / 2) := by
  have hx : x = 2 * (x / 2) := by ring
  have hy : y = 2 * (y / 2) := by ring
  have hs : (x + y) / 2 = x / 2 + y / 2 := by ring
  rw [hs]
  conv_lhs => rw [hx, hy]
  generalize x / 2 = u
  generalize y / 2 = v
  rw [show 2 * u + 2 * v = 2 * (u + v) by ring, Real.sin_two_mul, Real.sin_two_mul,
    Real.sin_two_mul, Real.sin_add, Real.cos_add]
  have hu := Real.sin_sq_add_cos_sq u
  have hv := Real.sin_sq_add_cos_sq v
  linear_combination (-2 * Real.sin v * Real.cos v) * hu + (-2 * Real.sin u * Real.cos u) * hv

/-- Giving a pion of mass m the share z of energy E costs m²/(2zE) for its mass and, from
    `splitting_cost` in leading order, Eξ²z(1 − z)/8 for the split (ξ = Ea/ħc). For z ≤ ½ the total
    is at least mξ/√8. -/
theorem pion_cost (m E ξ z : ℝ) (hm : 0 < m) (hE : 0 < E) (hξ : 0 < ξ) (hz : 0 < z)
    (hz2 : z ≤ 1 / 2) :
    (m * ξ) ^ 2 / 8 ≤ (m ^ 2 / (2 * z * E) + E * ξ ^ 2 * z * (1 - z) / 8) ^ 2 := by
  have h := four_mul_le_sq_add (m ^ 2 / (2 * z * E)) (E * ξ ^ 2 * z * (1 - z) / 8)
  have e : 4 * (m ^ 2 / (2 * z * E)) * (E * ξ ^ 2 * z * (1 - z) / 8)
      = (m * ξ) ^ 2 * (1 - z) / 4 := by field_simp; ring
  rw [e] at h
  have : 0 < (m * ξ) ^ 2 := by positivity
  nlinarith

/-- At 5 × 10¹⁹ eV a microwave photon of 3 × 10⁻³ eV (several times the average) brings at most
    6 × 10⁻³ eV to the balance. Whichever of pion (m = 1.349 × 10⁸) and proton (heavier) takes the
    smaller share z ≤ ½, the split is not affordable. Energies in eV. -/
theorem pion_production_shut (m ξ z : ℝ) (hm : 1.349e8 ≤ m) (hξ : 0 < ξ)
    (hx : ξ ^ 2 = (5e19 * 1.602176634e-19 / (SI.ħ * SI.c)) ^ 2 * lp2 SI) (hz : 0 < z)
    (hz2 : z ≤ 1 / 2) :
    2 * 3e-3 < m ^ 2 / (2 * z * 5e19) + 5e19 * ξ ^ 2 * z * (1 - z) / 8 := by
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have h := pion_cost m 5e19 ξ z hm0 (by norm_num) hξ hz hz2
  have hb : (1.6e-17 : ℝ) < ξ ^ 2 := by rw [hx]; unfold lp2; norm_num [SI]
  have hm2 : (1.349e8 : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by norm_num) hm 2
  have h1 : (0.1 : ℝ) ^ 2 < (m * ξ) ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_right hm2 (sq_nonneg ξ)
    rw [mul_pow]; norm_num at hb this ⊢; linarith
  have hz3 : 0 ≤ 1 - z := by linarith
  have h2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (h1.trans_le h)
  norm_num at h2 ⊢; linarith

end PionProduction

/-! ## §61 Running the truss: why there is a speed limit

From here on the rules are programs as well as formulas. `#guard` lines run them, in exact
arithmetic, each time the file is checked. Time advances in ticks, and a rule is *local* if a
node's next state depends only on itself and the nodes it shares a strut with.

**Why there is a speed limit.** Under any local rule, what a node does after n ticks cannot depend
on anything more than n struts away (`speed_limit`). No force law, symmetry or metric is used. This
gives a maximum speed of one strut per tick; that it is the same for every moving observer is more
than locality can give, and is not shown.

**The wave rule runs backwards.** Swap the last two states, run the same program, and the past comes
back exactly (`history_recovered`).

**Do ticks change the cosmic-ray tests?** §3 and §59 let time run smoothly. With ticks the wave rule
is sin²(Ω/2) = λ sin²(θ/2), where Ω is phase per tick, θ phase per strut, and λ = (ch/a)² for tick h
(`tick_dispersion`). On a single chain λ = 1 is allowed and light has no lag at all
(`chain_no_lag`). On a d-dimensional cubic truss every wave is stable only if λ ≤ 1/d
(`cubic_tick_limit`). In three dimensions light at the largest tick then keeps up exactly along the
body diagonal (`diagonal_no_lag`) but still lags along a strut (`axis_lag`). So ticks change the
size of the lag and its direction dependence but cannot remove it. The numbers in §59 and §60 are
for smooth time; §66 gives them for every stable tick. -/

section Running

/-- Run a rule k times on a stored state. -/
def runArr {α : Type*} {N : ℕ} (F : (Fin N → α) → Fin N → α) : ℕ → Vector α N → Vector α N
  | 0, v => v
  | k + 1, v => runArr F k (Vector.ofFn (F v.get))

/-- The program does what the mathematics says: k runs are k applications of the rule. -/
theorem runArr_get {α : Type*} {N : ℕ} (F : (Fin N → α) → Fin N → α) (k : ℕ) (v : Vector α N) :
    (runArr F k v).get = F^[k] v.get := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [runArr, ih, Function.iterate_succ_apply]
    congr 1
    funext i
    simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
    rfl

/-- y can be reached from x along at most n links. -/
def Within {V : Type*} (link : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => x = y ∨ ∃ z, link x z ∧ Within link n z y

theorem Within.succ {V : Type*} {link : V → V → Prop} {n : ℕ} {x y : V}
    (h : Within link n x y) : Within link (n + 1) x y := by
  induction n generalizing x with
  | zero => exact Or.inl h
  | succ n ih =>
    rcases h with h | ⟨z, hz, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, hz, ih h⟩

theorem Within.self {V : Type*} (link : V → V → Prop) (n : ℕ) (x : V) : Within link n x x := by
  cases n with
  | zero => rfl
  | succ n => exact Or.inl rfl

/-- A rule is local if a node's next state depends only on itself and its linked neighbours. -/
def IsLocal {V α : Type*} (link : V → V → Prop) (F : (V → α) → V → α) : Prop :=
  ∀ p q x, p x = q x → (∀ y, link x y → p y = q y) → F p x = F q x

/-- The speed limit. If two states agree at every node within n links of x, then after n ticks of
    any local rule they still agree at x: news travels at most one link per tick. -/
theorem speed_limit {V α : Type*} (link : V → V → Prop) (F : (V → α) → V → α)
    (hF : IsLocal link F) (n : ℕ) (p q : V → α) (x : V)
    (h : ∀ y, Within link n x y → p y = q y) : F^[n] p x = F^[n] q x := by
  induction n generalizing x with
  | zero => exact h x rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine hF _ _ _ (ih x fun y hy => h y hy.succ) fun z hz => ?_
    exact ih z fun y hy => h y (Or.inr ⟨z, hz, hy⟩)

end Running

section WaveProgram
variable {V R : Type*} [Fintype V] [CommRing R]

/-- One tick of the truss wave rule. Each node stores (previous, present); w is strut stiffness
    times the tick squared. -/
def waveTick (w : V → V → R) (p : V → R × R) (x : V) : R × R :=
  ((p x).2, 2 * (p x).2 - (p x).1 + ∑ y, w x y * ((p y).2 - (p x).2))

theorem waveTick_local (w : V → V → R) : IsLocal (fun x y => w x y ≠ 0) (waveTick w) := by
  intro p q x hx hy
  unfold waveTick
  rw [hx]
  congr 2
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : w x y = 0
  · rw [h, zero_mul, zero_mul]
  · rw [hy y h]

/-- Exchange previous and present. -/
def reverse (p : V → R × R) (x : V) : R × R := (p x).swap

theorem waveTick_undo (w : V → V → R) (p : V → R × R) :
    reverse (waveTick w (reverse (waveTick w p))) = p := by
  funext x
  simp only [reverse, waveTick, Prod.swap]
  ext
  · dsimp only; ring
  · rfl

/-- The wave rule has no arrow of time: run n ticks, reverse, run n more, reverse, and the
    starting state is back exactly. -/
theorem history_recovered (w : V → V → R) (n : ℕ) (p : V → R × R) :
    reverse ((waveTick w)^[n] (reverse ((waveTick w)^[n] p))) = p := by
  induction n generalizing p with
  | zero => funext x; simp [reverse]
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ n p, Function.iterate_succ_apply]
    have h : waveTick w (reverse (waveTick w ((waveTick w)^[n] p)))
        = reverse ((waveTick w)^[n] p) := by
      have := waveTick_undo w ((waveTick w)^[n] p)
      funext x
      have hx := congrFun this x
      simp only [reverse] at hx ⊢
      rw [← hx, Prod.swap_swap]
    rw [h, ih]

end WaveProgram

section Ticks

/-- On a chain with λ = 1 a pulse of any shape moves exactly one strut per tick, undistorted. -/
theorem chain_no_lag {R : Type*} [CommRing R] (f g : ℤ → R) :
    let u : ℤ → ℤ → R := fun n j => f (j - n) + g (j + n)
    ∀ n j, u (n + 1) j - 2 * u n j + u (n - 1) j = u n (j + 1) - 2 * u n j + u n (j - 1) := by
  intro u n j
  simp only [u]
  rw [show j - (n + 1) = j - 1 - n by ring, show j + (n + 1) = j + 1 + n by ring,
    show j - (n - 1) = j + 1 - n by ring, show j + (n - 1) = j - 1 + n by ring]
  ring

/-- The wave rule with ticks: cos(θj − Ωn) solves it when sin²(Ω/2) = λ sin²(θ/2). -/
theorem tick_dispersion (lam θ Ω : ℝ)
    (h : Real.sin (Ω / 2) ^ 2 = lam * Real.sin (θ / 2) ^ 2) (n j : ℤ) :
    let u : ℝ → ℝ → ℝ := fun n j => Real.cos (θ * j - Ω * n)
    u (n + 1) j + u (n - 1) j - 2 * u n j = lam * (u n (j + 1) + u n (j - 1) - 2 * u n j) := by
  intro u
  simp only [u]
  have a := second_difference (θ * j - Ω * n) Ω
  have b := second_difference (θ * j - Ω * n) θ
  rw [show θ * (j : ℝ) - Ω * (n + 1) = θ * j - Ω * n - Ω by ring,
    show θ * (j : ℝ) - Ω * (n - 1) = θ * j - Ω * n + Ω by ring,
    show θ * ((j : ℝ) + 1) - Ω * n = θ * j - Ω * n + θ by ring,
    show θ * ((j : ℝ) - 1) - Ω * n = θ * j - Ω * n - θ by ring, b]
  rw [h] at a
  linarith

/-- On a cubic truss with d directions every wave has a real frequency iff λ ≤ 1/d. -/
theorem cubic_tick_limit (d : ℕ) (hd : 0 < d) (lam : ℝ) (hl : 0 ≤ lam) :
    (∀ θ : Fin d → ℝ, lam * ∑ i, Real.sin (θ i / 2) ^ 2 ≤ 1) ↔ lam ≤ 1 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  constructor
  · intro h
    simpa using h fun _ => π
  · intro h θ
    refine (mul_le_mul_of_nonneg_left ?_ hl).trans h
    calc ∑ i, Real.sin (θ i / 2) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Real.sin_sq_le_one _
      _ = d := by simp

/-- At the largest tick, a wave along the body diagonal of a cubic truss (equal phase θ on every
    axis) has no lag: Ω = θ, which is the speed c for every wavelength. -/
theorem diagonal_no_lag (d : ℕ) (hd : 0 < d) (θ Ω : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) (w0 : 0 ≤ Ω)
    (w1 : Ω ≤ π)
    (h : Real.sin (Ω / 2) ^ 2 = 1 / d * ∑ _i : Fin d, Real.sin (θ / 2) ^ 2) : Ω = θ := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : Real.sin (Ω / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
    rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have p1 : 0 ≤ Real.sin (Ω / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have p2 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 := (pow_left_inj₀ p1 p2 two_ne_zero).mp h2
  have := Real.injOn_sin (show Ω / 2 ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨by linarith, by linarith⟩)
    (show θ / 2 ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨by linarith, by linarith⟩) h3
  linarith

/-- Along a strut, whenever λ < 1, every wave lags: Ω < √λ·θ, so its phase speed is below c.
    In two or more dimensions λ ≤ 1/d < 1, so no choice of tick removes this. -/
theorem axis_lag (lam θ Ω : ℝ) (hl : 0 < lam) (hl1 : lam < 1) (h0 : 0 < θ) (h1 : θ ≤ π)
    (w1 : Ω ≤ π) (h : Real.sin (Ω / 2) = Real.sqrt lam * Real.sin (θ / 2)) :
    Ω < Real.sqrt lam * θ := by
  have s0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hl
  have s1 : Real.sqrt lam < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hl1
  have hr := sine_ratio (Real.sqrt lam * (θ / 2)) (θ / 2) (by positivity)
    (by nlinarith) (by linarith)
  have hlt : Real.sin (Ω / 2) < Real.sin (Real.sqrt lam * (θ / 2)) := by
    rw [h]
    refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ θ / 2 by linarith)
    linarith
  by_contra hn
  push Not at hn
  have hy : 0 < Real.sqrt lam * (θ / 2) := by positivity
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := Real.sqrt lam * (θ / 2)) (y := Ω / 2)
    (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  linarith

end Ticks

/-! **Runs.** A ring of 12 nodes with λ = 1, kicked at node 0. -/

/-- Strut weights of a ring. -/
def ringStruts (N : ℕ) {R : Type*} [Zero R] (k : R) (x y : Fin N) : R :=
  if (x.val + 1) % N = y.val ∨ (y.val + 1) % N = x.val then k else 0

/-- Present values after n ticks, starting from rest with 1 at node 0. -/
def kickedRing (N : ℕ) (lam : ℚ) (n : ℕ) : List ℚ :=
  (runArr (waveTick (ringStruts N lam)) n
    (Vector.ofFn fun i => if i.val = 0 then (0, 1) else (0, 0))).toList.map Prod.snd

-- After 3 ticks nodes 4 to 8, more than three struts away, have heard nothing.
#guard kickedRing 12 1 3 = [0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1]
#guard ((kickedRing 12 (1 / 3) 3).drop 4).take 5 = [0, 0, 0, 0, 0]

/-! ## §62 The arrow of time

The wave rule of §61 runs equally well in both directions. Heat does not. Let a quantity u (energy,
or probability) leak along struts: each tick, x gains w x y (u y − u x) from every neighbour y, with
w symmetric and at most all of a node's content leaving per tick.

* The total never changes (`heat_total`) and no node leaves the range of values already present
  (`heat_le`, `le_heat`).
* Σ f(u) never rises for any convex f (`heat_convex`). With f = u log u this is the second law:
  entropy never falls (`second_law`).
* If any strut joins unequal nodes, entropy strictly rises (`second_law_strict`), and the truss
  never returns to that state (`no_return`).

**What is assumed.** The leak rule is an input. It is not derived from the wave rule, and it could
not be derived without a further assumption, since that rule has no direction of time. What is shown
is that equal exchange along struts is enough; the truss's shape does not matter. -/

section Heat
variable {V : Type*} [Fintype V]

/-- One tick of heat flow. -/
def heat {R : Type*} [CommRing R] (w : V → V → R) (u : V → R) (x : V) : R :=
  u x + ∑ y, w x y * (u y - u x)

theorem heat_local {R : Type*} [CommRing R] (w : V → V → R) :
    IsLocal (fun x y => w x y ≠ 0) (heat w) := by
  intro p q x hx hy
  unfold heat
  rw [hx]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : w x y = 0
  · rw [h, zero_mul, zero_mul]
  · rw [hy y h]

/-- Nothing is lost. -/
theorem heat_total (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (u : V → ℝ) :
    ∑ x, heat w u x = ∑ x, u x := by
  unfold heat
  rw [Finset.sum_add_distrib]
  have h : ∑ x, ∑ y, w x y * (u y - u x) = -∑ x, ∑ y, w x y * (u y - u x) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hs y x]; ring
  linarith

variable [DecidableEq V]

/-- The share of y's content found at x after one tick. -/
def share (w : V → V → ℝ) (x y : V) : ℝ := w x y + if y = x then 1 - ∑ z, w x z else 0

theorem share_sum (w : V → V → ℝ) (x : V) : ∑ y, share w x y = 1 := by
  simp [share, Finset.sum_add_distrib]

theorem share_nonneg (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (h1 : ∀ x, ∑ y, w x y ≤ 1)
    (x y : V) : 0 ≤ share w x y := by
  unfold share
  have := hw x y; have := h1 x
  split_ifs <;> linarith

theorem share_symm (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (x y : V) :
    share w x y = share w y x := by
  unfold share
  by_cases h : y = x
  · rw [h]
  · rw [hs x y, ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- A tick replaces each value by an average of the old ones. -/
theorem heat_eq (w : V → V → ℝ) (u : V → ℝ) (x : V) : heat w u x = ∑ y, share w x y * u y := by
  simp only [heat, share, add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
  ring

theorem heat_le (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (h1 : ∀ x, ∑ y, w x y ≤ 1)
    (u : V → ℝ) (M : ℝ) (hu : ∀ y, u y ≤ M) (x : V) : heat w u x ≤ M := by
  rw [heat_eq]
  calc ∑ y, share w x y * u y ≤ ∑ y, share w x y * M :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (share_nonneg w hw h1 x y)
    _ = M := by rw [← Finset.sum_mul, share_sum, one_mul]

theorem le_heat (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (h1 : ∀ x, ∑ y, w x y ≤ 1)
    (u : V → ℝ) (M : ℝ) (hu : ∀ y, M ≤ u y) (x : V) : M ≤ heat w u x := by
  rw [heat_eq]
  calc M = ∑ y, share w x y * M := by rw [← Finset.sum_mul, share_sum, one_mul]
    _ ≤ ∑ y, share w x y * u y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (share_nonneg w hw h1 x y)

/-- Averaging over columns as well as rows. -/
theorem share_swap (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (g : V → ℝ) :
    ∑ x, ∑ y, share w x y * g y = ∑ y, g y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, Finset.sum_congr rfl fun x _ => share_symm w hs x y, share_sum, one_mul]

/-- The general second law: Σ f(u) never rises, for every convex f. -/
theorem heat_convex (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (h1 : ∀ x, ∑ y, w x y ≤ 1) (s : Set ℝ) (f : ℝ → ℝ) (hf : ConvexOn ℝ s f) (u : V → ℝ)
    (hu : ∀ x, u x ∈ s) : ∑ x, f (heat w u x) ≤ ∑ x, f (u x) := by
  rw [← share_swap w hs fun y => f (u y)]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [heat_eq]
  simpa only [smul_eq_mul] using
    hf.map_sum_le (fun y _ => share_nonneg w hw h1 x y) (share_sum w x) fun y _ => hu y

/-- Entropy −Σ u log u. -/
noncomputable def entropy (u : V → ℝ) : ℝ := ∑ x, Real.negMulLog (u x)

/-- The second law on any truss: entropy never falls. -/
theorem second_law (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (h1 : ∀ x, ∑ y, w x y ≤ 1) (u : V → ℝ) (hu : ∀ x, 0 ≤ u x) :
    entropy u ≤ entropy (heat w u) := by
  have h := heat_convex w hs hw h1 (Set.Ici 0) _ Real.strictConvexOn_mul_log.convexOn u hu
  simp only [entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- It strictly rises while any strut joins unequal nodes, if no node empties in one tick. -/
theorem second_law_strict (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (h1 : ∀ x, ∑ y, w x y < 1) (u : V → ℝ) (hu : ∀ x, 0 ≤ u x) (a b : V) (hab : 0 < w a b)
    (hne : u a ≠ u b) : entropy u < entropy (heat w u) := by
  have hP := share_nonneg w hw fun x => (h1 x).le
  have hJ : ∀ x, heat w u x * Real.log (heat w u x) ≤
      ∑ y, share w x y * (u y * Real.log (u y)) := fun x => by
    rw [heat_eq]
    simpa only [smul_eq_mul] using Real.strictConvexOn_mul_log.convexOn.map_sum_le
      (fun y _ => hP x y) (share_sum w x) fun y _ => hu y
  have hlt : heat w u a * Real.log (heat w u a) <
      ∑ y, share w a y * (u y * Real.log (u y)) := by
    refine lt_of_le_of_ne (hJ a) fun he => hne ?_
    rw [heat_eq] at he
    have := (Real.strictConvexOn_mul_log.map_sum_eq_iff' (fun y _ => hP a y) (share_sum w a)
      (fun y _ => hu y)).mp (by simpa only [smul_eq_mul] using he)
    have ha := this a (Finset.mem_univ _) (by
      have := hw a a; have := h1 a; simp only [share, ite_true]; linarith)
    have hb := this b (Finset.mem_univ _) (by
      have := hP a b
      have hba : b ≠ a := fun h => hne (by rw [h])
      simp only [share, ite_eq_right hba]; linarith)
    rw [ha, hb]
  have hsum := Finset.sum_lt_sum (fun x _ => hJ x) ⟨a, Finset.mem_univ _, hlt⟩
  rw [share_swap w hs fun y => u y * Real.log (u y)] at hsum
  simp only [entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- The arrow of time: a truss with any unequal strut never comes back to its present state. -/
theorem no_return (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (h1 : ∀ x, ∑ y, w x y < 1) (u : V → ℝ) (hu : ∀ x, 0 ≤ u x) (a b : V) (hab : 0 < w a b)
    (hne : u a ≠ u b) (n : ℕ) : (heat w)^[n + 1] u ≠ u := by
  have key : ∀ n, (∀ x, 0 ≤ (heat w)^[n + 1] u x) ∧ entropy u < entropy ((heat w)^[n + 1] u) := by
    intro n
    induction n with
    | zero => exact ⟨le_heat w hw (fun x => (h1 x).le) u 0 hu,
        second_law_strict w hs hw h1 u hu a b hab hne⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨le_heat w hw (fun x => (h1 x).le) _ 0 ih.1,
        ih.2.trans_le (second_law w hs hw (fun x => (h1 x).le) _ ih.1)⟩
  intro h
  have := (key n).2
  rw [h] at this
  exact lt_irrefl _ this

end Heat

/-! **Runs.** One unit of heat on a ring of 4 nodes, a quarter leaking along each strut. -/

/-- Heat on a ring after n ticks, starting with 1 at node 0. -/
def heatedRing (N : ℕ) (k : ℚ) (n : ℕ) : List ℚ :=
  (runArr (heat (ringStruts N k)) n (Vector.ofFn fun i => if i.val = 0 then 1 else 0)).toList

#guard heatedRing 4 (1 / 4) 1 = [1 / 2, 1 / 4, 0, 1 / 4]
#guard heatedRing 4 (1 / 4) 2 = [3 / 8, 1 / 4, 1 / 8, 1 / 4]
#guard (heatedRing 12 (1 / 4) 30).sum = 1

/-! ## §63 Short-range forces, and a solver that knows its error

Gravity on the truss reaches any distance (§40), because flux that enters a node must leave it. Let
each node instead lose flux at a rate m times its potential:

  Σ_y w x y (φ x − φ y) + m φ x = b x.

* The field then falls by at least the factor q = W/(W + m) with every strut crossed, W being the
  largest total weight at a node. So it dies exponentially, whatever the truss's shape
  (`short_range`).
* On a chain it is exactly e^(−κj), with m = 2 cosh κ − 2 (`yukawa_chain`). This is the lattice form
  of Yukawa's force, of range 1/κ struts.
* The same leak gives waves a lowest frequency (`rest_frequency`), which is a rest mass: ħω₀ = Mc².
  For ranges much longer than a strut, range and mass are then tied by the standard relation
  range = ħ/(Mc), used here and not proved. For the charged pion that is 1.41 × 10⁻¹⁵ m
  (`pion_range`), about the distance between neighbours in an atomic nucleus.

**What is assumed.** The leak is an input. The truss does not say which fields leak or how much, and
the pion's mass is measured, not derived.

**The solver.** Setting every node to the average its neighbours and load ask for, again and again,
converges to the field from any start, and n rounds leave at most qⁿ of the starting error
(`relax_error`). -/

section Leak
variable {V : Type*} [Fintype V]

/-- One round of the solver: every node balances its neighbours, its load b and its leak m. -/
def relax {R : Type*} [Field R] (w : V → V → R) (m : R) (b φ : V → R) (x : V) : R :=
  (b x + ∑ y, w x y * φ y) / (m + ∑ y, w x y)

/-- The states the solver leaves alone are exactly the fields of the leaking truss. -/
theorem relax_fixed_iff (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (m : ℝ) (hm : 0 < m)
    (b φ : V → ℝ) :
    relax w m b φ = φ ↔ ∀ x, ∑ y, w x y * (φ x - φ y) + m * φ x = b x := by
  rw [funext_iff]
  refine forall_congr' fun x => ?_
  have hd : 0 < m + ∑ y, w x y := add_pos_of_pos_of_nonneg hm (Finset.sum_nonneg fun y _ => hw x y)
  unfold relax
  rw [div_eq_iff hd.ne']
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  constructor <;> intro h <;> linarith

theorem leak_ratio (W m s : ℝ) (hm : 0 < m) (hs : 0 ≤ s) (h : s ≤ W) :
    s / (m + s) ≤ W / (W + m) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- One round shrinks the largest difference between two states by q = W/(W + m). -/
theorem relax_contracts (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (m W : ℝ) (hm : 0 < m)
    (hW : ∀ x, ∑ y, w x y ≤ W) (b φ ψ : V → ℝ) (D : ℝ) (hD : ∀ y, |φ y - ψ y| ≤ D) (x : V) :
    |relax w m b φ x - relax w m b ψ x| ≤ W / (W + m) * D := by
  have hs : 0 ≤ ∑ y, w x y := Finset.sum_nonneg fun y _ => hw x y
  have hd : 0 < m + ∑ y, w x y := by linarith
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD x)
  have e : relax w m b φ x - relax w m b ψ x
      = (∑ y, w x y * (φ y - ψ y)) / (m + ∑ y, w x y) := by
    unfold relax
    rw [← sub_div]; congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [e, abs_div, abs_of_pos hd]
  calc |∑ y, w x y * (φ y - ψ y)| / (m + ∑ y, w x y)
      ≤ (∑ y, w x y) * D / (m + ∑ y, w x y) := by
        refine div_le_div_of_nonneg_right ?_ hd.le
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw x y)]
        exact mul_le_mul_of_nonneg_left (hD y) (hw x y)
    _ = (∑ y, w x y) / (m + ∑ y, w x y) * D := by ring
    _ ≤ W / (W + m) * D := mul_le_mul_of_nonneg_right (leak_ratio W m _ hm hs (hW x)) hD0

/-- Error bound: after n rounds from any start ψ, at most qⁿ of the starting error is left. -/
theorem relax_error (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (m W : ℝ) (hm : 0 < m)
    (hW : ∀ x, ∑ y, w x y ≤ W) (b φ ψ : V → ℝ) (hφ : relax w m b φ = φ) (D : ℝ)
    (hD : ∀ y, |ψ y - φ y| ≤ D) (n : ℕ) (x : V) :
    |(relax w m b)^[n] ψ x - φ x| ≤ (W / (W + m)) ^ n * D := by
  induction n generalizing x with
  | zero => simpa using hD x
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have h := relax_contracts w hw m W hm hW b _ φ _ ih x
    rw [hφ] at h
    rw [mul_assoc]; exact h

/-- Short range. Where no load lies within n struts, the field is at most qⁿ⁺¹ of its largest
    value. -/
theorem short_range (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (m W : ℝ) (hm : 0 < m)
    (hW : ∀ x, ∑ y, w x y ≤ W) (b φ : V → ℝ) (hφ : relax w m b φ = φ) (B : ℝ)
    (hB : ∀ y, |φ y| ≤ B) (n : ℕ) (x : V)
    (hb : ∀ y, Within (fun x y => w x y ≠ 0) n x y → b y = 0) :
    |φ x| ≤ (W / (W + m)) ^ (n + 1) * B := by
  have step : ∀ (x : V) (D : ℝ), 0 ≤ D → b x = 0 → (∀ y, w x y ≠ 0 → |φ y| ≤ D) →
      |φ x| ≤ W / (W + m) * D := by
    intro x D hD hbx hy
    have hs : 0 ≤ ∑ y, w x y := Finset.sum_nonneg fun y _ => hw x y
    have hd : 0 < m + ∑ y, w x y := by linarith
    have e : φ x = (∑ y, w x y * φ y) / (m + ∑ y, w x y) := by
      have := congrFun hφ x
      unfold relax at this
      rw [hbx, zero_add] at this
      exact this.symm
    rw [e, abs_div, abs_of_pos hd]
    calc |∑ y, w x y * φ y| / (m + ∑ y, w x y)
        ≤ (∑ y, w x y) * D / (m + ∑ y, w x y) := by
          refine div_le_div_of_nonneg_right ?_ hd.le
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (hw x y)]
          by_cases h : w x y = 0
          · rw [h, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hy y h) (hw x y)
      _ = (∑ y, w x y) / (m + ∑ y, w x y) * D := by ring
      _ ≤ W / (W + m) * D := mul_le_mul_of_nonneg_right (leak_ratio W m _ hm hs (hW x)) hD
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun y _ => hw x y).trans (hW x)
  have hq : 0 ≤ W / (W + m) := by positivity
  induction n generalizing x with
  | zero =>
    rw [zero_add, pow_one]
    exact step x B hB0 (hb x rfl) fun y _ => hB y
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact step x _ (by positivity) (hb x (Within.self _ _ x)) fun y hy =>
      ih y fun z hz => hb z (Or.inr ⟨y, hy, hz⟩)

end Leak

section Yukawa

/-- On a chain the leaking field is exactly exponential, away from the load. -/
theorem yukawa_chain (κ m j : ℝ) (hm : m = 2 * Real.cosh κ - 2) :
    Real.exp (-κ * (j + 1)) + Real.exp (-κ * (j - 1)) - 2 * Real.exp (-κ * j)
      = m * Real.exp (-κ * j) := by
  rw [hm, Real.cosh_eq, show -κ * (j + 1) = -κ * j + -κ by ring,
    show -κ * (j - 1) = -κ * j + κ by ring, Real.exp_add, Real.exp_add]
  ring

/-- With a leak, every wave has at least the rest frequency: ω² = ω₀² + 4s sin²(ka/2) ≥ ω₀², with
    equality only for the uniform wave (0 ≤ ka ≤ π). -/
theorem rest_frequency (ω ω₀ s k a : ℝ) (hs : 0 < s) (h0 : 0 ≤ k * a) (h1 : k * a ≤ π)
    (h : ω ^ 2 = ω₀ ^ 2 + 4 * s * Real.sin (k * a / 2) ^ 2) :
    ω₀ ^ 2 ≤ ω ^ 2 ∧ (ω ^ 2 = ω₀ ^ 2 ↔ k * a = 0) := by
  refine ⟨by rw [h]; nlinarith [sq_nonneg (Real.sin (k * a / 2))], fun he => ?_, fun he => ?_⟩
  · by_contra hn
    have hp : 0 < k * a := lt_of_le_of_ne h0 (Ne.symm hn)
    have : 0 < Real.sin (k * a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [Real.pi_pos])
    have : 0 < 4 * s * Real.sin (k * a / 2) ^ 2 := by positivity
    linarith
  · rw [h, he]; simp

/-- Range ħ/(Mc) of a force carried by the charged pion, Mc² = 139.570 MeV. -/
theorem pion_range (M : ℝ) (hM : M * SI.c ^ 2 = 139.570e6 * 1.602176634e-19) :
    1.41e-15 < SI.ħ / (M * SI.c) ∧ SI.ħ / (M * SI.c) < 1.42e-15 := by
  have hc : SI.c ≠ 0 := by norm_num [SI]
  have e : M * SI.c = 139.570e6 * 1.602176634e-19 / SI.c := by
    rw [eq_div_iff hc, ← hM]; ring
  rw [e]
  constructor
  · norm_num [SI]
  · norm_num [SI]

end Yukawa

/-! **Runs.** A unit load at node 0 of a ring of 12, struts of weight 1 and leak 1, so q = 2/3. -/

/-- The solver after n rounds from zero. -/
def leakyRing (N : ℕ) (m : ℚ) (n : ℕ) : List ℚ :=
  (runArr (relax (ringStruts N 1) m fun i => if i.val = 0 then 1 else 0) n
    (Vector.replicate N 0)).toList

-- A node n struts away is untouched until round n + 1 (§61).
#guard leakyRing 12 1 3 = [11 / 27, 1 / 9, 1 / 27, 0, 0, 0, 0, 0, 0, 0, 1 / 27, 1 / 9]
-- After 40 rounds, two more change no node by as much as one part in a million.
#guard ((leakyRing 12 1 40).zip (leakyRing 12 1 42)).all fun p => |p.1 - p.2| < 1 / 10 ^ 6

/-! ## §64 A program that checks for time loops

§16 showed that a finite network has a time function exactly when it has no loops, without saying
how to tell. Here is how. Strike out every event that nothing remaining leads to, and repeat. After
as many rounds as there are events, nothing is left exactly when there were no loops
(`loopFree_iff`). The round in which an event goes is then its date, and every step runs from an
earlier date to a later one (`age_lt`).

So on a finite truss the order of time can be computed from the links alone. Whether the truss's
dynamics keeps it loop-free remains open (§16). -/

section Checker
variable {V : Type*} [Fintype V] [DecidableEq V] (step : V → V → Prop) [DecidableRel step]

/-- Keep only the events that some remaining event leads to. -/
def peel (S : Finset V) : Finset V := S.filter fun y => ∃ x ∈ S, step x y

/-- The checker. -/
def loopFree : Bool := decide ((peel step)^[Fintype.card V] Finset.univ = ∅)

/-- The number of rounds an event survives: its date. -/
def age (x : V) : ℕ :=
  ((Finset.range (Fintype.card V)).filter fun k => x ∈ (peel step)^[k] Finset.univ).card

omit [DecidableEq V] in
theorem loop_survives (n : ℕ) (x : V) (hx : Relation.TransGen step x x) :
    x ∈ (peel step)^[n] Finset.univ := by
  induction n generalizing x with
  | zero => exact Finset.mem_univ x
  | succ n ih =>
    rw [Function.iterate_succ_apply', peel, Finset.mem_filter]
    refine ⟨ih x hx, ?_⟩
    obtain ⟨y, hxy, hyx⟩ := Relation.TransGen.tail'_iff.mp hx
    exact ⟨y, ih y (Relation.TransGen.head' hyx hxy), hyx⟩

omit [DecidableEq V] in
theorem peel_card_lt (h : ∀ x, ¬ Relation.TransGen step x x) (S : Finset V) (hS : S.Nonempty) :
    (peel step S).card < S.card := by
  obtain ⟨t, ht⟩ := time_of_acyclic step h
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image t hS
  refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x, hx, ?_⟩)
  rintro ⟨y, hy, hyx⟩
  exact absurd (ht y x hyx) (not_lt.mpr (hmin y hy))

omit [DecidableEq V] in
theorem peel_card_le (h : ∀ x, ¬ Relation.TransGen step x x) (n : ℕ) :
    ((peel step)^[n] Finset.univ).card ≤ Fintype.card V - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ((peel step)^[n] Finset.univ).eq_empty_or_nonempty with he | hne
    · rw [he]; simp [peel]
    · have := peel_card_lt step h _ hne
      omega

/-- The checker is right: it answers true exactly when no chain of steps returns to its start. -/
theorem loopFree_iff : loopFree step = true ↔ ∀ x, ¬ Relation.TransGen step x x := by
  unfold loopFree
  rw [decide_eq_true_iff]
  constructor
  · intro h x hx
    have := loop_survives step (Fintype.card V) x hx
    rw [h] at this
    exact absurd this (Finset.notMem_empty x)
  · intro h
    have := peel_card_le step h (Fintype.card V)
    rw [Nat.sub_self] at this
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp this)

/-- The dates are right: when the checker passes, every step goes to a strictly later date. -/
theorem age_lt (h : loopFree step = true) (x y : V) (hxy : step x y) : age step x < age step y := by
  unfold loopFree at h
  rw [decide_eq_true_iff] at h
  set L : V → Finset ℕ := fun z =>
    (Finset.range (Fintype.card V)).filter fun k => z ∈ (peel step)^[k] Finset.univ with hL
  have next : ∀ k, x ∈ (peel step)^[k] Finset.univ → y ∈ (peel step)^[k] Finset.univ →
      y ∈ (peel step)^[k + 1] Finset.univ := fun k hx hy => by
    rw [Function.iterate_succ_apply', peel, Finset.mem_filter]
    exact ⟨hy, x, hx, hxy⟩
  have down : ∀ k z, z ∈ (peel step)^[k + 1] Finset.univ → z ∈ (peel step)^[k] Finset.univ :=
    fun k z hz => by
      rw [Function.iterate_succ_apply', peel, Finset.mem_filter] at hz
      exact hz.1
  have both : ∀ k, x ∈ (peel step)^[k] Finset.univ → y ∈ (peel step)^[k + 1] Finset.univ := by
    intro k
    induction k with
    | zero => exact fun hx => next 0 hx (Finset.mem_univ y)
    | succ k ih => exact fun hx => next (k + 1) hx (ih (down k x hx))
  have hsub : insert 0 ((L x).image Nat.succ) ⊆ L y := by
    intro k hk
    rw [Finset.mem_insert, Finset.mem_image] at hk
    rcases hk with rfl | ⟨j, hj, rfl⟩
    · simp only [hL, Finset.mem_filter, Finset.mem_range]
      exact ⟨Fintype.card_pos_iff.mpr ⟨y⟩, Finset.mem_univ y⟩
    · simp only [hL, Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hy := both j hj.2
      refine ⟨lt_of_le_of_ne hj.1 fun he => ?_, hy⟩
      rw [Nat.succ_eq_add_one] at he
      rw [he, h] at hy
      exact Finset.notMem_empty y hy
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Nat.succ_injective]
    at hc
  exact hc

end Checker

/-! **Runs.** -/

/-- Steps of a network of N events given as a list of pairs. -/
def steps (N : ℕ) (l : List (ℕ × ℕ)) (x y : Fin N) : Prop := (x.val, y.val) ∈ l

instance (N : ℕ) (l : List (ℕ × ℕ)) : DecidableRel (steps N l) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∈ l))

-- Two routes from event 0 to event 4, then the same network with a step back from 4 to 1.
#guard loopFree (steps 5 [(0, 1), (1, 2), (2, 4), (0, 3), (3, 4)])
#guard List.ofFn (age (steps 5 [(0, 1), (1, 2), (2, 4), (0, 3), (3, 4)])) = [1, 2, 3, 2, 4]
#guard !loopFree (steps 5 [(0, 1), (1, 2), (2, 4), (0, 3), (3, 4), (4, 1)])

/-! ## §65 Why three dimensions?

Let space have d dimensions, and let a mass's pull spread evenly over the surface around it, as in
§9b. That surface grows as r^(d−1), so the pull falls as 1/r^(d−1).

* **Orbits.** A circular orbit survives a small push iff d < 4 (`orbit_stable_iff`). In four
  dimensions or more, a planet nudged inward falls in and one nudged outward is lost.
* **Escape.** A mass can be escaped iff d ≥ 3 (`escape_iff_dimension`). In one or two dimensions the
  climb costs unlimited energy.
* **Both** hold iff d = 3 (`only_three`).

The orbit half is Ehrenfest's argument of 1917; the escape half is the criterion of §48. Gravity is
Newtonian and orbits are slow. This says what three dimensions make possible. It does not say why
the truss should have three, which QTS takes as given. -/

section Dimension

/-- Radial acceleration at distance r of a body with angular momentum L (per unit mass), pulled
    with strength k/r^(d−1). -/
noncomputable def radialAccel (L k : ℝ) (d : ℕ) (r : ℝ) : ℝ := L ^ 2 / r ^ 3 - k / r ^ (d - 1)

/-- At a circular orbit the acceleration changes with r at the rate (d − 4)L²/r⁴. -/
theorem radialAccel_deriv (L k : ℝ) (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r)
    (circular : radialAccel L k d r = 0) :
    HasDerivAt (radialAccel L k d) (((d : ℝ) - 4) * L ^ 2 / r ^ 4) r := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h1 : HasDerivAt (fun r : ℝ => L ^ 2 / r ^ 3) (-(L ^ 2 * (3 * r ^ 2)) / (r ^ 3) ^ 2) r := by
    refine ((hasDerivAt_const r (L ^ 2)).div (hasDerivAt_pow 3 r) (by positivity)).congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun r : ℝ => k / r ^ n) (-(k * (n * r ^ (n - 1))) / (r ^ n) ^ 2) r := by
    refine ((hasDerivAt_const r k).div (hasDerivAt_pow n r) (by positivity)).congr_deriv ?_
    ring
  have h := h1.sub h2
  have hk : k = L ^ 2 * r ^ n / r ^ 3 := by
    simp only [radialAccel, Nat.add_sub_cancel] at circular
    have hn : r ^ n ≠ 0 := by positivity
    field_simp at circular ⊢
    linarith
  have hpow : (n : ℝ) * r ^ (n - 1) * r = n * r ^ n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring
  have e : ((n + 1 : ℕ) - 4 : ℝ) * L ^ 2 / r ^ 4 =
      -(L ^ 2 * (3 * r ^ 2)) / (r ^ 3) ^ 2 - -(k * (n * r ^ (n - 1))) / (r ^ n) ^ 2 := by
    have hn : r ^ n ≠ 0 := by positivity
    have h3 : (n : ℝ) * r ^ (n - 1) = n * r ^ n / r := by rw [eq_div_iff hr.ne']; exact hpow
    rw [h3, hk]; push_cast
    field_simp
    ring
  rw [e]
  exact h

/-- A circular orbit is stable (a push outward pulls it back in) iff space has fewer than four
    dimensions. -/
theorem orbit_stable_iff (L k : ℝ) (hL : L ≠ 0) (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r)
    (circular : radialAccel L k d r = 0) : deriv (radialAccel L k d) r < 0 ↔ d < 4 := by
  rw [(radialAccel_deriv L k d hd r hr circular).deriv, mul_div_assoc]
  have hp : 0 < L ^ 2 / r ^ 4 := by positivity
  have h : ((d : ℝ) - 4) * (L ^ 2 / r ^ 4) < 0 ↔ (d : ℝ) < 4 :=
    ⟨fun h => by by_contra hn; push Not at hn; nlinarith, fun h => by nlinarith⟩
  rw [h]; exact_mod_cast Iff.rfl

/-- With struts per shell growing as r^(d−1), an isolated mass can be escaped iff d ≥ 3. -/
theorem escape_iff_dimension (T : ShellTruss) (N : ℕ) (hM : 0 < T.enclosed N)
    (hvac : ∀ i, N < i → T.m i = 0) (κ : ℝ) (hκ : 0 < κ) (d : ℕ) (hd : 1 ≤ d)
    (hw : ∀ n, T.w n = κ * (n + 1) ^ (d - 1)) : T.Escapable N ↔ 3 ≤ d := by
  rw [T.escape_iff N hM hvac]
  have e : (fun n => 1 / T.w n) =
      fun n : ℕ => κ⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ (d - 1)) := by
    funext n; rw [hw n]; push_cast; rw [one_div, one_div, mul_inv]
  rw [e, summable_mul_left_iff (inv_ne_zero hκ.ne'),
    summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (d - 1)) 1,
    Real.summable_one_div_nat_pow]
  omega

/-- Stable orbits and escape together single out three dimensions. -/
theorem only_three (T : ShellTruss) (N : ℕ) (hM : 0 < T.enclosed N)
    (hvac : ∀ i, N < i → T.m i = 0) (κ : ℝ) (hκ : 0 < κ) (d : ℕ) (hd : 1 ≤ d)
    (hw : ∀ n, T.w n = κ * (n + 1) ^ (d - 1)) (L k : ℝ) (hL : L ≠ 0) (r : ℝ) (hr : 0 < r)
    (circular : radialAccel L k d r = 0) :
    (deriv (radialAccel L k d) r < 0 ∧ T.Escapable N) ↔ d = 3 := by
  rw [orbit_stable_iff L k hL d hd r hr circular,
    escape_iff_dimension T N hM hvac κ hκ d hd hw]
  omega

end Dimension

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

/-! ## §67 One principle behind the field rules

Earlier sections assumed separately the wave rule (§3, §61), Poisson's law (§9b) and the leaking
field (§63). Here all three follow from one statement about energy. Let each strut store energy
½w(φ y − φ x)², each node store ½mφ², and a load b couple as bφ.

* **Fields at rest.** A field has least energy iff Lφ = mφ + b (`least_energy_iff`). With m = 0 and
  b = 4πGρ this is Poisson's law (`poisson_from_energy`), so Gauss's law follows from energy alone
  (`gauss_from_energy`). With m > 0 it is the leaking field of §63.
* **Fields in motion.** Give each node unit inertia and let time tick. The action is stationary iff
  the next state is the one the wave rule gives (`stationary_iff_tick`).

**What is still assumed.** That struts store energy quadratically, that nature makes the action
stationary, and that mass loads the truss with strength 4πG. Newton's constant and the masses are
measured. Three assumptions have become one; none of this shows that space is a truss. -/

section Principle
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Energy of a field: struts, leak and load. -/
noncomputable def fieldEnergy (w : V → V → ℝ) (m : ℝ) (b φ : V → ℝ) : ℝ :=
  strutEnergy w φ / 2 + m / 2 * ∑ x, φ x ^ 2 + ∑ x, b x * φ x

omit [DecidableEq V] in
theorem lap_add_smul (w : V → V → ℝ) (φ η : V → ℝ) (t : ℝ) (x : V) :
    lap w (fun y => φ y + t * η y) x = lap w φ x + t * lap w η x := by
  unfold lap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
theorem lap_selfadjoint (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (φ η : V → ℝ) :
    ∑ x, φ x * lap w η x = ∑ x, η x * lap w φ x := by
  have e : ∀ f g : V → ℝ, ∑ x, f x * lap w g x
      = ∑ x, ∑ y, w x y * (f x * g y) - ∑ x, ∑ y, w x y * (f x * g x) := fun f g => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold lap
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, e]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs y x]; ring
  · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
/-- Energy of a displaced field: exact to second order. -/
theorem fieldEnergy_shift (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (m : ℝ) (b φ η : V → ℝ)
    (t : ℝ) : fieldEnergy w m b (fun x => φ x + t * η x) = fieldEnergy w m b φ
      + t * ∑ x, η x * (m * φ x + b x - lap w φ x)
      + t ^ 2 * (strutEnergy w η / 2 + m / 2 * ∑ x, η x ^ 2) := by
  have E : ∀ f : V → ℝ, strutEnergy w f = -∑ x, f x * lap w f x := fun f => by
    rw [sum_mul_lap w hs f]; ring
  have sa := lap_selfadjoint w hs φ η
  unfold fieldEnergy
  rw [E, E, E]
  simp only [lap_add_smul, mul_add, add_mul, add_sq, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have a1 : ∑ x, φ x * (t * lap w η x) = t * ∑ x, η x * lap w φ x := by
    rw [← sa, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a2 : ∑ x, t * η x * lap w φ x = t * ∑ x, η x * lap w φ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a3 : ∑ x, t * η x * (t * lap w η x) = t ^ 2 * ∑ x, η x * lap w η x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a4 : ∑ x, 2 * φ x * (t * η x) = 2 * t * ∑ x, η x * φ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a5 : ∑ x, (t * η x) ^ 2 = t ^ 2 * ∑ x, η x ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a6 : ∑ x, b x * (t * η x) = t * ∑ x, η x * b x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a7 : ∑ x, η x * (m * φ x) = m * ∑ x, η x * φ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [a1, a2, a3, a4, a5, a6, a7]; ring

/-- A linear term that vanishes against every push vanishes at every node. -/
theorem vanishes_of_pushes (r : V → ℝ) (h : ∀ η : V → ℝ, ∑ x, η x * r x = 0) (x : V) :
    r x = 0 := by
  simpa using h fun y => if y = x then 1 else 0

/-- Least energy is the field equation: no more and no less. -/
theorem least_energy_iff (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (m : ℝ) (hm : 0 ≤ m) (b φ : V → ℝ) :
    (∀ ψ, fieldEnergy w m b φ ≤ fieldEnergy w m b ψ) ↔ ∀ x, lap w φ x = m * φ x + b x := by
  have Q : ∀ η : V → ℝ, 0 ≤ strutEnergy w η / 2 + m / 2 * ∑ x, η x ^ 2 := fun η => by
    have := strutEnergy_nonneg w hw η
    have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg (η x)
    positivity
  constructor
  · intro h x
    have : m * φ x + b x - lap w φ x = 0 := by
      refine vanishes_of_pushes (fun x => m * φ x + b x - lap w φ x) (fun η => ?_) x
      set g := ∑ x, η x * (m * φ x + b x - lap w φ x) with hg
      set q := strutEnergy w η / 2 + m / 2 * ∑ x, η x ^ 2 with hq
      have ht : ∀ t : ℝ, 0 ≤ t * g + t ^ 2 * q := fun t => by
        have := h fun x => φ x + t * η x
        rw [fieldEnergy_shift w hs m b φ η t, ← hg, ← hq] at this; linarith
      have hq0 : 0 ≤ q := Q η
      have h1 := ht (-g / (q + 1))
      have hp : 0 < q + 1 := by linarith
      have e : -g / (q + 1) * g + (-g / (q + 1)) ^ 2 * q = -(g ^ 2 / (q + 1) ^ 2) := by
        field_simp; ring
      rw [e] at h1
      have h2 : g ^ 2 / (q + 1) ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
      rcases div_eq_zero_iff.mp h2 with h3 | h3
      · exact pow_eq_zero_iff two_ne_zero |>.mp h3
      · exact absurd h3 (by positivity)
    linarith
  · intro h ψ
    have e : ψ = fun x => φ x + 1 * (ψ x - φ x) := by funext x; ring
    rw [e, fieldEnergy_shift w hs m b φ _ 1]
    have z : ∑ x, (ψ x - φ x) * (m * φ x + b x - lap w φ x) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [h x]; ring
    rw [z]
    have := Q fun x => ψ x - φ x
    linarith

/-- Poisson's law is least energy. -/
theorem poisson_from_energy (G : ℝ) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, 0 ≤ w x y) (φ ρ : V → ℝ) :
    (∀ ψ, fieldEnergy w 0 (fun x => 4 * π * G * ρ x) φ
        ≤ fieldEnergy w 0 (fun x => 4 * π * G * ρ x) ψ) ↔
      ∀ x, lap w φ x = 4 * π * G * ρ x := by
  rw [least_energy_iff w hs hw 0 le_rfl]
  simp

/-- Gauss's law with Poisson's law no longer assumed. -/
theorem gauss_from_energy (G : ℝ) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, 0 ≤ w x y) (φ ρ : V → ℝ)
    (least : ∀ ψ, fieldEnergy w 0 (fun x => 4 * π * G * ρ x) φ
      ≤ fieldEnergy w 0 (fun x => 4 * π * G * ρ x) ψ) (A : Finset V) :
    boundaryFlux w φ A = 4 * π * G * ∑ x ∈ A, ρ x :=
  gauss_law G w hs φ ρ ((poisson_from_energy G w hs hw φ ρ).mp least) A

/-- The part of the action that involves the present state q, between previous state p and next
    state r: kinetic energy of both ticks less the field energy. -/
noncomputable def tickAction (w : V → V → ℝ) (m : ℝ) (b p r q : V → ℝ) : ℝ :=
  (∑ x, (q x - p x) ^ 2) / 2 + (∑ x, (r x - q x) ^ 2) / 2 - fieldEnergy w m b q

/-- The action is stationary exactly when the next state obeys the wave rule, with leak m and load
    b. For m = 0 and b = 0 this is `waveTick`. -/
theorem stationary_iff_tick (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (m : ℝ)
    (b p q r : V → ℝ) :
    (∀ η : V → ℝ, HasDerivAt (fun t : ℝ => tickAction w m b p r fun x => q x + t * η x) 0 0) ↔
      ∀ x, r x = 2 * q x - p x + lap w q x - m * q x - b x := by
  have shift : ∀ (η : V → ℝ) (t : ℝ), tickAction w m b p r (fun x => q x + t * η x)
      = tickAction w m b p r q
        + t * ∑ x, η x * (2 * q x - p x + lap w q x - m * q x - b x - r x)
        + t ^ 2 * (∑ x, η x ^ 2 - (strutEnergy w η / 2 + m / 2 * ∑ x, η x ^ 2)) := by
    intro η t
    unfold tickAction
    rw [fieldEnergy_shift w hs]
    have k1 : ∑ x, (q x + t * η x - p x) ^ 2 = ∑ x, (q x - p x) ^ 2
        + 2 * t * ∑ x, η x * (q x - p x) + t ^ 2 * ∑ x, η x ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have k2 : ∑ x, (r x - (q x + t * η x)) ^ 2 = ∑ x, (r x - q x) ^ 2
        - 2 * t * ∑ x, η x * (r x - q x) + t ^ 2 * ∑ x, η x ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have k3 : ∑ x, η x * (2 * q x - p x + lap w q x - m * q x - b x - r x)
        = ∑ x, η x * (q x - p x) - ∑ x, η x * (r x - q x)
          - ∑ x, η x * (m * q x + b x - lap w q x) := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [k1, k2, k3]; ring
  have der : ∀ η : V → ℝ, HasDerivAt
      (fun t : ℝ => tickAction w m b p r fun x => q x + t * η x)
      (∑ x, η x * (2 * q x - p x + lap w q x - m * q x - b x - r x)) 0 := by
    intro η
    simp only [shift η]
    refine ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).congr_deriv ?_
    simp
  constructor
  · intro h x
    have := vanishes_of_pushes (fun x => 2 * q x - p x + lap w q x - m * q x - b x - r x)
      (fun η => (der η).unique (h η)) x
    linarith
  · intro h η
    have z : ∑ x, η x * (2 * q x - p x + lap w q x - m * q x - b x - r x) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [h x]; ring
    have := der η
    rwa [z] at this

end Principle

/-! ## §68 The lag of light, proved

§66 used the expansion E² ≈ k²(1 − χ(ka)²/12) without proving it. Here it is proved with an error
bound, for any pattern of struts. Strut j has weight w j and the wave advances by phase κ·p j along
it. The weights are scaled so that Σ w p² = 1, which makes c the speed of long waves. With
Q = Σ w p⁴, the lag factor is χ = Q − λ (`strut_lag`). On the cubic truss Q = Σ nᵢ⁴, the formula of
the paper (`cubic_lag`, `energy_lag`). -/

section Lag

theorem nonneg_of_slope (f f' : ℝ → ℝ) (h : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hp : ∀ x, 0 ≤ x → 0 ≤ f' x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have m : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (h y).continuousAt.continuousWithinAt)
    (fun y _ => (h y).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [(h y).deriv]
      rw [interior_Ici] at hy
      exact hp y (le_of_lt hy))
  have := m (Set.self_mem_Ici) hx hx
  rwa [h0] at this

/-- Cosine lies between two Taylor sums. -/
theorem cos_between (x : ℝ) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have pw : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun y : ℝ => y ^ n) (n * x ^ (n - 1)) x :=
    fun n x => hasDerivAt_pow n x
  have s1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - x + x ^ 3 / 6 :=
    nonneg_of_slope _ (fun x => Real.cos x - 1 + x ^ 2 / 2)
      (fun x => (((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add
        ((pw 3 x).div_const 6)).congr_deriv (by norm_num; ring)) (by simp)
      fun x _ => by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have c1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 4 / 24 - x ^ 2 / 2 - Real.cos x + 1 :=
    nonneg_of_slope _ (fun x => Real.sin x - x + x ^ 3 / 6)
      (fun x => ((((pw 4 x).div_const 24).sub ((pw 2 x).div_const 2)).sub
        (Real.hasDerivAt_cos x)).add_const 1 |>.congr_deriv (by norm_num; ring)) (by simp) s1
  have s2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 5 / 120 - x ^ 3 / 6 + x - Real.sin x :=
    nonneg_of_slope _ (fun x => x ^ 4 / 24 - x ^ 2 / 2 - Real.cos x + 1)
      (fun x => ((((pw 5 x).div_const 120).sub ((pw 3 x).div_const 6)).add (hasDerivAt_id x)).sub
        (Real.hasDerivAt_sin x) |>.congr_deriv (by norm_num; ring)) (by simp) c1
  have c2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - 1 + x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 :=
    nonneg_of_slope _ (fun x => x ^ 5 / 120 - x ^ 3 / 6 + x - Real.sin x)
      (fun x => ((((Real.hasDerivAt_cos x).sub_const 1).add ((pw 2 x).div_const 2)).sub
        ((pw 4 x).div_const 24)).add ((pw 6 x).div_const 720) |>.congr_deriv
          (by norm_num; ring)) (by simp) s2
  have a := c1 |x| (abs_nonneg x)
  have b := c2 |x| (abs_nonneg x)
  rw [Real.cos_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs] at a
  rw [Real.cos_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring,
    show |x| ^ 6 = (|x| ^ 2) ^ 3 by ring, sq_abs] at b
  constructor <;> nlinarith

/-- The arithmetic behind `strut_lag`: cos Ω = 1 − u and W = Ω² pin W down to third order. -/
theorem lag_arith (u W L X Y : ℝ) (W0 : 0 ≤ W) (L0 : 0 ≤ L) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (rough : W ≤ 5 / 2 * L) (uL : u ≤ L / 2) (ulo : L / 2 - X / 2 ≤ u)
    (uhi : u ≤ L / 2 - X / 2 + Y / 2) (c0 : u ≤ W / 2) (c1 : W / 2 - W ^ 2 / 24 ≤ u)
    (c2 : u ≤ W / 2 - W ^ 2 / 24 + W ^ 3 / 720) :
    |W - (L - X + L ^ 2 / 12)| ≤ Y + L * X / 6 + L ^ 3 / 6 := by
  have L3 : 0 ≤ L ^ 3 := by positivity
  have LX : 0 ≤ L * X := mul_nonneg L0 X0
  have W2 : W ^ 2 ≤ 25 / 4 * L ^ 2 := by
    calc W ^ 2 ≤ (5 / 2 * L) ^ 2 := pow_le_pow_left₀ W0 rough 2
      _ = _ := by ring
  have W3 : W ^ 3 ≤ 125 / 8 * L ^ 3 := by
    calc W ^ 3 ≤ (5 / 2 * L) ^ 3 := pow_le_pow_left₀ W0 rough 3
      _ = _ := by ring
  have WL : W ≤ L + 25 / 48 * L ^ 2 := by linarith
  have up : W ^ 2 ≤ L ^ 2 + 2 * L ^ 3 := by
    rcases le_total W L with h | h
    · linarith [pow_le_pow_left₀ W0 h 2]
    · have q := mul_le_mul (show W - L ≤ 25 / 48 * L ^ 2 by linarith)
        (show W + L ≤ 7 / 2 * L by linarith) (by linarith) (by positivity)
      have e1 : (W - L) * (W + L) = W ^ 2 - L ^ 2 := by ring
      have e2 : 25 / 48 * L ^ 2 * (7 / 2 * L) = 175 / 96 * L ^ 3 := by ring
      rw [e1, e2] at q
      linarith
  have lo : L ^ 2 - 2 * (L * X) ≤ W ^ 2 := by
    have h1 : L * (L - X) ≤ L * W := mul_le_mul_of_nonneg_left (by linarith) L0
    have h2 := sq_nonneg (W - L)
    have e1 : (W - L) ^ 2 = W ^ 2 - 2 * (L * W) + L ^ 2 := by ring
    have e2 : L * (L - X) = L ^ 2 - L * X := by ring
    linarith
  rw [abs_le]
  constructor <;> linarith

variable {ι : Type*} [Fintype ι]

/-- Phase per tick of light when strut j, of weight w j, sees phase θ j. -/
noncomputable def strutPhase (lam : ℝ) (w θ : ι → ℝ) : ℝ :=
  Real.arccos (1 - lam * ∑ j, w j * (1 - Real.cos (θ j)))

theorem strutPhase_cubic (lam : ℝ) (θ : ι → ℝ) :
    strutPhase lam (fun _ => 1) θ = tickPhase lam 0 θ := by
  simp [strutPhase, tickPhase]

/-- The lag of light on any pattern of struts, with its error. -/
theorem strut_lag (lam κ : ℝ) (w p : ι → ℝ) (hl : 0 ≤ lam) (hw : ∀ j, 0 ≤ w j)
    (stable : lam * ∑ j, w j ≤ 1) (unit : ∑ j, w j * p j ^ 2 = 1) :
    |strutPhase lam w (fun j => κ * p j) ^ 2
        - lam * κ ^ 2 * (1 - (∑ j, w j * p j ^ 4 - lam) * κ ^ 2 / 12)|
      ≤ lam * κ ^ 6 * ((∑ j, w j * p j ^ 6) / 360 + lam * (∑ j, w j * p j ^ 4) / 72
          + lam ^ 2 / 6) := by
  set Q := ∑ j, w j * p j ^ 4 with hQ
  set R := ∑ j, w j * p j ^ 6 with hR
  set T := ∑ j, w j * (1 - Real.cos (κ * p j)) with hT
  set Ω := strutPhase lam w (fun j => κ * p j) with hΩ
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  have R0 : 0 ≤ R := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  have T0 : 0 ≤ T := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j) (by linarith [Real.cos_le_one (κ * p j)])
  have T2 : T ≤ 2 * ∑ j, w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [Real.neg_one_le_cos (κ * p j), hw j]
  have eT : ∑ j, w j * ((κ * p j) ^ 2 / 2 - (κ * p j) ^ 4 / 24) = κ ^ 2 / 2 - κ ^ 4 * Q / 24 := by
    have : ∀ j, w j * ((κ * p j) ^ 2 / 2 - (κ * p j) ^ 4 / 24)
        = κ ^ 2 / 2 * (w j * p j ^ 2) - κ ^ 4 / 24 * (w j * p j ^ 4) := fun j => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, unit, ← hQ]; ring
  have eR : ∑ j, w j * ((κ * p j) ^ 6 / 720) = κ ^ 6 * R / 720 := by
    have : ∀ j, w j * ((κ * p j) ^ 6 / 720) = κ ^ 6 / 720 * (w j * p j ^ 6) := fun j => by ring
    simp only [this, ← Finset.mul_sum, ← hR]; ring
  have Tlo : κ ^ 2 / 2 - κ ^ 4 * Q / 24 ≤ T := by
    rw [← eT]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by linarith [(cos_between (κ * p j)).2]) (hw j)
  have Thi : T ≤ κ ^ 2 / 2 - κ ^ 4 * Q / 24 + κ ^ 6 * R / 720 := by
    rw [← eT, ← eR, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [(cos_between (κ * p j)).1]) (hw j)
  have Thalf : T ≤ κ ^ 2 / 2 := by
    have : ∑ j, w j * ((κ * p j) ^ 2 / 2) = κ ^ 2 / 2 := by
      have : ∀ j, w j * ((κ * p j) ^ 2 / 2) = κ ^ 2 / 2 * (w j * p j ^ 2) := fun j => by ring
      simp only [this, ← Finset.mul_sum, unit, mul_one]
    rw [← this]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by linarith [Real.one_sub_sq_div_two_le_cos (x := κ * p j)]) (hw j)
  have cΩ : Real.cos Ω = 1 - lam * T :=
    Real.cos_arccos (by nlinarith) (by nlinarith [mul_nonneg hl T0])
  have Ω0 : 0 ≤ Ω := Real.arccos_nonneg _
  have Ωπ : Ω ≤ π := Real.arccos_le_pi _
  -- a first, rough bound on Ω²
  set W := Ω ^ 2 with hW
  have W0 : 0 ≤ W := sq_nonneg _
  set L := lam * κ ^ 2 with hL
  have L0 : 0 ≤ L := mul_nonneg hl (sq_nonneg _)
  have TL : lam * T ≤ L / 2 := by rw [hL]; nlinarith
  have rough : W ≤ 5 / 2 * L := by
    have h := Real.cos_le_one_sub_mul_cos_sq (x := Ω) (by rw [abs_of_nonneg Ω0]; exact Ωπ)
    rw [cΩ] at h
    have pi2 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have : 2 / π ^ 2 * W ≤ L / 2 := by linarith
    have e : W = π ^ 2 / 2 * (2 / π ^ 2 * W) := by field_simp
    have : W ≤ π ^ 2 / 2 * (L / 2) := by
      rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have hi := (cos_between Ω).1
  have lo := (cos_between Ω).2
  rw [cΩ, show Ω ^ 4 = W ^ 2 by rw [hW]; ring] at lo
  rw [cΩ, show Ω ^ 4 = W ^ 2 by rw [hW]; ring, show Ω ^ 6 = W ^ 3 by rw [hW]; ring] at hi
  have lT1 := mul_le_mul_of_nonneg_left Tlo hl
  have lT2 := mul_le_mul_of_nonneg_left Thi hl
  have t : lam * κ ^ 2 * (1 - (Q - lam) * κ ^ 2 / 12)
      = L - lam * (κ ^ 4 * Q / 12) + L ^ 2 / 12 := by rw [hL]; ring
  have g : lam * κ ^ 6 * (R / 360 + lam * Q / 72 + lam ^ 2 / 6)
      = lam * (κ ^ 6 * R) / 360 + L * (lam * (κ ^ 4 * Q / 12)) / 6 + L ^ 3 / 6 := by
    rw [hL]; ring
  have low := Real.one_sub_sq_div_two_le_cos (x := Ω)
  rw [cΩ] at low
  rw [t, g]
  exact lag_arith (lam * T) W L _ _ W0 L0 (by positivity) (by positivity) rough TL
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The cubic truss in three dimensions: χ = Σ nᵢ⁴ − λ, with error at most λκ⁶/30. -/
theorem cubic_lag (lam κ : ℝ) (n : Fin 3 → ℝ) (hl : 0 ≤ lam) (stable : lam ≤ 1 / 3)
    (hn : ∑ i, n i ^ 2 = 1) :
    |tickPhase lam 0 (fun i => κ * n i) ^ 2
        - lam * κ ^ 2 * (1 - lagFactor lam n * κ ^ 2 / 12)| ≤ lam * κ ^ 6 / 30 := by
  have h := strut_lag lam κ (fun _ => 1) n hl (fun _ => zero_le_one)
    (by simp; linarith) (by simpa using hn)
  rw [strutPhase_cubic] at h
  simp only [one_mul] at h
  have n1 : ∀ i, n i ^ 2 ≤ 1 := fun i => by
    rw [← hn]; exact Finset.single_le_sum (f := fun i => n i ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have q1 : ∑ i, n i ^ 4 ≤ 1 := by
    rw [← hn]; exact Finset.sum_le_sum fun i _ => by nlinarith [n1 i, sq_nonneg (n i)]
  have r1 : ∑ i, n i ^ 6 ≤ 1 := by
    rw [← hn]; exact Finset.sum_le_sum fun i _ => by
      nlinarith [n1 i, sq_nonneg (n i), pow_le_one₀ (sq_nonneg (n i)) (n1 i) (n := 2),
        mul_le_mul_of_nonneg_left (pow_le_one₀ (sq_nonneg (n i)) (n1 i) (n := 2)) (sq_nonneg (n i))]
  have q0 : 0 ≤ ∑ i, n i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  refine h.trans ?_
  have k0 : 0 ≤ lam * κ ^ 6 := by positivity
  have : (∑ i, n i ^ 6) / 360 + lam * (∑ i, n i ^ 4) / 72 + lam ^ 2 / 6 ≤ 1 / 30 := by nlinarith
  calc _ ≤ lam * κ ^ 6 * (1 / 30) := mul_le_mul_of_nonneg_left this k0
    _ = _ := by ring

/-- Energy of light with wave number k along n: strut length a, tick √λ·a, units ħ = c = 1. -/
noncomputable def lightEnergy (lam a k : ℝ) (n : Fin 3 → ℝ) : ℝ :=
  tickPhase lam 0 (fun i => k * a * n i) / (Real.sqrt lam * a)

/-- The formula used in §59–§66 and the paper: E² = k²(1 − χ(ka)²/12), to within k²(ka)⁴/30. -/
theorem energy_lag (lam a k : ℝ) (n : Fin 3 → ℝ) (hl : 0 < lam) (stable : lam ≤ 1 / 3)
    (ha : 0 < a) (hn : ∑ i, n i ^ 2 = 1) :
    |lightEnergy lam a k n ^ 2 - k ^ 2 * (1 - lagFactor lam n * (k * a) ^ 2 / 12)|
      ≤ k ^ 2 * (k * a) ^ 4 / 30 := by
  have h := cubic_lag lam (k * a) n hl.le stable hn
  have d : 0 < lam * a ^ 2 := by positivity
  have e : lightEnergy lam a k n ^ 2 - k ^ 2 * (1 - lagFactor lam n * (k * a) ^ 2 / 12)
      = (tickPhase lam 0 (fun i => k * a * n i) ^ 2
        - lam * (k * a) ^ 2 * (1 - lagFactor lam n * (k * a) ^ 2 / 12)) / (lam * a ^ 2) := by
    unfold lightEnergy
    rw [div_pow, mul_pow, Real.sq_sqrt hl.le]; field_simp
  rw [e, abs_div, abs_of_pos d, div_le_iff₀ d]
  refine h.trans (le_of_eq ?_); ring

end Lag

/-! ## §69 Towards general relativity: the weak-field equations

§67 gave one number per node, which is Newton's gravity. Suppose instead that small changes of
strut lengths form a symmetric tensor h, as lengths do. Ask for the field rule of h. A wave has
momentum vector p; on the truss its components are (2/a)sin(kᵢa/2), and the results hold for every p.
The most general rule with two differences has five numbers a, b, c, d, e (`Rule`, `Rule.op`).

* **Relabelling nodes changes nothing physical.** It alters h by pᵢξⱼ + pⱼξᵢ. If that is never
  felt, then b = −a, d = a and e = −c (`relabelling_forces`).
* **The rule comes from an energy**, so it is symmetric, which gives c = d (`energy_symmetric`).

One number is left, the strength of gravity. What remains is exactly the linear Einstein equation
(`einstein_forced`). Two results follow. Matter must be conserved, since the left side always is
(`source_conserved`). For a body at rest the equation gives Newton's law (`newton_from_einstein`),
and light feels twice the pull, the bending of §37, now without taking the lapse from relativity
(`light_feels_double`).

**What is assumed.** A tensor field on the truss; no effect of relabelling; an energy with two
differences; and the same speed c in space and time directions (the signature η).

§77–§81 trace each of these to something more basic.

**What is missing.** The full equations are not linear. In the continuum, gravity's own energy must
act as a source, and repeating that step is known to build up Einstein's theory. Published studies of
triangulated space (Regge calculus) conclude that it converges to that theory. This section does not
prove it. -/

section LinearGravity

/-- Signature: time −1, space +1. -/
noncomputable def sgn : Fin 4 → ℝ := ![-1, 1, 1, 1]

noncomputable def eta (i j : Fin 4) : ℝ := if i = j then sgn i else 0

noncomputable def mdot (u v : Fin 4 → ℝ) : ℝ := ∑ i, sgn i * u i * v i

noncomputable def mtrace (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ i, sgn i * h i i

noncomputable def mdiv (p : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (j : Fin 4) : ℝ := ∑ i, sgn i * p i * h i j

/-- Full contraction of two tensors. -/
noncomputable def pair (h g : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, sgn i * sgn j * h i j * g i j

/-- The five numbers of the most general two-difference rule for a symmetric tensor. -/
structure Rule where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

noncomputable def Rule.op (r : Rule) (p : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  r.a * mdot p p * h i j + r.b * (p i * mdiv p h j + p j * mdiv p h i)
    + r.c * eta i j * mdot p (mdiv p h) + r.d * (p i * p j) * mtrace h
    + r.e * eta i j * mdot p p * mtrace h

/-- The change of h when nodes are relabelled by ξ. -/
def relabel (p ξ : Fin 4 → ℝ) (i j : Fin 4) : ℝ := p i * ξ j + p j * ξ i

/-- Einstein's linear operator: a = 1/2, b = −1/2, c = d = 1/2, e = −1/2. -/
noncomputable def einstein : Rule := ⟨1 / 2, -1 / 2, 1 / 2, 1 / 2, -1 / 2⟩

theorem relabelling_forces (r : Rule) (h : ∀ p ξ i j, r.op p (relabel p ξ) i j = 0) :
    r.b = -r.a ∧ r.d = r.a ∧ r.e = -r.c := by
  have h1 := h ![0, 1, 0, 0] ![0, 0, 1, 0] 1 2
  have h2 := h ![0, 1, 0, 0] ![0, 1, 0, 0] 2 2
  have h3 := h ![0, 1, 0, 0] ![0, 1, 0, 0] 1 1
  simp [Rule.op, relabel, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem energy_symmetric (r : Rule)
    (h : ∀ p f g, (∀ i j, f i j = f j i) → (∀ i j, g i j = g j i) →
      pair f (r.op p g) = pair g (r.op p f)) : r.c = r.d := by
  have h1 := h ![0, 1, 0, 0] (fun i j => if i = 1 ∧ j = 1 then 1 else 0)
    (fun i j => if i = 2 ∧ j = 2 then 1 else 0)
    (fun i j => by simp only [and_comm]) (fun i j => by simp only [and_comm])
  simp [pair, Rule.op, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four] at h1
  linarith

/-- Relabelling and energy leave one number free: the rule is Einstein's linear operator times a
    strength. -/
theorem einstein_forced (r : Rule) (h : ∀ p ξ i j, r.op p (relabel p ξ) i j = 0)
    (s : ∀ p f g, (∀ i j, f i j = f j i) → (∀ i j, g i j = g j i) →
      pair f (r.op p g) = pair g (r.op p f)) (p : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ)
    (i j : Fin 4) : r.op p f i j = 2 * r.a * einstein.op p f i j := by
  obtain ⟨hb, hd, he⟩ := relabelling_forces r h
  have hc := energy_symmetric r s
  simp only [Rule.op, einstein, hb, hd, he, hc]
  ring

/-- The converse: Einstein's linear operator does not feel relabelling. -/
theorem einstein_relabel (p ξ : Fin 4 → ℝ) (i j : Fin 4) :
    einstein.op p (relabel p ξ) i j = 0 := by
  have t : mtrace (relabel p ξ) = 2 * mdot p ξ := by
    simp only [mtrace, relabel, mdot, Fin.sum_univ_four]; ring
  have v : ∀ j, mdiv p (relabel p ξ) j = mdot p p * ξ j + p j * mdot p ξ := fun j => by
    simp only [mdiv, relabel, mdot, Fin.sum_univ_four]; ring
  have dd : mdot p (mdiv p (relabel p ξ)) = 2 * mdot p p * mdot p ξ := by
    simp only [mdot, v, Fin.sum_univ_four]; ring
  simp only [Rule.op, einstein, t, v, dd, relabel]
  ring

/-- Matter must be conserved: whatever h is, Einstein's operator has no divergence. -/
theorem source_conserved (κ : ℝ) (p : Fin 4 → ℝ) (h T : Fin 4 → Fin 4 → ℝ) (hκ : κ ≠ 0)
    (sym : ∀ i j, h i j = h j i) (field : ∀ i j, einstein.op p h i j = κ * T i j) (j : Fin 4) :
    mdiv p T j = 0 := by
  have e : κ * mdiv p T j = mdiv p (einstein.op p h) j := by
    simp only [mdiv, field, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have z : mdiv p (einstein.op p h) j = 0 := by
    have s1 := sym 0 1; have s2 := sym 0 2; have s3 := sym 0 3
    have s4 := sym 1 2; have s5 := sym 1 3; have s6 := sym 2 3
    fin_cases j <;>
      simp [mdiv, Rule.op, einstein, mdot, mtrace, eta, sgn, Fin.sum_univ_four, s1, s2, s3, s4,
        s5, s6] <;> ring
  rw [z] at e
  exact (mul_eq_zero.mp e).resolve_left hκ

/-- The field of a body at rest: every diagonal entry is −2φ (units c = 1). -/
def restField (φ : ℝ) (i j : Fin 4) : ℝ := if i = j then -2 * φ else 0

/-- Newton's law from Einstein's linear equation: with −k²φ = 4πGρ, the rest field solves the
    equation whose only source is the mass density ρ, in every component. -/
theorem newton_from_einstein (G ρ φ k₁ k₂ k₃ : ℝ)
    (poisson : -(k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) * φ = 4 * π * G * ρ) (i j : Fin 4) :
    einstein.op ![0, k₁, k₂, k₃] (restField φ) i j
      = 8 * π * G * (if i = 0 ∧ j = 0 then ρ else 0) := by
  have e : 8 * π * G * ρ = -2 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) * φ := by linarith
  fin_cases i <;> fin_cases j <;>
    simp [Rule.op, einstein, restField, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four] <;>
    linarith

/-- Slow matter feels h₀₀. Light moving along direction 3 feels h₀₀ + h₃₃, which is twice as
    much. -/
theorem light_feels_double (φ : ℝ) :
    restField φ 0 0 + restField φ 3 3 = 2 * restField φ 0 0 := by
  simp [restField]; ring

end LinearGravity

/-! ## §70 Which numbers can QTS predict?

QTS takes the strength of gravity, the particle masses and the energy of empty space from
measurement. Could a cleverer proof derive them? No: the rules hold equally well for other values.

* The same struts carrying the same field fit any strength of gravity (`same_truss_any_gravity`), so
  no formula in the struts and the field can give G (`no_formula_for_gravity`).
* Every mass ratio occurs among waves that obey the rule (`any_mass_ratio`).
* Adding a constant energy to empty space changes neither the field at rest nor its motion
  (`vacuum_energy_unfelt`, `vacuum_energy_unfelt_motion`).

What QTS does give is one link. If area comes in units of a² and that unit is the Planck area, then
measuring the strut length fixes G, and measuring G fixes the strut length (`gravity_from_strut`).

To predict more, QTS needs a further rule. These theorems show that none of the present ones can do
it. -/

section FreeConstants
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The truss that carries a given field on given struts when gravity has strength G. -/
noncomputable def trussWith (G : ℝ) (hG : 0 < G) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) : QTSTruss V where
  G := G
  G_pos := hG
  w := w
  w_symm := hs
  w_nonneg := hw
  φ := φ
  ρ := fun x => lap w φ x / (4 * π * G)
  poisson := fun x => by have := Real.pi_pos; field_simp

/-- Same struts, same field, any two strengths of gravity. Only the inferred masses differ. -/
theorem same_truss_any_gravity (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) (G₁ G₂ : ℝ) (h₁ : 0 < G₁) (h₂ : 0 < G₂) :
    ∃ T₁ T₂ : QTSTruss V, T₁.w = T₂.w ∧ T₁.φ = T₂.φ ∧ T₁.G = G₁ ∧ T₂.G = G₂ ∧
      ∀ x, G₁ * T₁.ρ x = G₂ * T₂.ρ x :=
  ⟨trussWith G₁ h₁ w hs hw φ, trussWith G₂ h₂ w hs hw φ, rfl, rfl, rfl, rfl, fun x => by
    have := Real.pi_pos
    simp only [trussWith]; field_simp⟩

/-- No formula in the struts and the field gives the strength of gravity. -/
theorem no_formula_for_gravity :
    ¬ ∃ f : (V → V → ℝ) → (V → ℝ) → ℝ, ∀ T : QTSTruss V, T.G = f T.w T.φ := by
  rintro ⟨f, hf⟩
  have a := hf (trussWith 1 one_pos (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => le_rfl) fun _ => 0)
  have b := hf (trussWith 2 two_pos (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => le_rfl) fun _ => 0)
  simp only [trussWith] at a b
  linarith

/-- Any ratio r of squared masses occurs among two particles that both obey the wave rule in every
    direction. -/
theorem any_mass_ratio {ι : Type*} [Fintype ι] (lam r : ℝ) (hl : 0 ≤ lam)
    (stable : lam * Fintype.card ι < 1) (hr : 0 < r) :
    ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₂ = r * m₁ ∧ ∀ m ∈ ({m₁, m₂} : Set ℝ), ∀ θ : ι → ℝ,
      Real.sin (tickPhase lam m θ / 2) ^ 2 = m / 2 + lam * ∑ i, Real.sin (θ i / 2) ^ 2 := by
  set D := 1 - lam * Fintype.card ι with hD
  have D0 : 0 < D := by linarith
  have b : 0 < D / (1 + r) := by positivity
  have s : D / (1 + r) + r * (D / (1 + r)) = D := by field_simp
  have b2 : 0 < r * (D / (1 + r)) := by positivity
  refine ⟨D / (1 + r), r * (D / (1 + r)), b, rfl, ?_⟩
  rintro m (rfl | rfl) θ
  · exact tickPhase_rule lam _ hl b.le (by linarith) θ
  · exact tickPhase_rule lam _ hl b2.le (by linarith) θ

omit [DecidableEq V] in
/-- A constant energy Λ added to empty space does not change which field is at rest. -/
theorem vacuum_energy_unfelt (w : V → V → ℝ) (m Λ : ℝ) (b φ : V → ℝ) :
    (∀ ψ, fieldEnergy w m b φ + Λ ≤ fieldEnergy w m b ψ + Λ) ↔
      ∀ ψ, fieldEnergy w m b φ ≤ fieldEnergy w m b ψ := by
  simp only [add_le_add_iff_right]

/-- Nor does it change how fields move: the action is stationary for the same histories. -/
theorem vacuum_energy_unfelt_motion (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (m Λ : ℝ)
    (b p q r : V → ℝ) :
    (∀ η : V → ℝ, HasDerivAt
      (fun t : ℝ => tickAction w m b p r (fun x => q x + t * η x) - Λ) 0 0) ↔
      ∀ x, r x = 2 * q x - p x + lap w q x - m * q x - b x := by
  rw [← stationary_iff_tick w hs m b p q r]
  exact forall_congr' fun η => ⟨fun h => by simpa using h.add_const Λ, fun h => h.sub_const Λ⟩

/-- The one link QTS does give: strut area is the Planck area iff G = a²c³/ħ. -/
theorem gravity_from_strut (K : Consts) (a : ℝ) : a ^ 2 = lp2 K ↔ K.G = a ^ 2 * K.c ^ 3 / K.ħ := by
  have h1 := K.ħ_pos
  have h2 := K.c_pos
  unfold lp2
  constructor
  · intro h; rw [h]; field_simp
  · intro h; rw [h]; field_simp

end FreeConstants

/-! ## §71 Can observation show that space is a truss?

**It can refute any given strut length.** Light on a truss of spacing a runs measurably slow in every
direction with χ > 0 (`lag_is_visible`). A measurement that finds light on time to within δ therefore
bounds the spacing (`lag_bounds_spacing`).

**It cannot refute every strut length.** For any finite range of energies and any precision there
are struts short enough to pass (`short_struts_pass`).

**Nor can finding no lag confirm the truss**, since smooth space predicts the same. What would count as
evidence is a lag with the pattern χ = Σ nᵢ⁴ − λ over the sky. So QTS becomes testable only once it
commits to a strut length; the Planck length is that commitment. -/

section Testability

theorem lag_is_visible (lam a k : ℝ) (n : Fin 3 → ℝ) (hl : 0 < lam) (stable : lam ≤ 1 / 3)
    (ha : 0 < a) (hn : ∑ i, n i ^ 2 = 1) (long : (k * a) ^ 2 ≤ 5 / 4 * lagFactor lam n) :
    k ^ 2 * (lagFactor lam n * (k * a) ^ 2 / 24) ≤ k ^ 2 - lightEnergy lam a k n ^ 2 := by
  have h := (abs_le.mp (energy_lag lam a k n hl stable ha hn)).2
  have x0 := sq_nonneg (k * a)
  have : k ^ 2 * (k * a) ^ 4 / 30 ≤ k ^ 2 * (lagFactor lam n * (k * a) ^ 2 / 24) := by
    have : (k * a) ^ 2 * (k * a) ^ 2 ≤ 5 / 4 * lagFactor lam n * (k * a) ^ 2 :=
      mul_le_mul_of_nonneg_right long x0
    have := mul_le_mul_of_nonneg_left this (sq_nonneg k)
    nlinarith
  linarith

/-- Light found on time to within δ bounds the strut length. -/
theorem lag_bounds_spacing (lam a k δ : ℝ) (n : Fin 3 → ℝ) (hl : 0 < lam) (stable : lam ≤ 1 / 3)
    (ha : 0 < a) (hk : 0 < k) (hn : ∑ i, n i ^ 2 = 1)
    (long : (k * a) ^ 2 ≤ 5 / 4 * lagFactor lam n)
    (onTime : k ^ 2 - lightEnergy lam a k n ^ 2 ≤ δ * k ^ 2) :
    lagFactor lam n * (k * a) ^ 2 ≤ 24 * δ := by
  have h := (lag_is_visible lam a k n hl stable ha hn long).trans onTime
  have k2 : 0 < k ^ 2 := by positivity
  have : lagFactor lam n * (k * a) ^ 2 / 24 ≤ δ :=
    le_of_mul_le_mul_left (by linarith) k2
  linarith

/-- However far and however finely light is measured, short enough struts pass. -/
theorem short_struts_pass (lam K ε : ℝ) (hl : 0 < lam) (stable : lam ≤ 1 / 3) (hε : 0 < ε) :
    ∃ a₀ > 0, ∀ a, 0 < a → a ≤ a₀ → ∀ k, |k| ≤ K → ∀ n : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 →
      |lightEnergy lam a k n ^ 2 - k ^ 2| ≤ ε := by
  set M := 1 + K ^ 2 with hM
  have M1 : 1 ≤ M := by nlinarith [sq_nonneg K]
  refine ⟨min 1 ε / M, by positivity, fun a ha ha0 k hk n hn => ?_⟩
  have kM : k ^ 2 ≤ M := by nlinarith [sq_abs k, abs_nonneg k]
  have aM : a * M ≤ min 1 ε := by rwa [le_div_iff₀ (by positivity)] at ha0
  have a1 : a * M ≤ 1 := aM.trans (min_le_left _ _)
  have a2 : a * M ≤ ε := aM.trans (min_le_right _ _)
  have h := energy_lag lam a k n hl stable ha hn
  have χ0 : 0 ≤ lagFactor lam n := lagFactor_nonneg lam (by simp; linarith) n hn
  have χ1 : lagFactor lam n ≤ 1 := by
    have n1 : ∀ i, n i ^ 2 ≤ 1 := fun i => by
      rw [← hn]; exact Finset.single_le_sum (f := fun i => n i ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have q1 : ∑ i, n i ^ 4 ≤ 1 := by
      rw [← hn]; exact Finset.sum_le_sum fun i _ => by nlinarith [n1 i, sq_nonneg (n i)]
    unfold lagFactor; linarith
  set x := k ^ 2 * (k * a) ^ 2 with hx
  have x0 : 0 ≤ x := by positivity
  have xb : x ≤ (a * M) ^ 2 := by
    have : x = a ^ 2 * (k ^ 2 * k ^ 2) := by rw [hx]; ring
    rw [this, mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg k]) (sq_nonneg a)
  have xε : x ≤ ε := by nlinarith [mul_pos ha (by linarith : 0 < M)]
  have y1 : (k * a) ^ 2 ≤ 1 := by
    have : (k * a) ^ 2 ≤ (a * M) ^ 2 := by
      rw [mul_pow, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg a)
    nlinarith [mul_pos ha (by linarith : 0 < M)]
  have e4 : k ^ 2 * (k * a) ^ 4 = x * (k * a) ^ 2 := by rw [hx]; ring
  have z1 : x * (k * a) ^ 2 ≤ x := by nlinarith
  have z2 : lagFactor lam n * x ≤ x := by nlinarith
  have z3 : 0 ≤ lagFactor lam n * x := by positivity
  rw [e4] at h
  rw [abs_le] at h ⊢
  have t : k ^ 2 * (1 - lagFactor lam n * (k * a) ^ 2 / 12) = k ^ 2 - lagFactor lam n * x / 12 := by
    rw [hx]; ring
  rw [t] at h
  constructor <;> linarith [h.1, h.2]

end Testability

/-! ## §72 Can a classical truss explain entanglement?

No. Take any truss whose nodes hold ordinary, definite states and change by a local rule. Alice sets
a switch at node u and reads node x; Bob sets v and reads y. If Bob's switch is more than n links
from Alice's reading and Alice's from Bob's, then after n ticks the Bell–CHSH number is at most 2
(`classical_truss_bell`). Quantum theory reaches 2√2 (`chsh_quantum`, §53), and experiments with
distant detectors exceed 2.

So at least one assumption fails (`bell_escape`). Either a short path of links joins each side's
switch to the other's reading, or nodes do not hold definite states: the truss is quantum, as in §25
and §44. QTS takes the second way. The first is the literal reading of "entangled struts are
bridges", but a usable link would also let Alice signal to Bob, which quantum theory forbids.

Also assumed: the switch settings are independent of the truss's starting state. -/

section BellTest
variable {V α Λ : Type*} [DecidableEq V] [Fintype Λ]

/-- Reading x after n ticks, when switches u and v were set to a and b. -/
def reading (F : (V → α) → V → α) (n : ℕ) (s : V → α) (u v x : V) (a b : α) : α :=
  F^[n] (Function.update (Function.update s u a) v b) x

/-- A switch more than n links away cannot affect the reading. -/
theorem far_switch (link : V → V → Prop) (F : (V → α) → V → α) (hF : IsLocal link F) (n : ℕ)
    (s : V → α) (u v x : V) (far : ¬ Within link n x v) (a b b' : α) :
    reading F n s u v x a b = reading F n s u v x a b' := by
  refine speed_limit link F hF n _ _ x fun y hy => ?_
  have : y ≠ v := fun e => far (e ▸ hy)
  simp [Function.update_of_ne this]

theorem far_switch' (link : V → V → Prop) (F : (V → α) → V → α) (hF : IsLocal link F) (n : ℕ)
    (s : V → α) (u v y : V) (far : ¬ Within link n y u) (a a' b : α) :
    reading F n s u v y a b = reading F n s u v y a' b := by
  refine speed_limit link F hF n _ _ y fun z hz => ?_
  have : z ≠ u := fun e => far (e ▸ hz)
  by_cases hv : z = v
  · subst hv; simp
  · simp [Function.update_of_ne hv, Function.update_of_ne this]

/-- The Bell–CHSH number of a truss: starting state s l has probability p l; f and g turn a node's
    state into an answer ±1. -/
noncomputable def chshTruss (F : (V → α) → V → α) (n : ℕ) (p : Λ → ℝ) (s : Λ → V → α) (u v x y : V)
    (a a' b b' : α) (f g : α → ℝ) : ℝ :=
  let E := fun c d => ∑ l, p l * (f (reading F n (s l) u v x c d) * g (reading F n (s l) u v y c d))
  E a b + E a b' + E a' b - E a' b'

/-- Local rules and definite states keep the Bell–CHSH number at or below 2. -/
theorem classical_truss_bell (link : V → V → Prop) (F : (V → α) → V → α) (hF : IsLocal link F)
    (n : ℕ) (p : Λ → ℝ) (hp : ∀ l, 0 ≤ p l) (h1 : ∑ l, p l = 1) (s : Λ → V → α) (u v x y : V)
    (a a' b b' : α) (f g : α → ℝ) (hf : ∀ c, f c = 1 ∨ f c = -1) (hg : ∀ c, g c = 1 ∨ g c = -1)
    (farB : ¬ Within link n x v) (farA : ¬ Within link n y u) :
    |chshTruss F n p s u v x y a a' b b' f g| ≤ 2 := by
  have h := chsh_classical p (fun l => f (reading F n (s l) u v x a b))
    (fun l => f (reading F n (s l) u v x a' b)) (fun l => g (reading F n (s l) u v y a b))
    (fun l => g (reading F n (s l) u v y a b')) hp h1 (fun _ => hf _) (fun _ => hf _)
    (fun _ => hg _) (fun _ => hg _)
  refine le_of_eq_of_le (congrArg _ ?_) h
  unfold chshTruss
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [far_switch link F hF n (s l) u v x farB a b' b, far_switch link F hF n (s l) u v x farB a' b' b,
    far_switch' link F hF n (s l) u v y farA a' a b, far_switch' link F hF n (s l) u v y farA a' a b']
  ring

/-- If a truss of definite states with local rules beats 2, some switch is within reach. -/
theorem bell_escape (link : V → V → Prop) (F : (V → α) → V → α) (hF : IsLocal link F)
    (n : ℕ) (p : Λ → ℝ) (hp : ∀ l, 0 ≤ p l) (h1 : ∑ l, p l = 1) (s : Λ → V → α) (u v x y : V)
    (a a' b b' : α) (f g : α → ℝ) (hf : ∀ c, f c = 1 ∨ f c = -1) (hg : ∀ c, g c = 1 ∨ g c = -1)
    (beats : 2 < |chshTruss F n p s u v x y a a' b b' f g|) :
    Within link n x v ∨ Within link n y u := by
  by_contra h
  push Not at h
  exact absurd (classical_truss_bell link F hF n p hp h1 s u v x y a a' b b' f g hf hg h.1 h.2)
    (not_le.mpr beats)

end BellTest

/-! ## §73 Does every truss slow light unevenly?

No. The direction dependence belongs to the cubic pattern, not to trusses in general. Add struts
along the face diagonals of each cube. The lag is then the same in every direction exactly when each
axis strut has twice the weight of each diagonal one (`even_lag_iff`); the cubic truss alone never
achieves it (`cubic_uneven`). With that pattern χ = 1 − λ everywhere (`even_lag`).

The lag itself stays. Stability requires λ ≤ 3/4 for this pattern, so χ ≥ 1/4 (`even_still_lags`).

So the eight spots on the sky (§66) test the cubic pattern, while the lag tests the truss idea more
widely. In the even pattern no direction escapes, so by the leading-order formula the loss of pion
production in §66 would hold over the whole sky. -/

section StrutPatterns

/-- Lag coefficient Σ w p⁴ for axis struts of weight u and face-diagonal struts of weight v. -/
def quartic (u v : ℝ) (n : Fin 3 → ℝ) : ℝ :=
  u * (n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) + v * ((n 0 + n 1) ^ 4 + (n 0 - n 1) ^ 4 + (n 0 + n 2) ^ 4
    + (n 0 - n 2) ^ 4 + (n 1 + n 2) ^ 4 + (n 1 - n 2) ^ 4)

theorem quartic_eq (u v : ℝ) (n : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1) :
    quartic u v n = 6 * v + (u - 2 * v) * (n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) := by
  rw [Fin.sum_univ_three] at hn
  have : n 2 ^ 2 = 1 - n 0 ^ 2 - n 1 ^ 2 := by linarith
  have h4 : n 2 ^ 4 = (1 - n 0 ^ 2 - n 1 ^ 2) ^ 2 := by rw [← this]; ring
  unfold quartic
  linear_combination (12 * v * (n 0 ^ 2 + n 1 ^ 2)) * this + 6 * v * h4

/-- The lag is the same in every direction iff axis struts weigh twice as much as diagonals. -/
theorem even_lag_iff (u v : ℝ) :
    (∀ n m : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 → ∑ i, m i ^ 2 = 1 → quartic u v n = quartic u v m) ↔
      u = 2 * v := by
  constructor
  · intro h
    have := h ![1, 0, 0] ![3 / 5, 4 / 5, 0] (by simp [Fin.sum_univ_three])
      (by simp [Fin.sum_univ_three]; norm_num)
    rw [quartic_eq _ _ _ (by simp [Fin.sum_univ_three]),
      quartic_eq _ _ _ (by simp [Fin.sum_univ_three]; norm_num)] at this
    norm_num at this
    linarith
  · intro h n m hn hm
    rw [quartic_eq u v n hn, quartic_eq u v m hm, h]; ring

/-- Axis struts alone never slow light evenly. -/
theorem cubic_uneven (u : ℝ) (hu : u ≠ 0) :
    ¬ ∀ n m : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 → ∑ i, m i ^ 2 = 1 → quartic u 0 n = quartic u 0 m := by
  rw [even_lag_iff]; simpa using hu

/-- The even pattern: three axis struts of weight 1/3 and six face diagonals of weight 1/6. -/
noncomputable def evenWeight : Fin 9 → ℝ := ![1/3, 1/3, 1/3, 1/6, 1/6, 1/6, 1/6, 1/6, 1/6]

def evenStruts (n : Fin 3 → ℝ) : Fin 9 → ℝ :=
  ![n 0, n 1, n 2, n 0 + n 1, n 0 - n 1, n 0 + n 2, n 0 - n 2, n 1 + n 2, n 1 - n 2]

/-- Light on the even pattern has lag factor 1 − λ in every direction. -/
theorem even_lag (lam κ : ℝ) (n : Fin 3 → ℝ) (hl : 0 ≤ lam) (stable : lam ≤ 1 / 2)
    (hn : ∑ i, n i ^ 2 = 1) :
    |strutPhase lam evenWeight (fun j => κ * evenStruts n j) ^ 2
        - lam * κ ^ 2 * (1 - (1 - lam) * κ ^ 2 / 12)| ≤ lam * κ ^ 6 / 16 := by
  have hn' := hn
  rw [Fin.sum_univ_three] at hn'
  have w0 : ∀ j, 0 ≤ evenWeight j := by
    intro j; fin_cases j <;> simp [evenWeight]
  have sw : ∑ j, evenWeight j = 2 := by simp [evenWeight, Fin.sum_univ_succ]; norm_num
  have s2 : ∑ j, evenWeight j * evenStruts n j ^ 2 = 1 := by
    simp [evenWeight, evenStruts, Fin.sum_univ_succ]; linear_combination hn'
  have s4 : ∑ j, evenWeight j * evenStruts n j ^ 4 = 1 := by
    have : ∑ j, evenWeight j * evenStruts n j ^ 4 = quartic (1 / 3) (1 / 6) n := by
      simp [evenWeight, evenStruts, quartic, Fin.sum_univ_succ]; ring
    rw [this, quartic_eq _ _ n hn]; ring
  have p2 : ∀ j, evenStruts n j ^ 2 ≤ 2 := by
    have a0 := sq_nonneg (n 0); have a1 := sq_nonneg (n 1); have a2 := sq_nonneg (n 2)
    intro j; fin_cases j <;> simp [evenStruts] <;>
      nlinarith [sq_nonneg (n 0 + n 1), sq_nonneg (n 0 - n 1), sq_nonneg (n 0 + n 2),
        sq_nonneg (n 0 - n 2), sq_nonneg (n 1 + n 2), sq_nonneg (n 1 - n 2)]
  have s6 : ∑ j, evenWeight j * evenStruts n j ^ 6 ≤ 2 := by
    calc _ ≤ ∑ j, 2 * (evenWeight j * evenStruts n j ^ 4) := Finset.sum_le_sum fun j _ => by
          have : 0 ≤ evenWeight j * evenStruts n j ^ 4 := mul_nonneg (w0 j) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left (p2 j) this]
      _ = 2 := by rw [← Finset.mul_sum, s4, mul_one]
  have h := strut_lag lam κ evenWeight (evenStruts n) hl w0 (by rw [sw]; linarith) s2
  rw [s4] at h
  refine h.trans ?_
  have : (∑ j, evenWeight j * evenStruts n j ^ 6) / 360 + lam * 1 / 72 + lam ^ 2 / 6 ≤ 1 / 16 := by
    nlinarith
  calc _ ≤ lam * κ ^ 6 * (1 / 16) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- Waves on the even pattern are all stable only if λ ≤ 3/4, so the lag factor 1 − λ is at least
    1/4 and light lags in every direction. -/
theorem even_still_lags (lam : ℝ)
    (stable : ∀ θ : Fin 3 → ℝ, -1 ≤ 1 - lam * ∑ j, evenWeight j * (1 - Real.cos (evenStruts θ j))) :
    1 / 4 ≤ 1 - lam := by
  have h := stable ![π, π, 0]
  have e : Real.cos (π + π) = 1 := by rw [← two_mul, Real.cos_two_pi]
  simp [evenWeight, evenStruts, Fin.sum_univ_succ, e] at h
  norm_num at h
  linarith

end StrutPatterns

/-! ## §74 Do the extra species have to appear?

For matter built axis by axis, yes. Let the matter rule along one axis be a real function f of the
phase θ per strut. On a truss f repeats every 2π, and rules with a limited reach make it continuous.
An ordinary particle is a zero of f that is crossed upwards.

* f must then vanish again within the same period: a second particle appears (`second_species`).
* With three axes there are at least eight (`eight_species`).
* No such f satisfies the truss wave rule f² = 4sin²(θ/2) (`no_exact_match`). The half-step matter
  of §59 avoids this only because 2sin(θ/2) repeats every 4π, not 2π. It lives on a truss with twice
  as many nodes, and its extra copies come from there.

**Scope.** This covers rules of the form Σ γᵢ fᵢ(θᵢ). The general theorem, for rules that mix
directions, is due to Nielsen and Ninomiya and is not proved here. Wilson's term (§19) is outside
it: it removes the copies by giving up the symmetry that keeps the particle massless. -/

section SpeciesDoubling

theorem second_species (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (cont : Continuous f)
    (per : Function.Periodic f (2 * π)) (zero : f 0 = 0) (up : HasDerivAt f c 0) :
    ∃ θ ∈ Set.Ioo 0 (2 * π), f θ = 0 := by
  have sl := hasDerivAt_iff_tendsto_slope.mp up
  have ev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < slope f 0 x := sl.eventually (lt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev
  obtain ⟨δ, δ0, hδ⟩ := ev
  set e := min (δ / 2) 1 with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 := min_le_right _ _
  have eδ : e < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have pos : 0 < f e := by
    have := hδ (y := e) (by simpa [abs_of_pos e0] using eδ) (by simpa using e0.ne')
    rw [slope_def_field, zero, sub_zero, sub_zero] at this
    exact (div_pos_iff_of_pos_right e0).mp this
  have neg : f (2 * π - e) < 0 := by
    have := hδ (y := -e) (by simpa [abs_of_pos e0] using eδ) (by simpa using e0.ne')
    rw [slope_def_field, zero, sub_zero, sub_zero] at this
    have p : f (2 * π - e) = f (-e) := by rw [← per (-e)]; congr 1; ring
    rw [p]
    rcases div_pos_iff.mp this with h | h
    · linarith [h.2]
    · exact h.1
  have pi3 := Real.pi_gt_three
  obtain ⟨θ, hθ, h0⟩ := intermediate_value_Ioo' (by linarith : e ≤ 2 * π - e) cont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f (2 * π - e)) (f e) from ⟨neg, pos⟩)
  exact ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, h0⟩

/-- Three axes: at least eight distinct zeros in one period. -/
theorem eight_species (f : Fin 3 → ℝ → ℝ) (c : Fin 3 → ℝ) (hc : ∀ i, 0 < c i)
    (cont : ∀ i, Continuous (f i)) (per : ∀ i, Function.Periodic (f i) (2 * π))
    (zero : ∀ i, f i 0 = 0) (up : ∀ i, HasDerivAt (f i) (c i) 0) :
    ∃ Z : (Fin 3 → Bool) → Fin 3 → ℝ, Function.Injective Z ∧
      ∀ b i, Z b i ∈ Set.Ico 0 (2 * π) ∧ f i (Z b i) = 0 := by
  choose θ hθ h0 using fun i => second_species (f i) (c i) (hc i) (cont i) (per i) (zero i) (up i)
  refine ⟨fun b i => if b i then θ i else 0, fun b b' h => ?_, fun b i => ?_⟩
  · funext i
    have hi := congrFun h i
    have := (hθ i).1.ne'
    cases h1 : b i <;> cases h2 : b' i <;> simp_all
  · have := Real.pi_pos
    by_cases h : b i
    · simpa [h] using ⟨⟨(hθ i).1.le, (hθ i).2⟩, h0 i⟩
    · simp [h, zero i, this]

/-- No rule that repeats every 2π matches the truss wave rule exactly. -/
theorem no_exact_match : ¬ ∃ (f : ℝ → ℝ) (c : ℝ), 0 < c ∧ Continuous f ∧
    Function.Periodic f (2 * π) ∧ HasDerivAt f c 0 ∧
      ∀ θ, f θ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
  rintro ⟨f, c, hc, cont, per, up, h⟩
  have z : f 0 = 0 := by simpa using h 0
  obtain ⟨θ, hθ, h0⟩ := second_species f c hc cont per z up
  have s : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have := h θ
  rw [h0] at this
  have : 0 < (2 * Real.sin (θ / 2)) ^ 2 := by positivity
  simp_all

end SpeciesDoubling

/-! ## §75 Waves and momentum on an uneven truss

**One odd node.** On a chain let one node be heavier by a fraction ε. A wave of phase κ per strut is
partly reflected. The exact solution is `defect_wave`, the reflected share is β²/(1 + β²) with
β = ε tan(κ/2) (`reflected_share`), at most ε²tan²(κ/2), and nothing is lost (`shares_add_up`). Long
waves barely notice, which is why space can look smooth.

**Momentum.** On a ring of struts with stiffness wⱼ, momentum changes at the rate
½ Σ (wⱼ₋₁ − wⱼ)dⱼdⱼ₋₁, where dⱼ is the stretch of strut j (`momentum_rate`). It is conserved for
every motion exactly when all struts are equal (`momentum_iff_even`): the truss form of Noether's
theorem. -/

section Defect

/-- Reflected amplitude. -/
noncomputable def reflAmp (β : ℝ) : ℂ := Complex.I * β / (1 - Complex.I * β)

/-- Wave arriving from the left, with its reflection, and the wave passed on. -/
noncomputable def defectWave (β : ℝ) (z : ℂ) (j : ℤ) : ℂ :=
  if j ≤ 0 then z ^ j + reflAmp β * z ^ (-j) else (1 + reflAmp β) * z ^ j

theorem defect_left (β : ℝ) (z : ℂ) {j : ℤ} (h : j ≤ 0) :
    defectWave β z j = z ^ j + reflAmp β * z ^ (-j) := by simp [defectWave, h]

theorem defect_right (β : ℝ) (z : ℂ) {j : ℤ} (h : ¬ j ≤ 0) :
    defectWave β z j = (1 + reflAmp β) * z ^ j := by simp only [defectWave, h, ite_false]

theorem one_sub_ne (β : ℝ) : (1 : ℂ) - Complex.I * β ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- The wave solves the chain's rule at every node, with node 0 heavier by a fraction ε. -/
theorem defect_wave (ε κ : ℝ) (hc : Real.cos (κ / 2) ≠ 0) (j : ℤ) :
    let u := defectWave (ε * Real.tan (κ / 2)) (Complex.exp (κ * Complex.I))
    u (j + 1) + u (j - 1) - 2 * u j
      = -(((2 * Real.sin (κ / 2)) ^ 2 * (1 + if j = 0 then ε else 0) : ℝ) : ℂ) * u j := by
  intro u
  set z := Complex.exp (κ * Complex.I) with hz
  have z0 : z ≠ 0 := Complex.exp_ne_zero _
  set s := Real.sin (κ / 2) with hs
  set c := Real.cos (κ / 2) with hcd
  have sc : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (κ / 2)
  have zh : z = ((c : ℂ) + s * Complex.I) ^ 2 := by
    rw [hz, hs, hcd, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have zi : z⁻¹ = ((c : ℂ) - s * Complex.I) ^ 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [zh, ← mul_pow]
    have : ((c : ℂ) + s * Complex.I) * (c - s * Complex.I) = 1 := by
      linear_combination sc - (s : ℂ) ^ 2 * Complex.I_sq
    rw [this, one_pow]
  have sum : z + z⁻¹ = 2 - 4 * (s : ℂ) ^ 2 := by
    rw [zi, zh]; linear_combination 2 * sc + 2 * (s : ℂ) ^ 2 * Complex.I_sq
  have dif : z - z⁻¹ = 4 * s * c * Complex.I := by rw [zi, zh]; ring
  have wave : ∀ k : ℤ, z ^ (k + 1) + z ^ (k - 1) - 2 * z ^ k = -(4 * (s : ℂ) ^ 2) * z ^ k := by
    intro k
    rw [zpow_add_one₀ z0, zpow_sub_one₀ z0]; linear_combination z ^ k * sum
  rcases lt_trichotomy j 0 with h | h | h
  · have e : u (j + 1) = z ^ (j + 1) + reflAmp (ε * Real.tan (κ / 2)) * z ^ (-(j + 1)) :=
      defect_left _ _ (by omega)
    have e1 : u (j - 1) = z ^ (j - 1) + reflAmp (ε * Real.tan (κ / 2)) * z ^ (-(j - 1)) :=
      defect_left _ _ (by omega)
    have e2 : u j = z ^ j + reflAmp (ε * Real.tan (κ / 2)) * z ^ (-j) :=
      defect_left _ _ h.le
    rw [e, e1, e2, show (if j = 0 then ε else 0) = 0 by simp [h.ne], show -(j + 1) = -j - 1 by ring, show -(j - 1) = -j + 1 by ring]
    push_cast
    linear_combination wave j + reflAmp (ε * Real.tan (κ / 2)) * wave (-j)
  · subst h
    have e : u (0 + 1) = (1 + reflAmp (ε * Real.tan (κ / 2))) * z :=
      (defect_right _ _ (by omega)).trans (by simp [hz])
    have e1 : u (0 - 1) = z⁻¹ + reflAmp (ε * Real.tan (κ / 2)) * z :=
      (defect_left _ _ (by omega)).trans (by simp [hz])
    have e2 : u 0 = 1 + reflAmp (ε * Real.tan (κ / 2)) :=
      (defect_left _ _ le_rfl).trans (by simp)
    rw [e, e1, e2, show (if (0 : ℤ) = 0 then ε else 0) = ε by simp]
    have t : ((ε * Real.tan (κ / 2) : ℝ) : ℂ) * c = ε * s := by
      have : (c : ℂ) ≠ 0 := by exact_mod_cast hc
      rw [Real.tan_eq_sin_div_cos, ← hs, ← hcd]; push_cast; field_simp
    set β := ε * Real.tan (κ / 2)
    have nz := one_sub_ne β
    have T : (1 + reflAmp β) * (1 - Complex.I * β) = 1 := by unfold reflAmp; field_simp; ring
    have R : reflAmp β = (1 + reflAmp β) * (Complex.I * β) := by unfold reflAmp; field_simp; ring
    have zz : z = 1 - 2 * (s : ℂ) ^ 2 + 2 * s * c * Complex.I := by linear_combination (sum + dif) / 2
    have zz' : z⁻¹ = 1 - 2 * (s : ℂ) ^ 2 - 2 * s * c * Complex.I := by
      linear_combination (sum - dif) / 2
    rw [zz', zz]
    push_cast
    linear_combination (4 * (s : ℂ) * c * Complex.I) * R
      + (4 * (s : ℂ) * (1 + reflAmp β) * Complex.I ^ 2) * t
      + (4 * (ε : ℂ) * (s : ℂ) ^ 2 * (1 + reflAmp β)) * Complex.I_sq
  · have e : u (j + 1) = (1 + reflAmp (ε * Real.tan (κ / 2))) * z ^ (j + 1) :=
      defect_right _ _ (by omega)
    have e2 : u j = (1 + reflAmp (ε * Real.tan (κ / 2))) * z ^ j :=
      defect_right _ _ (by omega)
    have e1 : u (j - 1) = (1 + reflAmp (ε * Real.tan (κ / 2))) * z ^ (j - 1) := by
      rcases (show j = 1 ∨ 1 < j by omega) with h1 | h1
      · subst h1; simp [u, defectWave]
      · exact defect_right _ _ (by omega)
    rw [e, e1, e2, show (if j = 0 then ε else 0) = 0 by simp [h.ne']]
    push_cast
    linear_combination (1 + reflAmp (ε * Real.tan (κ / 2))) * wave j

/-- Share of the energy reflected by the odd node. -/
theorem reflected_share (β : ℝ) : Complex.normSq (reflAmp β) = β ^ 2 / (1 + β ^ 2) := by
  unfold reflAmp
  rw [map_div₀, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

theorem reflected_small (ε κ : ℝ) :
    Complex.normSq (reflAmp (ε * Real.tan (κ / 2))) ≤ ε ^ 2 * Real.tan (κ / 2) ^ 2 := by
  rw [reflected_share, ← mul_pow, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((ε * Real.tan (κ / 2)) ^ 2), sq_nonneg (ε * Real.tan (κ / 2))]

/-- Reflected and passed shares add up to one. -/
theorem shares_add_up (β : ℝ) : Complex.normSq (reflAmp β) + Complex.normSq (1 + reflAmp β) = 1 := by
  have e : 1 + reflAmp β = 1 / (1 - Complex.I * β) := by
    have := one_sub_ne β
    unfold reflAmp; field_simp; ring
  rw [reflected_share, e, map_div₀, Complex.normSq_apply, Complex.normSq_apply]
  simp
  field_simp
  ring

end Defect

section Momentum
variable {N : ℕ} [NeZero N]

/-- Acceleration of node j on a ring whose strut j joins j to j + 1 with stiffness w j. -/
def ringForce (w q : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  w j * (q (j + 1) - q j) - w (j - 1) * (q j - q (j - 1))

/-- Momentum carried by the field along the ring. -/
noncomputable def ringMomentum (q v : ZMod N → ℝ) : ℝ := -∑ j, v j * ((q (j + 1) - q (j - 1)) / 2)

theorem ring_shift (f : ZMod N → ℝ) : ∑ j, f (j - 1) = ∑ j, f j :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) f

/-- The rate at which uneven struts change the momentum. -/
noncomputable def unevenPush (w q : ZMod N → ℝ) : ℝ :=
  ∑ j, (w (j - 1) - w j) * (q (j + 1) - q j) * (q j - q (j - 1)) / 2

theorem momentum_rate (w : ZMod N → ℝ) (q v : ℝ → ZMod N → ℝ) (t : ℝ)
    (hq : ∀ j, HasDerivAt (fun s => q s j) (v t j) t)
    (hv : ∀ j, HasDerivAt (fun s => v s j) (ringForce w (q t) j) t) :
    HasDerivAt (fun s => ringMomentum (q s) (v s)) (unevenPush w (q t)) t := by
  have h : HasDerivAt (fun s => ringMomentum (q s) (v s))
      (-∑ j, (ringForce w (q t) j * ((q t (j + 1) - q t (j - 1)) / 2)
        + v t j * ((v t (j + 1) - v t (j - 1)) / 2))) t := by
    unfold ringMomentum
    exact (HasDerivAt.fun_sum fun j _ =>
      (hv j).mul (((hq (j + 1)).sub (hq (j - 1))).div_const 2)).neg
  refine h.congr_deriv ?_
  have k1 : ∑ j, v t j * v t (j + 1) = ∑ j, v t j * v t (j - 1) := by
    rw [← ring_shift fun j => v t j * v t (j + 1)]
    exact Finset.sum_congr rfl fun j _ => by rw [sub_add_cancel]; ring
  have k2 : ∑ j, w (j - 1) * (q t j - q t (j - 1)) ^ 2 = ∑ j, w j * (q t (j + 1) - q t j) ^ 2 := by
    rw [← ring_shift fun j => w j * (q t (j + 1) - q t j) ^ 2]
    exact Finset.sum_congr rfl fun j _ => by rw [sub_add_cancel]
  have e : ∀ j, ringForce w (q t) j * ((q t (j + 1) - q t (j - 1)) / 2)
        + v t j * ((v t (j + 1) - v t (j - 1)) / 2)
      = (w j * (q t (j + 1) - q t j) ^ 2 - w (j - 1) * (q t j - q t (j - 1)) ^ 2) / 2
        - (w (j - 1) - w j) * (q t (j + 1) - q t j) * (q t j - q t (j - 1)) / 2
        + (v t j * v t (j + 1) - v t j * v t (j - 1)) / 2 := fun j => by
    unfold ringForce; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, k1, k2]
  unfold unevenPush
  rw [← Finset.sum_div]; ring

/-- Momentum is conserved for every shape of the field exactly when all struts are equal. -/
theorem momentum_iff_even (hN : 3 ≤ N) (w : ZMod N → ℝ) :
    (∀ q, unevenPush w q = 0) ↔ ∀ j, w j = w (j - 1) := by
  constructor
  · intro h m
    have : Fact (1 < N) := ⟨by omega⟩
    have one0 : (1 : ZMod N) ≠ 0 := one_ne_zero
    have two0 : (1 : ZMod N) + 1 ≠ 0 := by
      intro e
      have : ((2 : ℕ) : ZMod N) = 0 := by push_cast; rw [← e]; norm_num
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd two_pos this) (by omega)
    have hq := h (fun j => if j = m then 1 else 0)
    unfold unevenPush at hq
    rw [Finset.sum_eq_single m] at hq
    · have a : m + 1 ≠ m := by simp
      have b : m - 1 ≠ m := by simp
      simp only [a, b, ite_false, ite_true] at hq
      linarith
    · intro j _ hj
      by_cases h1 : j + 1 = m
      · have : j - 1 ≠ m := by
          intro e
          apply two0
          have : j + 1 = j - 1 := h1.trans e.symm
          linear_combination this
        simp [hj, this]
      · simp [hj, h1]
    · simp
  · intro h q
    unfold unevenPush
    exact Finset.sum_eq_zero fun j _ => by rw [h j]; ring

end Momentum

/-! ## §76 The everyday-effects problem

Real struts are never at rest: quantum theory gives each a zero-point stretch. If strut energy is not
exactly quadratic, say d²/2 + g·d⁴/4, that jitter stiffens the strut and raises the speed of the
waves on it.

* On a chain the mean square stretch is 2/π in strut units, **whatever the strut length**
  (`jitter_any_spacing`). Shorter struts do not make the effect smaller. That is the heart of the
  objection by Collins and others.
* In the simplest (mean-field) estimate the squared speed becomes 1 + 6g/π (`speedSq`).
* Two kinds of wave whose speeds agree to within δ must have g equal to within πδ/6 (`tuning`). For
  δ = 10⁻¹⁵ the couplings must match to about 5 parts in 10¹⁶.

So the objection stands, in a sharper form: QTS needs a reason for all matter and light to share the
same coupling, such as a symmetry. Nothing in the truss provides one yet.

**Assumed:** one dimension, smooth time, and the mean-field rule stiffness = 1 + 3g⟨d²⟩. -/

section EverydayEffects

/-- Mean square zero-point stretch of a strut of length a (ħ = c = 1, in strut units): each wave of
    frequency ω adds ω/2, with ω = 2 sin(ka/2), averaged over one period of k. -/
noncomputable def jitter (a : ℝ) : ℝ := a / (2 * π) * ∫ k in (0 : ℝ)..(2 * π / a), Real.sin (k * a / 2)

/-- The jitter is 2/π for every strut length. -/
theorem jitter_any_spacing (a : ℝ) (ha : 0 < a) : jitter a = 2 / π := by
  have pi0 := Real.pi_pos
  have h : ∫ k in (0 : ℝ)..(2 * π / a), Real.sin (k * a / 2) = 4 / a := by
    have e : (fun k : ℝ => Real.sin (k * a / 2)) = fun k => Real.sin (k * (a / 2)) := by
      funext k; congr 1; ring
    rw [e, intervalIntegral.integral_comp_mul_right (fun x => Real.sin x) (by positivity),
      integral_sin, show 2 * π / a * (a / 2) = π by field_simp]
    simp; field_simp; norm_num
  unfold jitter
  rw [h]; field_simp; norm_num

/-- Squared wave speed when struts have a quartic term g, in the mean-field estimate. -/
noncomputable def speedSq (a g : ℝ) : ℝ := 1 + 3 * g * jitter a

/-- Equal speeds to within δ force equal couplings to within πδ/6, at any strut length. -/
theorem tuning (a g₁ g₂ δ : ℝ) (ha : 0 < a) (h : |speedSq a g₁ - speedSq a g₂| ≤ δ) :
    |g₁ - g₂| ≤ π * δ / 6 := by
  have pi0 := Real.pi_pos
  have e : speedSq a g₁ - speedSq a g₂ = 6 / π * (g₁ - g₂) := by
    unfold speedSq; rw [jitter_any_spacing a ha]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity)] at h
  rw [le_div_iff₀ (by norm_num)]
  have := mul_le_mul_of_nonneg_left h pi0.le
  have e2 : π * (6 / π * |g₁ - g₂|) = |g₁ - g₂| * 6 := by field_simp
  linarith

end EverydayEffects

/-! ## §77 Why a tensor?

§69 assumed that small changes of strut lengths form a symmetric tensor field. Here that is derived
for a **braced** truss. Take a cell with a corner, struts along n directions from it, and a brace
between the ends of every two: a triangle, a tetrahedron, or in spacetime a 4-simplex with ten
struts. Any small changes of the squared lengths are given by exactly one symmetric tensor h, as
h(v, v) for the strut v (`lengths_fix_tensor`). Lengths and tensor are the same information.

Braces are needed. With axis struts alone a cell can shear without any strut changing length
(`unbraced_shears`), so a plain cubic truss cannot carry gravity as a tensor. QTS needs diagonals, as
in the even pattern of §73.

**What is assumed instead.** The truss is braced, and each cell is flat inside, as in Regge's
geometry (§2). -/

section LengthsToTensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Change of squared length of strut v under the tensor h. -/
def stretch (h : ι → ι → ℝ) (v : ι → ℝ) : ℝ := ∑ i, ∑ j, h i j * v i * v j

/-- Strut from the corner along direction i. -/
def axisStrut (i : ι) : ι → ℝ := Pi.single i 1

theorem stretch_axis (h : ι → ι → ℝ) (i : ι) : stretch h (axisStrut i) = h i i := by
  simp [stretch, axisStrut, Pi.single_apply]

theorem stretch_brace (h : ι → ι → ℝ) (i j : ι) :
    stretch h (axisStrut i - axisStrut j) = h i i + h j j - h i j - h j i := by
  simp [stretch, axisStrut, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Any changes s of the corner struts and d of the braces come from exactly one symmetric tensor. -/
theorem lengths_fix_tensor (s : ι → ℝ) (d : ι → ι → ℝ) (hd : ∀ i j, d i j = d j i) :
    ∃! h : ι → ι → ℝ, (∀ i j, h i j = h j i) ∧ (∀ i, stretch h (axisStrut i) = s i) ∧
      ∀ i j, i ≠ j → stretch h (axisStrut i - axisStrut j) = d i j := by
  refine ⟨fun i j => if i = j then s i else (s i + s j - d i j) / 2, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    by_cases h : i = j
    · simp [h]
    · simp only [h, Ne.symm h, ite_false, hd j i]; ring
  · intro i; simp [stretch_axis]
  · intro i j h
    rw [stretch_brace]
    simp only [h, Ne.symm h, ite_false, ite_true, hd j i]; ring
  · rintro h ⟨sym, ax, br⟩
    funext i j
    by_cases e : i = j
    · subst e; simpa [stretch_axis] using ax i
    · have := br i j e
      rw [stretch_brace, ← stretch_axis h i, ← stretch_axis h j, ax, ax, sym j i] at this
      simp only [e, ite_false]; linarith

/-- Without braces a cell can shear while every strut keeps its length. -/
theorem unbraced_shears (i j : ι) (hij : i ≠ j) :
    ∃ h : ι → ι → ℝ, (∀ a b, h a b = h b a) ∧ h ≠ 0 ∧ ∀ a, stretch h (axisStrut a) = 0 := by
  refine ⟨fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0, ?_, ?_, ?_⟩
  · intro a b; simp only [and_comm, or_comm]
  · intro h; have := congrFun (congrFun h i) j; simp at this
  · intro a
    rw [stretch_axis, ite_eq_right]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hij (h1.symm.trans h2)
    · exact hij (h2.symm.trans h1)

end LengthsToTensor

/-! ## §78 Why does relabelling change nothing?

§69 assumed it. Here it is traced to two deeper statements, either of which is enough.

**Route 1: energy lives in misfit.** Moving the nodes of a flat truss changes strut lengths by
exactly the relabelling pattern pᵢξⱼ + pⱼξᵢ (`moving_nodes`). The members still fit together flat, so
the misfit, which is the curvature, is zero (`moving_nodes_no_misfit`). The converse holds too: no
misfit means the nodes were only moved (`no_misfit_is_moving`). So a rule ignores relabelling
exactly when it responds to misfit alone (`blind_iff_misfit`). That is QTS's own picture of
curvature (§2): strain that members cannot close flat.

**Route 2: matter is conserved.** If the field always demands a conserved source, two of the five
numbers of §69 follow directly (`conserved_forces`). For a rule that comes from an energy,
conservation and relabelling are the same statement (`blind_iff_conserved`).

So of the three statements "relabelling is not felt", "matter is conserved" and "the rule comes from
an energy", any two give Einstein's linear equations (`einstein_from_conservation`,
`einstein_from_energy_conservation`, and §69).

Relabelling also forbids a leak of the kind in §63, so gravity has no limit to its range
(`gravity_unlimited_range`).

**What is assumed instead.** Struts store no energy when they merely change length along with moved
nodes. Ordinary springs do, so the gravity of QTS is not springs: its energy sits where members do
not fit, as in Regge's geometry. -/

section WhyRelabelling
variable {ι : Type*} [Fintype ι]

/-- A strut e from x to x + e, when the node at y is displaced by t·ζ·(p·y): the first change of its
    squared length is the relabelling pattern applied to e. -/
theorem moving_nodes (p ζ x e : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, (e i + t * (ζ i * ∑ j, p j * (x j + e j)
        - ζ i * ∑ j, p j * x j)) ^ 2)
      (stretch (fun i j => p i * ζ j + p j * ζ i) e) 0 := by
  have h : HasDerivAt (fun t : ℝ => ∑ i, (e i + t * (ζ i * ∑ j, p j * (x j + e j)
      - ζ i * ∑ j, p j * x j)) ^ 2) (∑ i, 2 * e i * (ζ i * ∑ j, p j * e j)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (ζ i * ∑ j, p j * (x j + e j)
      - ζ i * ∑ j, p j * x j)).const_add (e i)).pow 2
    refine this.congr_deriv ?_
    simp [mul_add, Finset.sum_add_distrib]
  refine h.congr_deriv ?_
  have e1 : ∑ i, ∑ j, p i * ζ j * e i * e j = ∑ i, ∑ j, p j * ζ i * e i * e j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [stretch, add_mul, Finset.sum_add_distrib, e1, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring

/-- Misfit of a wave of strut-length changes: the linear Riemann curvature. -/
def misfit (p : ι → ℝ) (h : ι → ι → ℝ) (i j k l : ι) : ℝ :=
  p i * p l * h j k + p j * p k * h i l - p i * p k * h j l - p j * p l * h i k

omit [Fintype ι] in
theorem moving_nodes_no_misfit (p ξ : ι → ℝ) (i j k l : ι) :
    misfit p (fun i j => p i * ξ j + p j * ξ i) i j k l = 0 := by
  unfold misfit; ring

omit [Fintype ι] in
/-- No misfit means the nodes were only moved. -/
theorem no_misfit_is_moving (p : ι → ℝ) (hp : p ≠ 0) (h : ι → ι → ℝ) (sym : ∀ i j, h i j = h j i)
    (flat : ∀ i j k l, misfit p h i j k l = 0) :
    ∃ ξ : ι → ℝ, h = fun i j => p i * ξ j + p j * ξ i := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hp
  simp only [Pi.zero_apply] at hm
  refine ⟨fun j => (h j m - p j * h m m / (2 * p m)) / p m, ?_⟩
  funext i j
  have f := flat i m m j
  unfold misfit at f
  rw [sym m j] at f
  field_simp
  linear_combination 2 * f

omit [Fintype ι] in
/-- A linear rule ignores relabelling exactly when it responds to misfit alone. -/
theorem blind_iff_misfit {W : Type*} [AddCommGroup W] [Module ℝ W] (p : ι → ℝ) (hp : p ≠ 0)
    (K : (ι → ι → ℝ) →ₗ[ℝ] W) :
    (∀ ξ : ι → ℝ, K (fun i j => p i * ξ j + p j * ξ i) = 0) ↔
      ∀ h h' : ι → ι → ℝ, (∀ i j, h i j = h j i) → (∀ i j, h' i j = h' j i) →
        misfit p h = misfit p h' → K h = K h' := by
  constructor
  · intro H h h' s s' e
    obtain ⟨ξ, hξ⟩ := no_misfit_is_moving p hp (h - h')
      (fun i j => by simp [s i j, s' i j]) (fun i j k l => by
        have := congrFun (congrFun (congrFun (congrFun e i) j) k) l
        unfold misfit at this ⊢
        simp only [Pi.sub_apply]; linarith)
    have := H ξ
    rw [← hξ, map_sub] at this
    exact sub_eq_zero.mp this
  · intro H ξ
    rw [← map_zero K]
    refine H _ _ (fun i j => by ring) (fun _ _ => rfl) ?_
    funext i j k l
    rw [moving_nodes_no_misfit]; simp [misfit]

end WhyRelabelling

section Conservation

/-- A rule whose left side never has a divergence, so that only conserved matter can be its
    source. -/
def Rule.Conserves (r : Rule) : Prop :=
  ∀ p h, (∀ i j, h i j = h j i) → ∀ j, mdiv p (r.op p h) j = 0

def Rule.Blind (r : Rule) : Prop := ∀ p ξ i j, r.op p (relabel p ξ) i j = 0

/-- Divergence of any rule's left side. -/
theorem rule_div (r : Rule) (p : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (sym : ∀ i j, h i j = h j i)
    (j : Fin 4) : mdiv p (r.op p h) j = (r.a + r.b) * mdot p p * mdiv p h j
      + (r.b + r.c) * mdot p (mdiv p h) * p j + (r.d + r.e) * mdot p p * mtrace h * p j := by
  have s1 := sym 0 1; have s2 := sym 0 2; have s3 := sym 0 3
  have s4 := sym 1 2; have s5 := sym 1 3; have s6 := sym 2 3
  fin_cases j <;>
    simp [mdiv, Rule.op, mdot, mtrace, eta, sgn, Fin.sum_univ_four, s1, s2, s3, s4, s5, s6] <;> ring

theorem conserved_forces (r : Rule) (h : r.Conserves) :
    r.b = -r.a ∧ r.c = r.a ∧ r.e = -r.d := by
  have h1 := h ![0, 1, 0, 0] (fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0)
    (fun i j => by simp only [and_comm, or_comm]) 2
  have h2 := h ![0, 1, 0, 0] (fun i j => if i = 2 ∧ j = 2 then 1 else 0)
    (fun i j => by simp only [and_comm]) 1
  have h3 := h ![0, 1, 0, 0] (fun i j => if i = 1 ∧ j = 1 then 1 else 0)
    (fun i j => by simp only [and_comm]) 1
  simp [mdiv, Rule.op, mdot, mtrace, eta, sgn, Fin.sum_univ_four] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Relabelling and conserved matter give Einstein's linear equations, with no energy assumed. -/
theorem einstein_from_conservation (r : Rule) (hb : r.Blind) (hc : r.Conserves) (p f i j) :
    r.op p f i j = 2 * r.a * einstein.op p f i j := by
  obtain ⟨b, d, e⟩ := relabelling_forces r hb
  obtain ⟨-, c, -⟩ := conserved_forces r hc
  simp only [Rule.op, einstein, b, c, d, e]; ring

/-- An energy and conserved matter give them too, with no relabelling assumed. -/
theorem einstein_from_energy_conservation (r : Rule) (hc : r.Conserves)
    (s : ∀ p f g, (∀ i j, f i j = f j i) → (∀ i j, g i j = g j i) →
      pair f (r.op p g) = pair g (r.op p f)) (p f i j) :
    r.op p f i j = 2 * r.a * einstein.op p f i j := by
  obtain ⟨b, c, e⟩ := conserved_forces r hc
  have d := energy_symmetric r s
  simp only [Rule.op, einstein, b, e, ← d, c]; ring

/-- For a rule from an energy (c = d), ignoring relabelling and conserving matter are the same. -/
theorem blind_iff_conserved (r : Rule) (hcd : r.c = r.d) : r.Blind ↔ r.Conserves := by
  constructor
  · intro h p f sym j
    obtain ⟨b, d, e⟩ := relabelling_forces r h
    rw [rule_div r p f sym, b, e, hcd, d]; ring
  · intro h p ξ i j
    obtain ⟨b, c, e⟩ := conserved_forces r h
    have : r.op p (relabel p ξ) i j = 2 * r.a * einstein.op p (relabel p ξ) i j := by
      simp only [Rule.op, einstein, b, e, ← hcd, c]; ring
    rw [this, einstein_relabel, mul_zero]

/-- A leak of the field (terms without differences) would be felt under relabelling, so gravity has
    none, and its range has no limit. -/
theorem gravity_unlimited_range (r : Rule) (m₁ m₂ : ℝ)
    (h : ∀ p ξ i j, r.op p (relabel p ξ) i j + m₁ * relabel p ξ i j
      + m₂ * eta i j * mtrace (relabel p ξ) = 0) : m₁ = 0 ∧ m₂ = 0 := by
  have a1 := h ![0, 1, 0, 0] ![0, 0, 1, 0] 1 2
  have a2 := h ![0, 2, 0, 0] ![0, 0, 1, 0] 1 2
  have b1 := h ![0, 1, 0, 0] ![0, 1, 0, 0] 2 2
  have b2 := h ![0, 2, 0, 0] ![0, 1, 0, 0] 2 2
  simp [Rule.op, relabel, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four] at a1 a2 b1 b2
  constructor <;> linarith

end Conservation

/-! ## §79 Why does the rule come from an energy?

§69 assumed it. Here it follows from a plainer fact: **you cannot get free work by pushing struts
round a closed cycle.** For forces that grow in proportion to the displacement, the work done round
any triangle of changes is zero exactly when the response is symmetric (`no_free_work_iff`).
Engineers know this as Betti's reciprocity. An energy then exists, and the work depends only on the
start and the end (`energy_exists`).

So the third assumption of §69 becomes the absence of perpetual motion (`einstein_no_free_work`).

**What is assumed instead.** The response is proportional to small changes, and a slow closed cycle
yields no net work. -/

section Values
variable {M N P : Type*} [AddCommMonoid M] [Module ℝ M] [AddCommMonoid N] [Module ℝ N]
  [AddCommGroup P] [Module ℝ P]

/-- Value of a sum, difference, multiple and zero of linear maps. Stated here so that the file does
    not depend on Mathlib's names for them, which differ between versions. -/
theorem on_add (f g : M →ₗ[ℝ] N) (x : M) : (f + g) x = f x + g x := rfl
theorem on_sub (f g : M →ₗ[ℝ] P) (x : M) : (f - g) x = f x - g x := rfl
theorem on_smul (c : ℝ) (f : M →ₗ[ℝ] N) (x : M) : (c • f) x = c • f x := rfl
theorem on_zero (x : M) : (0 : M →ₗ[ℝ] N) x = 0 := rfl

end Values

section WhyEnergy
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Work done on the truss along the straight path from u to v, when state x pushes back against the
    change w with B x w. -/
noncomputable def work (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) : ℝ :=
  ∫ t in (0 : ℝ)..1, B (u + t • (v - u)) (v - u)

theorem work_eq (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) :
    work B u v = (B u v - B u u + B v v - B v u) / 2 := by
  have e : (fun t : ℝ => B (u + t • (v - u)) (v - u))
      = fun t => B u (v - u) + t * B (v - u) (v - u) := by
    funext t; simp
  unfold work
  rw [e, intervalIntegral.integral_add (by simp) (by
    exact (continuous_id.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
  simp only [map_sub, on_sub, smul_eq_mul]
  ring

/-- Work round a triangle from rest: half the failure of reciprocity. -/
theorem work_triangle (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f g : V) :
    work B 0 f + work B f g + work B g 0 = (B f g - B g f) / 2 := by
  simp only [work_eq, map_zero, on_zero]; ring

theorem no_free_work_iff (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    (∀ u v w, work B u v + work B v w + work B w u = 0) ↔ ∀ f g, B f g = B g f := by
  constructor
  · intro h f g
    have := h 0 f g
    rw [work_triangle] at this; linarith
  · intro h u v w
    simp only [work_eq, h v u, h w v, h u w]; ring

/-- Then an energy exists: the work depends only on where the path starts and ends. -/
theorem energy_exists (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h : ∀ u v w, work B u v + work B v w + work B w u = 0) (u v : V) :
    work B u v = B v v / 2 - B u u / 2 := by
  rw [work_eq, (no_free_work_iff B).mp h v u]; ring

end WhyEnergy

section GravityWork

/-- The push of the field g against the change f, for a rule of §69. -/
noncomputable def Rule.push (r : Rule) (p : Fin 4 → ℝ) :
    (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun g f => pair f (r.op p g))
    (fun g g' f => by
      simp only [pair, Rule.op, mdot, mdiv, mtrace, Pi.add_apply, Fin.sum_univ_four]; ring)
    (fun c g f => by
      simp only [pair, Rule.op, mdot, mdiv, mtrace, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_four]; ring)
    (fun g f f' => by simp only [pair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c g f => by
      simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

/-- Einstein's linear equations from relabelling and the absence of free work. -/
theorem einstein_no_free_work (r : Rule) (hb : r.Blind)
    (cycle : ∀ p f g, (∀ i j, f i j = f j i) → (∀ i j, g i j = g j i) →
      work (r.push p) 0 f + work (r.push p) f g + work (r.push p) g 0 = 0) (p f i j) :
    r.op p f i j = 2 * r.a * einstein.op p f i j := by
  refine einstein_forced r hb (fun p f g hf hg => ?_) p f i j
  have := cycle p f g hf hg
  rw [work_triangle] at this
  have e : ∀ x y, r.push p x y = pair y (r.op p x) := fun x y => rfl
  rw [e, e] at this; linarith

end GravityWork

/-! ## §80 Why one speed?

§69 assumed that space and time directions share one speed c, and that all directions are alike. Drop
both. Take **any** rule for a symmetric tensor with two differences, with every direction free to
behave in its own way (`TrussRule`). Ask only that it comes from an energy and ignores relabelling.

* Of its many possible numbers, ten survive, and they form one symmetric 4×4 grid g
  (`one_geometry`): a single geometry, shared by everything gravity does.
* Within space only one number survives, however the diagonals run (`space_is_even`).
* On a truss with the symmetry of a cube and no preferred direction of time, two survive
  (`cube_geometry`). So gravity has the same speed in every direction, though the truss does not
  look the same in every direction.
* If the two have opposite signs, as they must for waves to travel, the rule is Einstein's, with time
  measured in units of gravity's own speed (`einstein_from_any_rule`).

What remains is one number: is gravity's speed that of light? If gravity waves run on the truss with
the same ticks, they obey exactly the wave rule of light, with the same lag (`gravity_wave_rule`).
Their tick numbers agree exactly when their waves do (`same_waves_same_tick`). Observation says that
they agree to about 10⁻¹⁵ (GW170817).

**What is assumed instead.** Two differences only, which is the leading behaviour of long waves; cube
symmetry; no preferred direction of time; and the one measured fact that gravity and light keep
pace. -/

section OneGeometry

abbrev V4 := Fin 4 → ℝ

/-- Any rule with two differences. `Q u u' p p' v v'` is the push along the tensor u⊗u' made by the
    strain v⊗v' of a wave with momentum p = p'. Nothing is assumed about directions. -/
structure TrussRule where
  Q : V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ
  s1 : ∀ u u' p p' v v', Q u u' p p' v v' = Q u' u p p' v v'
  s2 : ∀ p p' u u' v v', Q u u' p p' v v' = Q u u' p' p v v'
  s3 : ∀ v v' u u' p p', Q u u' p p' v v' = Q u u' p p' v' v
  /-- it comes from an energy -/
  energy : ∀ u u' p p' v v', Q u u' p p' v v' = Q v v' p p' u u'
  /-- it ignores relabelling, v⊗v' = p⊗ξ + ξ⊗p -/
  blind : ∀ u u' p ξ, Q u u' p p p ξ = 0

namespace TrussRule
variable (R : TrussRule)

theorem blind3 (u u' a b c l : V4) :
    R.Q u u' a b c l + R.Q u u' b c a l + R.Q u u' c a b l = 0 := by
  have h1 := R.blind u u' (a + b + c) l
  have h2 := R.blind u u' (a + b) l
  have h3 := R.blind u u' (b + c) l
  have h4 := R.blind u u' (a + c) l
  have a1 := R.blind u u' a l
  have a2 := R.blind u u' b l
  have a3 := R.blind u u' c l
  simp only [map_add, on_add, R.s2 b a, R.s2 c a, R.s2 c b] at h1 h2 h3 h4
  rw [R.s2 c a]
  linarith

/-- The rule made alternating in each triple of vectors. -/
noncomputable def alt (x1 x2 x3 y1 y2 y3 : V4) : ℝ :=
    R.Q x1 y1 x2 y2 x3 y3 - R.Q x1 y1 x2 y3 x3 y2 - R.Q x1 y2 x2 y1 x3 y3
    + R.Q x1 y2 x2 y3 x3 y1 + R.Q x1 y3 x2 y1 x3 y2 - R.Q x1 y3 x2 y2 x3 y1
    - R.Q x1 y1 x3 y2 x2 y3 + R.Q x1 y1 x3 y3 x2 y2 + R.Q x1 y2 x3 y1 x2 y3
    - R.Q x1 y2 x3 y3 x2 y1 - R.Q x1 y3 x3 y1 x2 y2 + R.Q x1 y3 x3 y2 x2 y1
    - R.Q x2 y1 x1 y2 x3 y3 + R.Q x2 y1 x1 y3 x3 y2 + R.Q x2 y2 x1 y1 x3 y3
    - R.Q x2 y2 x1 y3 x3 y1 - R.Q x2 y3 x1 y1 x3 y2 + R.Q x2 y3 x1 y2 x3 y1
    + R.Q x2 y1 x3 y2 x1 y3 - R.Q x2 y1 x3 y3 x1 y2 - R.Q x2 y2 x3 y1 x1 y3
    + R.Q x2 y2 x3 y3 x1 y1 + R.Q x2 y3 x3 y1 x1 y2 - R.Q x2 y3 x3 y2 x1 y1
    + R.Q x3 y1 x1 y2 x2 y3 - R.Q x3 y1 x1 y3 x2 y2 - R.Q x3 y2 x1 y1 x2 y3
    + R.Q x3 y2 x1 y3 x2 y1 + R.Q x3 y3 x1 y1 x2 y2 - R.Q x3 y3 x1 y2 x2 y1
    - R.Q x3 y1 x2 y2 x1 y3 + R.Q x3 y1 x2 y3 x1 y2 + R.Q x3 y2 x2 y1 x1 y3
    - R.Q x3 y2 x2 y3 x1 y1 - R.Q x3 y3 x2 y1 x1 y2 + R.Q x3 y3 x2 y2 x1 y1

/-- Energy and relabelling make the rule alternating: it sees only the volume spanned by
    u, p and v. -/
theorem push_eq_alt (u p v : V4) : R.Q u u p p v v = R.alt u p v u p v / 18 := by
  have h0 := R.blind3 p p u u v v
  have h1 := R.energy p p u u v v
  have h2 := R.energy p p u v u v
  have h3 := R.blind3 p p u v v u
  have h4 := R.energy p p v v u u
  have h5 := R.blind3 p u p u v v
  have h6 := R.energy p u p u v v
  have h7 := R.energy p u p v u v
  have h8 := R.blind3 p u p v v u
  have h9 := R.energy p u u v p v
  have h10 := R.blind3 p u u v v p
  have h11 := R.blind3 p v p u u v
  have h12 := R.energy p v p u u v
  have h13 := R.blind3 p v p u v u
  have h14 := R.energy p v p v u u
  have h15 := R.blind3 p v u u v p
  have h16 := R.blind3 u u p p v v
  have h17 := R.energy u u p p v v
  have h18 := R.blind3 u u p v v p
  have h19 := R.blind3 u v p p u v
  simp only [R.s1 p u, R.s2 p u, R.s2 v u, R.s2 v p,
    R.s3 p u, R.s3 v u, R.s3 v p] at *
  unfold alt
  simp only [R.s1 p u, R.s1 v u, R.s1 v p, R.s2 p u, R.s2 v u, R.s2 v p,
    R.s3 p u, R.s3 v u, R.s3 v p]
  linarith

end TrussRule

/-- Volumes of the boxes spanned by u, p, v, with one direction left out. -/
def vol (u p v : V4) : Fin 4 → ℝ :=
  ![u 1 * (p 2 * v 3 - p 3 * v 2) - u 2 * (p 1 * v 3 - p 3 * v 1) + u 3 * (p 1 * v 2 - p 2 * v 1),
    u 0 * (p 2 * v 3 - p 3 * v 2) - u 2 * (p 0 * v 3 - p 3 * v 0) + u 3 * (p 0 * v 2 - p 2 * v 0),
    u 0 * (p 1 * v 3 - p 3 * v 1) - u 1 * (p 0 * v 3 - p 3 * v 0) + u 3 * (p 0 * v 1 - p 1 * v 0),
    u 0 * (p 1 * v 2 - p 2 * v 1) - u 1 * (p 0 * v 2 - p 2 * v 0) + u 2 * (p 0 * v 1 - p 1 * v 0)]

/-- A value on the box that leaves out direction e. -/
def onBox (T : V4 → V4 → V4 → ℝ) : Fin 4 → ℝ :=
  let b : Fin 4 → V4 := fun i => Pi.single i 1
  ![T (b 1) (b 2) (b 3), T (b 0) (b 2) (b 3), T (b 0) (b 1) (b 3), T (b 0) (b 1) (b 2)]

/-- A quantity linear in each of three vectors and zero when two agree depends on them only through
    the volumes. -/
theorem volumes_suffice (T : V4 → V4 → V4 → ℝ)
    (a1 : ∀ x y z w, T (x + y) z w = T x z w + T y z w)
    (c1 : ∀ (c : ℝ) x z w, T (c • x) z w = c * T x z w)
    (a2 : ∀ x y z w, T z (x + y) w = T z x w + T z y w)
    (c2 : ∀ (c : ℝ) x z w, T z (c • x) w = c * T z x w)
    (a3 : ∀ x y z w, T z w (x + y) = T z w x + T z w y)
    (c3 : ∀ (c : ℝ) x z w, T z w (c • x) = c * T z w x)
    (z1 : ∀ x z, T x x z = 0) (z2 : ∀ x z, T z x x = 0) (z3 : ∀ x z, T x z x = 0) (u p v : V4) :
    T u p v = ∑ e, vol u p v e * onBox T e := by
  have r1 : ∀ x y z, T y x z = -T x y z := fun x y z => by
    have := z1 (x + y) z
    rw [a1, a2, a2, z1, z1] at this; linarith
  have r2 : ∀ x y z, T x z y = -T x y z := fun x y z => by
    have := z2 (y + z) x
    rw [a2, a3, a3, z2, z2] at this; linarith
  have r3 : ∀ x y z, T z y x = -T x y z := fun x y z => by
    have := z3 (x + z) y
    rw [a1, a3, a3, z3, z3] at this; linarith
  have r4 : ∀ x y z, T y z x = T x y z := fun x y z => by rw [r2, r1, neg_neg]
  have r5 : ∀ x y z, T z x y = T x y z := fun x y z => by rw [r1, r2, neg_neg]
  have ex : ∀ x : V4, x = x 0 • (Pi.single 0 1 : V4) + x 1 • (Pi.single 1 1 : V4)
      + x 2 • (Pi.single 2 1 : V4) + x 3 • (Pi.single 3 1 : V4) := fun x => by
    funext i; fin_cases i <;> simp
  set b : Fin 4 → V4 := fun i => Pi.single i 1 with hb
  have ex' : ∀ x : V4, x = x 0 • b 0 + x 1 • b 1 + x 2 • b 2 + x 3 • b 3 := ex
  have key : T u p v = T (u 0 • b 0 + u 1 • b 1 + u 2 • b 2 + u 3 • b 3)
      (p 0 • b 0 + p 1 • b 1 + p 2 • b 2 + p 3 • b 3)
      (v 0 • b 0 + v 1 • b 1 + v 2 • b 2 + v 3 • b 3) := by rw [← ex' u, ← ex' p, ← ex' v]
  rw [key]
  simp only [a1, a2, a3, c1, c2, c3, z1, z2, z3,
    r1 (b 0) (b 1) (b 2), r2 (b 0) (b 1) (b 2), r3 (b 0) (b 1) (b 2), r4 (b 0) (b 1) (b 2), r5 (b 0) (b 1) (b 2),
    r1 (b 0) (b 1) (b 3), r2 (b 0) (b 1) (b 3), r3 (b 0) (b 1) (b 3), r4 (b 0) (b 1) (b 3), r5 (b 0) (b 1) (b 3),
    r1 (b 0) (b 2) (b 3), r2 (b 0) (b 2) (b 3), r3 (b 0) (b 2) (b 3), r4 (b 0) (b 2) (b 3), r5 (b 0) (b 2) (b 3),
    r1 (b 1) (b 2) (b 3), r2 (b 1) (b 2) (b 3), r3 (b 1) (b 2) (b 3), r4 (b 1) (b 2) (b 3), r5 (b 1) (b 2) (b 3)]
  simp only [Fin.sum_univ_four, vol, onBox, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

namespace TrussRule
variable (R : TrussRule)

theorem alt_left (u p v y1 y2 y3 : V4) :
    R.alt u p v y1 y2 y3 = ∑ e, vol u p v e * onBox (fun a b c => R.alt a b c y1 y2 y3) e := by
  refine volumes_suffice (fun a b c => R.alt a b c y1 y2 y3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u p v <;>
    intros <;> simp only [alt, map_add, map_smul, on_add, on_smul,
      smul_eq_mul] <;> ring

theorem alt_right (u p v x1 x2 x3 : V4) :
    R.alt x1 x2 x3 u p v = ∑ e, vol u p v e * onBox (fun a b c => R.alt x1 x2 x3 a b c) e := by
  refine volumes_suffice (fun a b c => R.alt x1 x2 x3 a b c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u p v <;>
    intros <;> simp only [alt, map_add, map_smul, on_add, on_smul,
      smul_eq_mul] <;> ring

end TrussRule

/-- One geometry. Whatever the truss looks like, a rule that comes from an energy and ignores
    relabelling is fixed by one 4×4 grid g, which can be taken symmetric. -/
theorem one_geometry (R : TrussRule) : ∃ g : Fin 4 → Fin 4 → ℝ, (∀ e f, g e f = g f e) ∧
    ∀ u p v, R.Q u u p p v v = ∑ e, ∑ f, g e f * vol u p v e * vol u p v f := by
  set G : Fin 4 → Fin 4 → ℝ := fun e f =>
    onBox (fun a b c => onBox (fun a' b' c' => R.alt a b c a' b' c') f) e with hG
  have h : ∀ u p v, R.Q u u p p v v = (∑ e, ∑ f, G e f * vol u p v e * vol u p v f) / 18 := by
    intro u p v
    rw [R.push_eq_alt, R.alt_left]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have : onBox (fun a b c => R.alt a b c u p v) e = ∑ f, vol u p v f * G e f := by
      simp only [R.alt_right u p v, hG]
      fin_cases e <;> simp [onBox]
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  refine ⟨fun e f => (G e f + G f e) / 36, fun e f => by ring, fun u p v => ?_⟩
  have sw : ∑ e, ∑ f, G f e * vol u p v e * vol u p v f
      = ∑ e, ∑ f, G e f * vol u p v e * vol u p v f := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have sp : ∑ e, ∑ f, (G e f + G f e) / 36 * vol u p v e * vol u p v f
      = (∑ e, ∑ f, G e f * vol u p v e * vol u p v f) / 36
        + (∑ e, ∑ f, G f e * vol u p v e * vol u p v f) / 36 := by
    simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  rw [h, sp, sw]; ring

/-- However the diagonals run, gravity's stiffness within space is the same in every direction: for
    vectors in space only the volume u·(p × v) matters, and one number is left. -/
theorem space_is_even (R : TrussRule) : ∃ K : ℝ, ∀ u p v : V4, u 0 = 0 → p 0 = 0 → v 0 = 0 →
    R.Q u u p p v v = K * (u 1 * (p 2 * v 3 - p 3 * v 2) - u 2 * (p 1 * v 3 - p 3 * v 1)
      + u 3 * (p 1 * v 2 - p 2 * v 1)) ^ 2 := by
  obtain ⟨g, -, h⟩ := one_geometry R
  refine ⟨g 0 0, fun u p v hu hp hv => ?_⟩
  rw [h]
  simp [Fin.sum_univ_four, vol, hu, hp, hv]
  ring

/-- Reverse direction m. -/
def flip (m : Fin 4) (x : V4) : V4 := fun i => if i = m then -x i else x i

/-- Exchange directions m and n. -/
def swapAxes (m n : Fin 4) (x : V4) : V4 := fun i => x (Equiv.swap m n i)

/-- On a truss that looks the same when any axis or time is reversed and when space axes are
    exchanged, two numbers are left: one for time, one for all directions of space. -/
theorem cube_geometry (R : TrussRule)
    (mirror : ∀ m u p v, R.Q (flip m u) (flip m u) (flip m p) (flip m p) (flip m v) (flip m v)
      = R.Q u u p p v v)
    (turn : ∀ m n, m ≠ 0 → n ≠ 0 → ∀ u p v, R.Q (swapAxes m n u) (swapAxes m n u) (swapAxes m n p)
      (swapAxes m n p) (swapAxes m n v) (swapAxes m n v) = R.Q u u p p v v) :
    ∃ A B : ℝ, ∀ u p v, R.Q u u p p v v
      = A * vol u p v 0 ^ 2 + B * (vol u p v 1 ^ 2 + vol u p v 2 ^ 2 + vol u p v 3 ^ 2) := by
  obtain ⟨g, sym, h⟩ := one_geometry R
  have m01 := mirror 0 ![1, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1]
  have m02 := mirror 0 ![1, 0, 1, 0] ![0, 1, 0, 0] ![0, 0, 0, 1]
  have m03 := mirror 0 ![1, 0, 0, 1] ![0, 1, 0, 0] ![0, 0, 1, 0]
  have m12 := mirror 1 ![0, 1, 1, 0] ![1, 0, 0, 0] ![0, 0, 0, 1]
  have m13 := mirror 1 ![0, 1, 0, 1] ![1, 0, 0, 0] ![0, 0, 1, 0]
  have m23 := mirror 2 ![0, 0, 1, 1] ![1, 0, 0, 0] ![0, 1, 0, 0]
  have t12 := turn 1 2 (by decide) (by decide) ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1]
  have t23 := turn 2 3 (by decide) (by decide) ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 0, 1]
  have q1 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have q2 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  have q3 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have q4 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  simp [h, Fin.sum_univ_four, vol, flip, swapAxes, q1, q2, q3, q4, sym 1 0, sym 2 0, sym 3 0,
    sym 2 1, sym 3 1, sym 3 2] at m01 m02 m03 m12 m13 m23 t12 t23
  have z01 : g 0 1 = 0 := by linarith
  have z02 : g 0 2 = 0 := by linarith
  have z03 : g 0 3 = 0 := by linarith
  have z12 : g 1 2 = 0 := by linarith
  have z13 : g 1 3 = 0 := by linarith
  have z23 : g 2 3 = 0 := by linarith
  have e12 : g 2 2 = g 1 1 := by linarith
  have e23 : g 3 3 = g 1 1 := by linarith
  refine ⟨g 0 0, g 1 1, fun u p v => ?_⟩
  rw [h]
  simp only [Fin.sum_univ_four, sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2, z01, z02, z03,
    z12, z13, z23, e12, e23]
  ring

/-- Measure time in units of 1/s. -/
def scaleTime (s : ℝ) (x : V4) : V4 := fun i => if i = 0 then s * x 0 else x i

/-- Einstein's linear operator in terms of volumes. -/
theorem einstein_volumes (u p v : V4) :
    pair (fun i j => u i * u j) (einstein.op p fun i j => v i * v j)
      = (vol u p v 1 ^ 2 + vol u p v 2 ^ 2 + vol u p v 3 ^ 2 - vol u p v 0 ^ 2) / 2 := by
  simp [pair, Rule.op, einstein, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four, vol]
  ring

/-- A rule with two numbers of opposite sign is Einstein's linear rule, once time is measured with
    gravity's own speed. -/
theorem einstein_from_any_rule (R : TrussRule) (A B : ℝ) (waves : A * B < 0)
    (h : ∀ u p v, R.Q u u p p v v
      = A * vol u p v 0 ^ 2 + B * (vol u p v 1 ^ 2 + vol u p v 2 ^ 2 + vol u p v 3 ^ 2)) :
    ∃ s : ℝ, 0 < s ∧ s ^ 2 = -B / A ∧ ∀ u p v, R.Q u u p p v v
      = -2 * A * pair (fun i j => scaleTime s u i * scaleTime s u j)
          (einstein.op (scaleTime s p) fun i j => scaleTime s v i * scaleTime s v j) := by
  have A0 : A ≠ 0 := by rintro rfl; simp at waves
  have pos : 0 < -B / A := by
    have : -B / A = -(A * B) / A ^ 2 := by field_simp
    rw [this]; exact div_pos (by linarith) (by positivity)
  refine ⟨Real.sqrt (-B / A), Real.sqrt_pos.mpr pos, Real.sq_sqrt pos.le, fun u p v => ?_⟩
  have s2 := Real.sq_sqrt pos.le
  set s := Real.sqrt (-B / A)
  have v0 : vol (scaleTime s u) (scaleTime s p) (scaleTime s v) 0 = vol u p v 0 := by
    simp [vol, scaleTime]
  have v1 : vol (scaleTime s u) (scaleTime s p) (scaleTime s v) 1 = s * vol u p v 1 := by
    simp [vol, scaleTime]; ring
  have v2 : vol (scaleTime s u) (scaleTime s p) (scaleTime s v) 2 = s * vol u p v 2 := by
    simp [vol, scaleTime]; ring
  have v3 : vol (scaleTime s u) (scaleTime s p) (scaleTime s v) 3 = s * vol u p v 3 := by
    simp [vol, scaleTime]; ring
  have As : A * s ^ 2 = -B := by rw [s2]; field_simp
  rw [h, einstein_volumes, v0, v1, v2, v3]
  linear_combination (vol u p v 1 ^ 2 + vol u p v 2 ^ 2 + vol u p v 3 ^ 2) * As

end OneGeometry

section GravityWaves

/-- In empty space a change that is not mere relabelling must satisfy p·p = 0: gravity waves travel
    at the speed in the geometry. -/
theorem gravity_wave_on_cone (p : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ)
    (empty : ∀ i j, einstein.op p h i j = 0) (real : ∀ ξ, h ≠ relabel p ξ) : mdot p p = 0 := by
  by_contra hp
  have tr : mdot p p * mtrace h = mdot p (mdiv p h) := by
    have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (-1 * ·) (empty 0 0)) (empty 1 1))
      (congrArg₂ (· + ·) (empty 2 2) (empty 3 3))
    have s : -1 * einstein.op p h 0 0 + einstein.op p h 1 1
        + (einstein.op p h 2 2 + einstein.op p h 3 3) = mdot p (mdiv p h) - mdot p p * mtrace h := by
      simp [Rule.op, einstein, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four]; ring
    have e' := s.symm.trans e
    norm_num at e'; linarith
  refine real (fun j => (mdiv p h j - p j * mtrace h / 2) / mdot p p) ?_
  funext i j
  have e := empty i j
  simp only [Rule.op, einstein] at e
  have e2 : mdot p p * h i j = p i * mdiv p h j + p j * mdiv p h i - p i * p j * mtrace h := by
    linear_combination 2 * e + eta i j * tr
  unfold relabel
  field_simp
  linear_combination 2 * e2

/-- Such waves exist: two directions across the path stretch in turn. -/
theorem gravity_wave_exists (k : ℝ) : ∃ h : Fin 4 → Fin 4 → ℝ,
    (∀ i j, einstein.op ![k, 0, 0, k] h i j = 0) ∧ ∀ ξ, h ≠ relabel ![k, 0, 0, k] ξ := by
  refine ⟨fun i j => if i = j then ![0, 1, -1, 0] i else 0, fun i j => ?_, fun ξ hξ => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [Rule.op, einstein, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four]
  · have := congrFun (congrFun hξ 1) 1
    simp [relabel] at this

/-- On the truss, with spacing a, tick h and speed c, a gravity wave has the phase per tick that the
    wave rule gives to light. -/
theorem gravity_wave_rule (a h c Ω : ℝ) (θ : Fin 3 → ℝ) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c)
    (stable : (c * h / a) ^ 2 * 3 ≤ 1) (h0 : 0 ≤ Ω) (h1 : Ω ≤ π)
    (wave : mdot ![2 / (c * h) * Real.sin (Ω / 2), 2 / a * Real.sin (θ 0 / 2),
        2 / a * Real.sin (θ 1 / 2), 2 / a * Real.sin (θ 2 / 2)]
      ![2 / (c * h) * Real.sin (Ω / 2), 2 / a * Real.sin (θ 0 / 2),
        2 / a * Real.sin (θ 1 / 2), 2 / a * Real.sin (θ 2 / 2)] = 0) :
    Ω = tickPhase ((c * h / a) ^ 2) 0 θ := by
  have r := tickPhase_rule ((c * h / a) ^ 2) 0 (by positivity) le_rfl (by simpa using stable) θ
  have e : Real.sin (Ω / 2) ^ 2 = Real.sin (tickPhase ((c * h / a) ^ 2) 0 θ / 2) ^ 2 := by
    rw [r, Fin.sum_univ_three]
    simp [mdot, sgn, Fin.sum_univ_four] at wave
    field_simp at wave ⊢
    linarith
  have b0 : 0 ≤ tickPhase ((c * h / a) ^ 2) 0 θ := Real.arccos_nonneg _
  have b1 : tickPhase ((c * h / a) ^ 2) 0 θ ≤ π := Real.arccos_le_pi _
  have pi0 := Real.pi_pos
  have s := (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))).mp e
  have := Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ s
  linarith

/-- Two kinds of wave agree in every direction exactly when they have the same tick number, so one
    measurement settles whether gravity and light share a speed. -/
theorem same_waves_same_tick (lam₁ lam₂ : ℝ) (h₁ : 0 ≤ lam₁) (s₁ : lam₁ * 3 ≤ 1) (h₂ : 0 ≤ lam₂)
    (s₂ : lam₂ * 3 ≤ 1) :
    (∀ θ : Fin 3 → ℝ, tickPhase lam₁ 0 θ = tickPhase lam₂ 0 θ) ↔ lam₁ = lam₂ := by
  constructor
  · intro h
    have := h ![π, 0, 0]
    simp only [tickPhase] at this
    have e := Real.arccos_injOn ⟨by simp [Fin.sum_univ_three]; linarith,
      by simp [Fin.sum_univ_three]; linarith⟩ ⟨by simp [Fin.sum_univ_three]; linarith,
      by simp [Fin.sum_univ_three]; linarith⟩ this
    simp [Fin.sum_univ_three] at e
    rcases e with e | e
    · exact e
    · norm_num at e
  · rintro rfl θ; rfl

end GravityWaves

/-! ## §81 Does the size of the universe settle the one-speed question?

Even the part we can see is vastly larger than a strut, and the whole may be far larger, or without
end. No result here uses its size. Being large settles two things, but not a third.

* **Long waves forget the struts.** With κ the phase per strut, the squared speed is λ to within
  λκ²/8, in every direction (`long_wave_speed`). So the leading behaviour used in §69 and §80 is all
  that matters for waves much longer than a strut.
* **Distance measures speeds.** Two signals that leave together and arrive within a time T after a
  distance D have speeds that differ by at most c₁c₂T/D (`speed_from_arrival`). The larger D, the
  sharper the test. For GW170817, D is about 130 million light years and T about 2 seconds.
* **Size does not make two speeds equal.** If they differ, the gap in arrival grows in proportion to
  the distance and passes any bound (`size_shows_difference`).

So the size of the universe turns the last number of §80 into a measurement. It does not replace
it.

**The truss is like a crystal.** In an ordinary crystal size does not even out directions either. A
cubic crystal has three stiffnesses, and its compression waves run equally fast in every direction
only if C₁₁ = C₁₂ + 2C₄₄ (`crystal_even_iff`), whatever its size. Copper fails this. Gravity on a cubic
truss escapes, because it ignores relabelling and springs do not (`cube_geometry`, §80). -/

section SizeOfUniverse

theorem long_wave_speed (lam κ : ℝ) (n : Fin 3 → ℝ) (hl : 0 ≤ lam) (stable : lam ≤ 1 / 3)
    (hn : ∑ i, n i ^ 2 = 1) (h0 : κ ≠ 0) (h1 : |κ| ≤ 1) :
    |tickPhase lam 0 (fun i => κ * n i) ^ 2 / κ ^ 2 - lam| ≤ lam * κ ^ 2 / 8 := by
  have h := cubic_lag lam κ n hl stable hn
  have χ0 : 0 ≤ lagFactor lam n := lagFactor_nonneg lam (by simp; linarith) n hn
  have χ1 : lagFactor lam n ≤ 1 := by
    have n1 : ∀ i, n i ^ 2 ≤ 1 := fun i => by
      rw [← hn]; exact Finset.single_le_sum (f := fun i => n i ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have q1 : ∑ i, n i ^ 4 ≤ 1 := by
      rw [← hn]; exact Finset.sum_le_sum fun i _ => by nlinarith [n1 i, sq_nonneg (n i)]
    unfold lagFactor; linarith
  have k0 : 0 < κ ^ 2 := by positivity
  have k1 : κ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg κ) h1
  have b0 : 0 ≤ lam * κ ^ 4 := by positivity
  have b1 : lam * κ ^ 4 * lagFactor lam n ≤ lam * κ ^ 4 := mul_le_of_le_one_right b0 χ1
  have b2 : 0 ≤ lam * κ ^ 4 * lagFactor lam n := mul_nonneg b0 χ0
  have b3 : lam * κ ^ 6 ≤ lam * κ ^ 4 := by
    have : lam * κ ^ 6 = lam * κ ^ 4 * κ ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_right b0 k1
  have e : tickPhase lam 0 (fun i => κ * n i) ^ 2 / κ ^ 2 - lam
      = (tickPhase lam 0 (fun i => κ * n i) ^ 2 - lam * κ ^ 2) / κ ^ 2 := by field_simp
  have t : lam * κ ^ 2 * (1 - lagFactor lam n * κ ^ 2 / 12)
      = lam * κ ^ 2 - lam * κ ^ 4 * lagFactor lam n / 12 := by ring
  rw [t, abs_le] at h
  rw [e, abs_div, abs_of_pos k0, div_le_iff₀ k0, abs_le]
  have g : lam * κ ^ 2 / 8 * κ ^ 2 = lam * κ ^ 4 / 8 := by ring
  rw [g]
  constructor <;> linarith [h.1, h.2]

/-- Gap between the arrivals of two signals that set out together. -/
theorem arrival_gap (D c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hD : 0 ≤ D) :
    |D / c₁ - D / c₂| = D * |c₁ - c₂| / (c₁ * c₂) := by
  have : D / c₁ - D / c₂ = -(D * (c₁ - c₂)) / (c₁ * c₂) := by field_simp; ring
  rw [this, abs_div, abs_neg, abs_mul, abs_of_nonneg hD, abs_of_pos (mul_pos h₁ h₂)]

/-- Arrival within T after a distance D bounds the difference of the speeds. -/
theorem speed_from_arrival (D T c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hD : 0 < D)
    (together : |D / c₁ - D / c₂| ≤ T) : |c₁ - c₂| ≤ c₁ * c₂ * T / D := by
  rw [arrival_gap D c₁ c₂ h₁ h₂ hD.le, div_le_iff₀ (mul_pos h₁ h₂)] at together
  rw [le_div_iff₀ hD]; linarith

/-- Different speeds are not hidden by size: the gap passes any bound T once the universe is large
    enough. -/
theorem size_shows_difference (c₁ c₂ T : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (ne : c₁ ≠ c₂) :
    ∃ D₀, ∀ D, D₀ < D → 0 ≤ D → T < |D / c₁ - D / c₂| := by
  have d : 0 < |c₁ - c₂| := abs_pos.mpr (sub_ne_zero.mpr ne)
  refine ⟨T * (c₁ * c₂) / |c₁ - c₂|, fun D hD h0 => ?_⟩
  rw [arrival_gap D c₁ c₂ h₁ h₂ h0, lt_div_iff₀ (mul_pos h₁ h₂)]
  exact (div_lt_iff₀ d).mp hD

/-- Density times squared speed of a compression wave along n in a cubic crystal with stiffnesses
    C₁₁, C₁₂ and C₄₄, projected on the direction of travel (the Christoffel form). -/
def crystalWave (C11 C12 C44 : ℝ) (n : Fin 3 → ℝ) : ℝ :=
  C11 * ∑ i, n i ^ 4 + (C12 + 2 * C44) * ∑ i, ∑ j, if i = j then 0 else n i ^ 2 * n j ^ 2

/-- An ordinary cubic crystal is the same in every direction only for one special stiffness. -/
theorem crystal_even_iff (C11 C12 C44 : ℝ) :
    (∀ n m : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 → ∑ i, m i ^ 2 = 1 →
      crystalWave C11 C12 C44 n = crystalWave C11 C12 C44 m) ↔ C11 = C12 + 2 * C44 := by
  constructor
  · intro h
    have := h ![1, 0, 0] ![3 / 5, 4 / 5, 0] (by simp [Fin.sum_univ_three])
      (by simp [Fin.sum_univ_three]; norm_num)
    simp [crystalWave, Fin.sum_univ_three] at this
    linarith
  · intro h
    have e : ∀ n : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 → crystalWave C11 C12 C44 n = C11 := fun n hn => by
      rw [Fin.sum_univ_three] at hn
      simp only [crystalWave, ← h, Fin.sum_univ_three]
      simp
      linear_combination C11 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + 1) * hn
    intro n m hn hm
    rw [e n hn, e m hm]

end SizeOfUniverse

/-! ## §82 The 45° members

A member that covers as much time as distance stands at 45° in spacetime and has zero length. It
carries light. In a braced cell of spacetime the diagonals between the time strut and the space
struts are of this kind (`diagonal_is_light`).

These members settle what §80 left open. Gravity has one geometry (`one_geometry`). If the 45°
members have zero length in it too, then up to its strength it is the geometry of light
(`light_fixes_geometry`), and the rule is Einstein's, with gravity moving at the speed of light
(`light_fixes_gravity`). Cube symmetry is not needed, nor is a measured speed.

So on a truss where gravity and light share the same 45° members, their equal speed is a prediction.
GW170817 agrees with it to about 10⁻¹⁵.

**45° members make the light rule.** Along one line of struts, suppose each difference across a 45°
member is handed on unchanged to the next. That is exactly the massless wave rule
(`light_from_diagonals`), and the pattern then runs for ever at one strut per tick without changing
shape (`light_keeps_shape`). Light is made where a source pushes on the struts, and adds up along the
45° lines (`light_made_by_source`, `light_is_sum_of_sources`). A mass spoils it
(`mass_breaks_light`). This is proved for one line; in
three dimensions the cubic pattern lags a little (§68).

Triangulated gravity with light struts was studied by Kheyfets, LaFave, Miller and Wheeler
("null-strut calculus", 1988–1990).

**What is assumed instead.** One truss for both: 45° members in every direction, with zero length for
gravity as for light. -/

section LightStruts

/-- A member that covers as much time as distance (c = 1). -/
def IsLightStrut (n : Fin 4 → ℝ) : Prop := n 0 ^ 2 = n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2

/-- The diagonal between the time strut and a space strut of a cell is a light strut. -/
theorem diagonal_is_light (i : Fin 4) (hi : i ≠ 0) :
    IsLightStrut (axisStrut i - axisStrut (0 : Fin 4)) := by
  fin_cases i <;> simp_all [IsLightStrut, axisStrut]

/-- A light strut has zero length, and only light struts have. -/
theorem light_strut_iff (n : Fin 4 → ℝ) : IsLightStrut n ↔ mdot n n = 0 := by
  simp only [IsLightStrut, mdot, sgn, Fin.sum_univ_four]
  simp
  constructor <;> intro h <;> linarith

/-- A geometry in which every light strut has zero length is that of light, up to one factor. -/
theorem light_fixes_geometry (g : Fin 4 → Fin 4 → ℝ) (sym : ∀ i j, g i j = g j i)
    (light : ∀ n, IsLightStrut n → ∑ i, ∑ j, g i j * n i * n j = 0) (i j : Fin 4) :
    g i j = -g 0 0 * eta i j := by
  have a1 := light ![1, 1, 0, 0] (by simp [IsLightStrut])
  have b1 := light ![1, -1, 0, 0] (by simp [IsLightStrut])
  have a2 := light ![1, 0, 1, 0] (by simp [IsLightStrut])
  have b2 := light ![1, 0, -1, 0] (by simp [IsLightStrut])
  have a3 := light ![1, 0, 0, 1] (by simp [IsLightStrut])
  have b3 := light ![1, 0, 0, -1] (by simp [IsLightStrut])
  have d12 := light ![5, 3, 4, 0] (by simp [IsLightStrut]; norm_num)
  have d13 := light ![5, 3, 0, 4] (by simp [IsLightStrut]; norm_num)
  have d23 := light ![5, 0, 3, 4] (by simp [IsLightStrut]; norm_num)
  simp [Fin.sum_univ_four, sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2]
    at a1 b1 a2 b2 a3 b3 d12 d13 d23
  fin_cases i <;> fin_cases j <;>
    simp [eta, sgn, sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2] <;> linarith

/-- Gravity from the truss. A rule with two differences that comes from an energy, ignores
    relabelling, and gives the 45° members zero length is Einstein's linear rule at the speed of
    light. Only its strength K is free. -/
theorem light_fixes_gravity (R : TrussRule)
    (light : ∀ u p v, IsLightStrut (vol u p v) → R.Q u u p p v v = 0) :
    ∃ K : ℝ, ∀ u p v, R.Q u u p p v v
      = K * pair (fun i j => u i * u j) (einstein.op p fun i j => v i * v j) := by
  obtain ⟨g, sym, h⟩ := one_geometry R
  have a1 := light ![1, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] (by simp [IsLightStrut, vol])
  have b1 := light ![1, -1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] (by simp [IsLightStrut, vol])
  have a2 := light ![1, 0, 1, 0] ![0, 1, 0, 0] ![0, 0, 0, 1] (by simp [IsLightStrut, vol])
  have b2 := light ![1, 0, -1, 0] ![0, 1, 0, 0] ![0, 0, 0, 1] (by simp [IsLightStrut, vol])
  have a3 := light ![1, 0, 0, 1] ![0, 1, 0, 0] ![0, 0, 1, 0] (by simp [IsLightStrut, vol])
  have b3 := light ![1, 0, 0, -1] ![0, 1, 0, 0] ![0, 0, 1, 0] (by simp [IsLightStrut, vol])
  have d12 := light ![0, -4, -3, 0] ![1, 3, 1, 0] ![0, 0, 0, 1]
    (by simp [IsLightStrut, vol]; norm_num)
  have d13 := light ![0, -4, 0, 3] ![1, 3, 0, -1] ![0, 0, 1, 0]
    (by simp [IsLightStrut, vol]; norm_num)
  have d23 := light ![0, 0, 4, 3] ![1, 0, 1, 2] ![0, 1, 0, 0]
    (by simp [IsLightStrut, vol]; norm_num)
  simp [h, Fin.sum_univ_four, vol, sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2]
    at a1 b1 a2 b2 a3 b3 d12 d13 d23
  have z01 : g 0 1 = 0 := by linarith
  have z02 : g 0 2 = 0 := by linarith
  have z03 : g 0 3 = 0 := by linarith
  have e1 : g 1 1 = -g 0 0 := by linarith
  have e2 : g 2 2 = -g 0 0 := by linarith
  have e3 : g 3 3 = -g 0 0 := by linarith
  have z12 : g 1 2 = 0 := by linarith
  have z13 : g 1 3 = 0 := by linarith
  have z23 : g 2 3 = 0 := by linarith
  refine ⟨-2 * g 0 0, fun u p v => ?_⟩
  rw [h, einstein_volumes]
  simp only [Fin.sum_univ_four, sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2, z01, z02, z03,
    z12, z13, z23, e1, e2, e3]
  ring

/-- Difference across the 45° member that runs from (t, x − 1) to (t + 1, x). -/
def acrossDiagonal (q : ℤ → ℤ → ℝ) (t x : ℤ) : ℝ := q (t + 1) x - q t (x - 1)

/-- Passing differences along 45° members unchanged is the same as the massless wave rule. -/
theorem light_from_diagonals (q : ℤ → ℤ → ℝ) :
    (∀ t x, acrossDiagonal q t x = acrossDiagonal q (t - 1) (x + 1)) ↔
      ∀ t x, q (t + 1) x = q t (x + 1) + q t (x - 1) - q (t - 1) x := by
  refine forall_congr' fun t => forall_congr' fun x => ?_
  unfold acrossDiagonal
  rw [sub_add_cancel, add_sub_cancel_right]
  constructor <;> intro h <;> linarith

/-- Such a pattern keeps its shape for ever, moving one strut per tick. -/
theorem light_keeps_shape (q : ℤ → ℤ → ℝ)
    (rule : ∀ t x, q (t + 1) x = q t (x + 1) + q t (x - 1) - q (t - 1) x) (n : ℕ) (t x : ℤ) :
    acrossDiagonal q (t + n) x = acrossDiagonal q t (x + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [(light_from_diagonals q).mpr rule, show t + ((n + 1 : ℕ) : ℤ) - 1 = t + n by push_cast; ring,
      ih]
    congr 1; push_cast; ring

/-- With a mass the pattern is not handed on unchanged, wherever the field is not zero. -/
theorem mass_breaks_light (q : ℤ → ℤ → ℝ) (m : ℝ) (hm : m ≠ 0)
    (rule : ∀ t x, q (t + 1) x = q t (x + 1) + q t (x - 1) - q (t - 1) x - m * q t x) (t x : ℤ)
    (hq : q t x ≠ 0) : acrossDiagonal q t x ≠ acrossDiagonal q (t - 1) (x + 1) := by
  unfold acrossDiagonal
  rw [sub_add_cancel, add_sub_cancel_right, rule]
  intro h
  exact mul_ne_zero hm hq (by linarith)

/-- How light is made. Where a source s pushes on the struts, the difference across the 45° member
    there changes by exactly s. Nowhere else does it change. -/
theorem light_made_by_source (q s : ℤ → ℤ → ℝ)
    (rule : ∀ t x, q (t + 1) x = q t (x + 1) + q t (x - 1) - q (t - 1) x + s t x) (t x : ℤ) :
    acrossDiagonal q t x = acrossDiagonal q (t - 1) (x + 1) + s t x := by
  unfold acrossDiagonal
  rw [sub_add_cancel, add_sub_cancel_right, rule]
  ring

/-- Light on a 45° line is what came in along that line plus what sources on it added. -/
theorem light_is_sum_of_sources (q s : ℤ → ℤ → ℝ)
    (rule : ∀ t x, q (t + 1) x = q t (x + 1) + q t (x - 1) - q (t - 1) x + s t x) (n : ℕ)
    (t x : ℤ) : acrossDiagonal q (t + n) x
      = acrossDiagonal q t (x + n) + ∑ k ∈ Finset.range n, s (t + n - k) (x + k) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have h := ih (t + 1)
    have e : t + 1 + (n : ℤ) = t + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, light_made_by_source q s rule (t + 1) (x + n), add_sub_cancel_right] at h
    rw [h, Finset.sum_range_succ]
    have e1 : t + ((n + 1 : ℕ) : ℤ) - n = t + 1 := by push_cast; ring
    have e2 : x + (n : ℤ) + 1 = x + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2]
    ring

end LightStruts

/-! ## §83 Do such rules exist?

§80 and §82 speak of any `TrussRule`. If no such rule existed, those theorems would be empty. They
are not: every 4×4 grid is the geometry of some rule (`every_geometry`), and the geometry of a rule
is unique (`geometry_unique`). So the list of §80 is complete, with exactly ten free numbers.
Einstein's rule is on it (`einstein_is_a_rule`), and it gives light struts zero length, as §82 asks
(`einstein_has_light_struts`).

Three earlier structures also lacked an example. Throats and the collapse model have one
(`throat_exists`, `collapse_cap_reached`). The Regge–Newton bridge turns out to hold on every truss
by choice of curvature (`bridge_exists`), so it is a definition there, not a result. -/

section EveryGeometry

theorem vol_add1 (a b p v : V4) (e : Fin 4) : vol (a + b) p v e = vol a p v e + vol b p v e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_add2 (a b u v : V4) (e : Fin 4) : vol u (a + b) v e = vol u a v e + vol u b v e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_add3 (a b u p : V4) (e : Fin 4) : vol u p (a + b) e = vol u p a e + vol u p b e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_smul1 (c : ℝ) (a p v : V4) (e : Fin 4) : vol (c • a) p v e = c * vol a p v e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_smul2 (c : ℝ) (a u v : V4) (e : Fin 4) : vol u (c • a) v e = c * vol u a v e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_smul3 (c : ℝ) (a u p : V4) (e : Fin 4) : vol u p (c • a) e = c * vol u p a e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_same (u p : V4) (e : Fin 4) : vol u p p e = 0 := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_swap (u p v : V4) (e : Fin 4) : vol v p u e = -vol u p v e := by
  fin_cases e <;> simp [vol] <;> ring

/-- Two volumes joined by the grid g. -/
def joined (g : Fin 4 → Fin 4 → ℝ) (u u' p p' v v' : V4) : ℝ :=
  ∑ e, ∑ f, g e f * vol u p v e * vol u' p' v' f

private theorem joined_add1 (g : Fin 4 → Fin 4 → ℝ) (a b u' p p' v v' : V4) :
    joined g (a + b) u' p p' v v' = joined g a u' p p' v v' + joined g b u' p p' v v' := by
  simp only [joined, vol_add1, add_mul, mul_add, Finset.sum_add_distrib]
private theorem joined_smul1 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u' p p' v v' : V4) :
    joined g (c • a) u' p p' v v' = c * joined g a u' p p' v v' := by
  simp only [joined, vol_smul1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem joined_add2 (g : Fin 4 → Fin 4 → ℝ) (a b u p p' v v' : V4) :
    joined g u (a + b) p p' v v' = joined g u a p p' v v' + joined g u b p p' v v' := by
  simp only [joined, vol_add1, mul_add, Finset.sum_add_distrib]
private theorem joined_smul2 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u p p' v v' : V4) :
    joined g u (c • a) p p' v v' = c * joined g u a p p' v v' := by
  simp only [joined, vol_smul1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem joined_add3 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p' v v' : V4) :
    joined g u u' (a + b) p' v v' = joined g u u' a p' v v' + joined g u u' b p' v v' := by
  simp only [joined, vol_add2, add_mul, mul_add, Finset.sum_add_distrib]
private theorem joined_smul3 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p' v v' : V4) :
    joined g u u' (c • a) p' v v' = c * joined g u u' a p' v v' := by
  simp only [joined, vol_smul2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem joined_add4 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p v v' : V4) :
    joined g u u' p (a + b) v v' = joined g u u' p a v v' + joined g u u' p b v v' := by
  simp only [joined, vol_add2, mul_add, Finset.sum_add_distrib]
private theorem joined_smul4 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p v v' : V4) :
    joined g u u' p (c • a) v v' = c * joined g u u' p a v v' := by
  simp only [joined, vol_smul2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem joined_add5 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p p' v' : V4) :
    joined g u u' p p' (a + b) v' = joined g u u' p p' a v' + joined g u u' p p' b v' := by
  simp only [joined, vol_add3, add_mul, mul_add, Finset.sum_add_distrib]
private theorem joined_smul5 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p p' v' : V4) :
    joined g u u' p p' (c • a) v' = c * joined g u u' p p' a v' := by
  simp only [joined, vol_smul3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem joined_add6 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p p' v : V4) :
    joined g u u' p p' v (a + b) = joined g u u' p p' v a + joined g u u' p p' v b := by
  simp only [joined, vol_add3, mul_add, Finset.sum_add_distrib]
private theorem joined_smul6 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p p' v : V4) :
    joined g u u' p p' v (c • a) = c * joined g u u' p p' v a := by
  simp only [joined, vol_smul3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The same, not caring which vector of a pair comes first. -/
noncomputable def evened (g : Fin 4 → Fin 4 → ℝ) (u u' p p' v v' : V4) : ℝ :=
  (joined g u u' p p' v v' + joined g u' u p p' v v' + joined g u u' p' p v v'
    + joined g u' u p' p v v' + joined g u u' p p' v' v + joined g u' u p p' v' v
    + joined g u u' p' p v' v + joined g u' u p' p v' v) / 8

private theorem evened_add1 (g : Fin 4 → Fin 4 → ℝ) (a b u' p p' v v' : V4) :
    evened g (a + b) u' p p' v v' = evened g a u' p p' v v' + evened g b u' p p' v v' := by
  simp only [evened, joined_add1, joined_add2]; ring
private theorem evened_smul1 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u' p p' v v' : V4) :
    evened g (c • a) u' p p' v v' = c * evened g a u' p p' v v' := by
  simp only [evened, joined_smul1, joined_smul2]; ring
private theorem evened_add2 (g : Fin 4 → Fin 4 → ℝ) (a b u p p' v v' : V4) :
    evened g u (a + b) p p' v v' = evened g u a p p' v v' + evened g u b p p' v v' := by
  simp only [evened, joined_add2, joined_add1]; ring
private theorem evened_smul2 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u p p' v v' : V4) :
    evened g u (c • a) p p' v v' = c * evened g u a p p' v v' := by
  simp only [evened, joined_smul2, joined_smul1]; ring
private theorem evened_add3 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p' v v' : V4) :
    evened g u u' (a + b) p' v v' = evened g u u' a p' v v' + evened g u u' b p' v v' := by
  simp only [evened, joined_add3, joined_add4]; ring
private theorem evened_smul3 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p' v v' : V4) :
    evened g u u' (c • a) p' v v' = c * evened g u u' a p' v v' := by
  simp only [evened, joined_smul3, joined_smul4]; ring
private theorem evened_add4 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p v v' : V4) :
    evened g u u' p (a + b) v v' = evened g u u' p a v v' + evened g u u' p b v v' := by
  simp only [evened, joined_add4, joined_add3]; ring
private theorem evened_smul4 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p v v' : V4) :
    evened g u u' p (c • a) v v' = c * evened g u u' p a v v' := by
  simp only [evened, joined_smul4, joined_smul3]; ring
private theorem evened_add5 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p p' v' : V4) :
    evened g u u' p p' (a + b) v' = evened g u u' p p' a v' + evened g u u' p p' b v' := by
  simp only [evened, joined_add5, joined_add6]; ring
private theorem evened_smul5 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p p' v' : V4) :
    evened g u u' p p' (c • a) v' = c * evened g u u' p p' a v' := by
  simp only [evened, joined_smul5, joined_smul6]; ring
private theorem evened_add6 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p p' v : V4) :
    evened g u u' p p' v (a + b) = evened g u u' p p' v a + evened g u u' p p' v b := by
  simp only [evened, joined_add6, joined_add5]; ring
private theorem evened_smul6 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p p' v : V4) :
    evened g u u' p p' v (c • a) = c * evened g u u' p p' v a := by
  simp only [evened, joined_smul6, joined_smul5]; ring

/-- The rule built up two places at a time. -/
noncomputable def layer3 (g : Fin 4 → Fin 4 → ℝ) (u u' p p' : V4) : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (evened g u u' p p') (fun _ _ _ => evened_add5 ..) (fun _ _ _ => evened_smul5 ..)
    (fun _ _ _ => evened_add6 ..) (fun _ _ _ => evened_smul6 ..)

noncomputable def layer2 (g : Fin 4 → Fin 4 → ℝ) (u u' : V4) :
    V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (layer3 g u u')
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => evened_add3 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => evened_smul3 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => evened_add4 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => evened_smul4 ..)

/-- The rule with geometry g. -/
noncomputable def ruleOf (g : Fin 4 → Fin 4 → ℝ) : TrussRule where
  Q := LinearMap.mk₂ ℝ (layer2 g)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => LinearMap.ext₂ fun _ _ => evened_add1 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => LinearMap.ext₂ fun _ _ => evened_smul1 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => LinearMap.ext₂ fun _ _ => evened_add2 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => LinearMap.ext₂ fun _ _ => evened_smul2 ..)
  s1 u u' p p' v v' := by change evened g u u' p p' v v' = evened g u' u p p' v v'; unfold evened; ring
  s2 p p' u u' v v' := by change evened g u u' p p' v v' = evened g u u' p' p v v'; unfold evened; ring
  s3 v v' u u' p p' := by change evened g u u' p p' v v' = evened g u u' p p' v' v; unfold evened; ring
  energy u u' p p' v v' := by
    have h : ∀ a a' b b' c c', joined g c c' b b' a a' = joined g a a' b b' c c' := by
      intro a a' b b' c c'
      simp only [joined, vol_swap a b c, vol_swap a' b' c', mul_neg, neg_mul, neg_neg]
    change evened g u u' p p' v v' = evened g v v' p p' u u'
    simp only [evened, h u, h u']; ring
  blind u u' p ξ := by
    change evened g u u' p p p ξ = 0
    simp [evened, joined, vol_same]

theorem rule_geometry (g : Fin 4 → Fin 4 → ℝ) (u p v : V4) : (ruleOf g).Q u u p p v v
    = ∑ e, ∑ f, g e f * vol u p v e * vol u p v f := by
  change evened g u u p p v v = _
  unfold evened joined; ring

/-- Every grid is the geometry of some rule. -/
theorem every_geometry (g : Fin 4 → Fin 4 → ℝ) : ∃ R : TrussRule,
    ∀ u p v, R.Q u u p p v v = ∑ e, ∑ f, g e f * vol u p v e * vol u p v f :=
  ⟨ruleOf g, rule_geometry g⟩

/-- A rule has only one geometry: ten numbers, none of them idle. -/
theorem geometry_unique (g k : Fin 4 → Fin 4 → ℝ) (hg : ∀ e f, g e f = g f e)
    (hk : ∀ e f, k e f = k f e)
    (same : ∀ u p v, ∑ e, ∑ f, g e f * vol u p v e * vol u p v f
      = ∑ e, ∑ f, k e f * vol u p v e * vol u p v f) : g = k := by
  have h0 := same ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1]
  have h1 := same ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1]
  have h2 := same ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 0, 1]
  have h3 := same ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 0]
  have h01 := same ![1, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1]
  have h02 := same ![1, 0, 1, 0] ![0, 1, 0, 0] ![0, 0, 0, 1]
  have h03 := same ![1, 0, 0, 1] ![0, 1, 0, 0] ![0, 0, 1, 0]
  have h12 := same ![0, 1, 1, 0] ![1, 0, 0, 0] ![0, 0, 0, 1]
  have h13 := same ![0, 1, 0, 1] ![1, 0, 0, 0] ![0, 0, 1, 0]
  have h23 := same ![0, 0, 1, 1] ![1, 0, 0, 0] ![0, 1, 0, 0]
  simp [Fin.sum_univ_four, vol, hg 1 0, hg 2 0, hg 3 0, hg 2 1, hg 3 1, hg 3 2, hk 1 0, hk 2 0,
    hk 3 0, hk 2 1, hk 3 1, hk 3 2] at h0 h1 h2 h3 h01 h02 h03 h12 h13 h23
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [hg 1 0, hg 2 0, hg 3 0, hg 2 1, hg 3 1, hg 3 2, hk 1 0, hk 2 0, hk 3 0, hk 2 1, hk 3 1,
      hk 3 2] <;> linarith

/-- The geometry of Einstein's rule: one for space, minus one for time. -/
noncomputable def einsteinGrid (e f : Fin 4) : ℝ := if e = f then (if e = 0 then -1 else 1) / 2 else 0

/-- Einstein's linear rule is one of them. -/
theorem einstein_is_a_rule (u p v : V4) : (ruleOf einsteinGrid).Q u u p p v v
    = pair (fun i j => u i * u j) (einstein.op p fun i j => v i * v j) := by
  rw [einstein_volumes, rule_geometry]
  simp [einsteinGrid, Fin.sum_univ_four]
  ring

/-- It gives light struts zero length, so the condition of §82 can be met. -/
theorem einstein_has_light_struts (u p v : V4) (h : IsLightStrut (vol u p v)) :
    (ruleOf einsteinGrid).Q u u p p v v = 0 := by
  rw [einstein_is_a_rule, einstein_volumes]
  simp only [IsLightStrut] at h
  linarith

/-- Throats within the bounds of §43 exist, and the largest with all factors 1 is a Planck length
    wide. -/
theorem throat_exists (K : Consts) : ∃ B : ThroatBounds K, B.r ^ 2 = lp2 K := by
  have hc := K.c_pos
  have hG := K.G_pos
  have hh := K.ħ_pos
  have h2 : 0 < lp2 K := by unfold lp2; positivity
  have hr : 0 < √(lp2 K) := Real.sqrt_pos.mpr h2
  have sq : √(lp2 K) ^ 2 = lp2 K := Real.sq_sqrt h2.le
  refine ⟨⟨√(lp2 K), 1, 1, 1, hr, one_pos, one_pos, one_pos, ?_⟩, sq⟩
  rw [div_le_div_iff₀ hG (by positivity)]
  have : √(lp2 K) * √(lp2 K) = K.ħ * K.G / K.c ^ 3 := Real.mul_self_sqrt h2.le
  have e : 1 * K.c ^ 4 * √(lp2 K) * (1 * √(lp2 K) / K.c)
      = K.c ^ 3 * (√(lp2 K) * √(lp2 K)) := by field_simp
  rw [e, this]
  exact le_of_eq (by field_simp)

/-- Every truss has a Regge–Newton bridge: curvature can always be read off from mass. So the bridge
    is a definition of curvature in the weak-field limit, and not a test of it. -/
theorem bridge_exists {V : Type*} [Fintype V] [DecidableEq V] (T : QTSTruss V) (c : ℝ) :
    Nonempty (ReggeNewtonBridge T c) :=
  ⟨⟨fun A => 8 * π * T.G * T.mass A / c ^ 2, fun _ => rfl⟩⟩

/-- The collapse model of §42 has a member that reaches its density cap, H² = 0. -/
theorem collapse_cap_reached : ∃ M : EffectiveDensityModel, 0 < M.α ∧ M.H2 = 0 :=
  ⟨⟨1, 1, 1, 1, one_pos, one_pos, zero_le_one⟩, one_pos, by simp [EffectiveDensityModel.H2]⟩

end EveryGeometry

/-! ## §84 Electric and magnetic fields

Earlier sections treat light as a wave of one number. Real light is made of electric and magnetic
fields. Here every strut of a cubic truss in spacetime carries a number A, and the field F of a face
is what is left over on going round it. This is lattice gauge theory, worked out in Lean.

* Half of Maxwell's equations need no physics: going round all faces of a cube gives zero
  (`no_monopoles`). That is Faraday's law and the absence of magnetic charge.
* Changing A by a difference changes no field (`gauge_invisible`), like relabelling in §78.
* The other half says that the flow of F out of a node is the current there. Then charge is conserved
  (`charge_conserved`).
* With the usual choice of A, each part of it obeys the wave rule of light (`light_is_maxwell`), so
  the lag of §68 holds for real light too.

**What is assumed.** Each strut carries one number, and the field equation is the simplest one that
gauge changes leave alone. The strength of electric charge is not predicted. Photons need the quantum
version (§15). -/

section Electromagnetism

/-- A node of the spacetime truss: a tick and three coordinates. -/
abbrev Node := Fin 4 → ℤ

/-- Difference along a strut, looking ahead. -/
def ahead (i : Fin 4) (f : Node → ℝ) (x : Node) : ℝ := f (x + Pi.single i 1) - f x

/-- Difference along a strut, looking back. -/
def back (i : Fin 4) (f : Node → ℝ) (x : Node) : ℝ := f x - f (x - Pi.single i 1)

theorem ahead_comm (i j : Fin 4) (f : Node → ℝ) (x : Node) :
    ahead i (ahead j f) x = ahead j (ahead i f) x := by
  simp only [ahead, add_right_comm x (Pi.single i 1) (Pi.single j 1)]; ring

theorem back_comm (i j : Fin 4) (f : Node → ℝ) (x : Node) :
    back i (back j f) x = back j (back i f) x := by
  simp only [back, sub_right_comm x (Pi.single i 1) (Pi.single j 1)]; ring

theorem back_ahead (i j : Fin 4) (f : Node → ℝ) (x : Node) :
    back i (ahead j f) x = ahead j (back i f) x := by
  simp only [back, ahead, add_sub_right_comm x (Pi.single j 1) (Pi.single i 1)]; ring

/-- The field of the face spanned by directions i and j. -/
def field (A : Fin 4 → Node → ℝ) (i j : Fin 4) (x : Node) : ℝ := ahead i (A j) x - ahead j (A i) x

/-- Going round all faces of a cube gives zero: Faraday's law, and no magnetic charge. -/
theorem no_monopoles (A : Fin 4 → Node → ℝ) (i j k : Fin 4) (x : Node) :
    ahead i (field A j k) x + ahead j (field A k i) x + ahead k (field A i j) x = 0 := by
  have h1 := ahead_comm i j (A k) x
  have h2 := ahead_comm j k (A i) x
  have h3 := ahead_comm k i (A j) x
  simp only [field, ahead] at *
  linarith

/-- Changing A by a difference changes no field. -/
theorem gauge_invisible (A : Fin 4 → Node → ℝ) (c : Node → ℝ) (i j : Fin 4) (x : Node) :
    field (fun k y => A k y + ahead k c y) i j x = field A i j x := by
  have h := ahead_comm i j c x
  simp only [field, ahead] at *
  linarith

/-- Current at a node: the flow of the field out of it, direction i counted with
    weight w i. Light has w = (−1/λ, 1, 1, 1), where λ is the tick number. -/
def current (w : Fin 4 → ℝ) (A : Fin 4 → Node → ℝ) (j : Fin 4) (x : Node) : ℝ :=
  ∑ i, w i * back i (field A i j) x

/-- Charge is conserved. -/
theorem charge_conserved (w : Fin 4 → ℝ) (A : Fin 4 → Node → ℝ) (x : Node) :
    ∑ j, w j * back j (current w A j) x = 0 := by
  have e : ∀ j, back j (current w A j) x = ∑ i, w i * back j (back i (field A i j)) x := fun j => by
    simp only [current, back, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have anti : ∀ i j, back j (back i (field A i j)) x = -back i (back j (field A j i)) x :=
    fun i j => by
      rw [back_comm j i]; simp only [back, field]; ring
  have h : ∑ j, w j * back j (current w A j) x = -∑ j, w j * back j (current w A j) x := by
    simp only [e, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [anti i j]; ring
  linarith

/-- With the usual choice of A, every part of it obeys the wave rule of light: in empty space the
    double difference in time equals the sum of the double differences in space. -/
theorem light_is_maxwell (w : Fin 4 → ℝ) (A : Fin 4 → Node → ℝ)
    (choice : ∀ x, ∑ i, w i * back i (A i) x = 0) (j : Fin 4) (x : Node) :
    current w A j x = ∑ i, w i * back i (ahead i (A j)) x := by
  have h : ∑ i, w i * back i (ahead j (A i)) x = 0 := by
    have e : ∑ i, w i * back i (ahead j (A i)) x
        = (∑ i, w i * back i (A i) (x + Pi.single j 1)) - ∑ i, w i * back i (A i) x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [back_ahead, ahead]; ring
    rw [e, choice, choice, sub_zero]
  rw [← sub_zero (∑ i, w i * back i (ahead i (A j)) x), ← h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [back, field]; ring

end Electromagnetism

/-! ## §85 Matter makes gravity

§69 showed that gravity accepts only a source that is conserved. This section finds one: matter
itself. Everything is exact on the truss, with ticks and struts, not only for long waves.

**Matter.** Let q be any wave on the truss, with or without mass. Its energy and momentum are
S(i, j) = q(x+i) q(x+j) − q(x) q(x+i+j).

* S is symmetric (`matter_symm`) and exactly conserved (`matter_conserved`).
* A plane wave has S = A² sin θᵢ sin θⱼ (`matter_plane_wave`): energy and momentum, with the sines
  that a truss brings. Its energy is never negative (`plane_wave_energy`).
* Matter at rest has energy and no momentum (`matter_at_rest`).

**Gravity.** `bend` is Einstein's linear rule written with differences along struts.

* Relabelling changes nothing (`relabelling_invisible`).
* It is conserved whatever the strut lengths do (`bend_conserved`). So it can only answer to a
  conserved source (`only_conserved_sources`), and matter is one.
* A field at rest gives Newton's law on the struts (`newton_on_truss`), and the energy of matter at
  rest is what pulls (`energy_attracts`).

**What is assumed.** Gravity couples to S and nothing else, with a strength κ that is not predicted.
S is fixed only up to terms that are conserved by themselves. Gravity acts back on matter in §86,
and gravity's own energy is left out, so this is still weak gravity. For matter at rest only
the time part of the law is compared with Newton; its internal stresses are not solved for. -/

section MatterGravity

/-- One strut onward in direction i. -/
def step (i : Fin 4) : Node := Pi.single i 1

/-- Differences as linear maps. -/
def aheadL (i : Fin 4) : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) where
  toFun := ahead i
  map_add' f g := by funext x; simp only [ahead, Pi.add_apply]; ring
  map_smul' c f := by funext x; simp only [ahead, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def backL (i : Fin 4) : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) where
  toFun := back i
  map_add' f g := by funext x; simp only [back, Pi.add_apply]; ring
  map_smul' c f := by funext x; simp only [back, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Moving a field by one strut, either way. -/
def onward (i : Fin 4) : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) where
  toFun f x := f (x + step i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def backward (i : Fin 4) : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) where
  toFun f x := f (x - step i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem aheadL_comm (i j : Fin 4) (f : Node → ℝ) : aheadL i (aheadL j f) = aheadL j (aheadL i f) :=
  funext (ahead_comm i j f)
theorem backL_aheadL (i j : Fin 4) (f : Node → ℝ) : backL i (aheadL j f) = aheadL j (backL i f) :=
  funext (back_ahead i j f)
theorem backL_comm (i j : Fin 4) (f : Node → ℝ) : backL i (backL j f) = backL j (backL i f) :=
  funext (back_comm i j f)
theorem backL_onward (i : Fin 4) (f : Node → ℝ) : backL i (onward i f) = aheadL i f := by
  funext x; simp [backL, back, onward, aheadL, ahead, step]
theorem backward_aheadL (i : Fin 4) (f : Node → ℝ) : backward i (aheadL i f) = backL i f := by
  funext x; simp [backL, back, backward, aheadL, ahead, step]
theorem backward_onward (i : Fin 4) (f : Node → ℝ) : backward i (onward i f) = f := by
  funext x; simp [backward, onward]

/-- The wave rule as a map: weighted double differences. Light has w = (−1/λ, 1, 1, 1). -/
def wave (w : Fin 4 → ℝ) : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) := ∑ k, w k • (backL k ∘ₗ aheadL k)

theorem wave_eq (w : Fin 4 → ℝ) (f : Node → ℝ) : wave w f = ∑ k, w k • backL k (aheadL k f) := by
  simp [wave, Fin.sum_univ_four]

theorem wave_aheadL (w : Fin 4 → ℝ) (i : Fin 4) (f : Node → ℝ) :
    wave w (aheadL i f) = aheadL i (wave w f) := by
  simp only [wave_eq, map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [aheadL_comm k i, backL_aheadL]

theorem wave_backL (w : Fin 4 → ℝ) (i : Fin 4) (f : Node → ℝ) :
    wave w (backL i f) = backL i (wave w f) := by
  simp only [wave_eq, map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [← backL_aheadL, backL_comm]

/-! ### Matter -/

/-- Energy and momentum of a wave on the truss. -/
def matter (q : Node → ℝ) (i j : Fin 4) (x : Node) : ℝ :=
  q (x + step i) * q (x + step j) - q x * q (x + step i + step j)

theorem matter_symm (q : Node → ℝ) (i j : Fin 4) (x : Node) : matter q i j x = matter q j i x := by
  simp only [matter, add_right_comm x (step i) (step j)]; ring

/-- The energy and momentum of matter are conserved exactly, for any weights and any mass. -/
theorem matter_conserved (w : Fin 4 → ℝ) (M : ℝ) (q : Node → ℝ)
    (rule : ∀ x, wave w q x = M * q x) (j : Fin 4) (x : Node) :
    ∑ i, w i * back i (matter q i j) x = 0 := by
  have r : ∀ y, ∑ i, w i * (q (y + step i) + q (y - step i)) = (M + 2 * ∑ i, w i) * q y := fun y => by
    have h := rule y
    rw [wave_eq] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [add_mul, ← h, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [backL, aheadL, LinearMap.coe_mk, AddHom.coe_mk, back, ahead, step, sub_add_cancel]
    ring
  have e : ∀ i, w i * back i (matter q i j) x
      = q (x + step j) * (w i * (q (x + step i) + q (x - step i)))
        - q x * (w i * (q (x + step j + step i) + q (x + step j - step i))) := fun i => by
    have h1 : x - Pi.single i 1 + step i = x := sub_add_cancel _ _
    have h2 : x - Pi.single i 1 + step j = x + step j - step i := by simp only [step]; abel
    simp only [back, matter, h1, h2, add_right_comm x (step i) (step j)]
    simp only [step]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, r]
  ring

/-- A plane wave of height A with phase steps θ. -/
noncomputable def planeWave (A δ : ℝ) (θ : Fin 4 → ℝ) (x : Node) : ℝ := A * cos (∑ k, θ k * x k + δ)

theorem planeWave_step (A δ : ℝ) (θ : Fin 4 → ℝ) (x : Node) (i : Fin 4) :
    planeWave A δ θ (x + step i) = A * cos (∑ k, θ k * x k + δ + θ i) := by
  have : ∑ k, θ k * ((x + step i) k : ℝ) = ∑ k, θ k * x k + θ i := by
    simp [step, mul_add, Finset.sum_add_distrib, Pi.single_apply]
  rw [planeWave, this]; congr 2; ring

/-- A plane wave carries energy and momentum A² sin θᵢ sin θⱼ, the same everywhere. -/
theorem matter_plane_wave (A δ : ℝ) (θ : Fin 4 → ℝ) (i j : Fin 4) (x : Node) :
    matter (planeWave A δ θ) i j x = A ^ 2 * (sin (θ i) * sin (θ j)) := by
  have two : planeWave A δ θ (x + step i + step j)
      = A * cos (∑ k, θ k * x k + δ + θ i + θ j) := by
    have : ∑ k, θ k * ((x + step i + step j) k : ℝ) = ∑ k, θ k * x k + θ i + θ j := by
      simp [step, mul_add, Finset.sum_add_distrib, Pi.single_apply]
    rw [planeWave, this]; congr 2; ring
  rw [matter, two, planeWave_step, planeWave_step, planeWave]
  set a := ∑ k, θ k * (x k : ℝ) + δ
  rw [cos_add (a + θ i), cos_add a (θ i), cos_add a (θ j), sin_add a (θ i)]
  linear_combination A ^ 2 * (sin (θ i) * sin (θ j)) * sin_sq_add_cos_sq a

/-- The energy of a plane wave is never negative. -/
theorem plane_wave_energy (A δ : ℝ) (θ : Fin 4 → ℝ) (x : Node) :
    0 ≤ matter (planeWave A δ θ) 0 0 x := by
  rw [matter_plane_wave]; nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg (sin (θ 0)))]

/-- Matter at rest, swinging with phase ω per tick in the shape f, has energy sin²ω · f² and no
    momentum. -/
theorem matter_at_rest (ω δ : ℝ) (f : Node → ℝ) (still : ∀ x, f (x + step 0) = f x) (x : Node) :
    let q := fun y : Node => cos (ω * y 0 + δ) * f y
    matter q 0 0 x = sin ω ^ 2 * f x ^ 2 ∧ ∀ j, j ≠ 0 → matter q 0 j x = 0 := by
  have t1 : ((x + step 0) 0 : ℝ) = x 0 + 1 := by simp [step]
  have a1 : ω * ((x 0 : ℝ) + 1) + δ = (ω * x 0 + δ) + ω := by ring
  refine ⟨?_, fun j hj => ?_⟩
  · have t2 : ((x + step 0 + step 0) 0 : ℝ) = x 0 + 1 + 1 := by simp [step]
    have a2 : ω * ((x 0 : ℝ) + 1 + 1) + δ = (ω * x 0 + δ) + ω + ω := by ring
    simp only [matter, still, t1, t2, a1, a2]
    rw [cos_add (ω * x 0 + δ + ω) ω, cos_add (ω * x 0 + δ) ω, sin_add (ω * x 0 + δ) ω]
    linear_combination sin ω ^ 2 * f x ^ 2 * sin_sq_add_cos_sq (ω * x 0 + δ)
  · have t3 : ((x + step j) 0 : ℝ) = x 0 := by simp [step, hj.symm]
    have t4 : ((x + step 0 + step j) 0 : ℝ) = x 0 + 1 := by simp [step, hj.symm]
    have s : f (x + step 0 + step j) = f (x + step j) := by rw [add_right_comm, still]
    simp only [matter, still, s, t1, t3, t4]; ring

/-! ### Gravity on the struts -/

/-- Net difference of the strut field, and its trace. -/
def netFlow (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (j : Fin 4) : Node → ℝ :=
  ∑ k, w k • backL k (h k j)

def total (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) : Node → ℝ :=
  ∑ k, w k • backward k (h k k)

/-- Curvature left at a node. -/
def knot (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) : Node → ℝ :=
  (∑ k, w k • backL k (netFlow w h k)) - wave w (total w h)

/-- Einstein's linear rule, written with differences along struts. -/
noncomputable def bend (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (i j : Fin 4) : Node → ℝ :=
  wave w (h i j) - aheadL i (netFlow w h j) - aheadL j (netFlow w h i) + aheadL i (aheadL j (total w h))
    + if i = j then (w i)⁻¹ • onward i (knot w h) else 0

/-- Moving nodes changes strut lengths and no curvature. -/
theorem relabelling_invisible (w : Fin 4 → ℝ) (ξ : Fin 4 → Node → ℝ) (i j : Fin 4) :
    bend w (fun i j => aheadL i (ξ j) + aheadL j (ξ i)) i j = 0 := by
  set d : Node → ℝ := ∑ k, w k • backL k (ξ k) with hd
  have flow : ∀ j, netFlow w (fun i j => aheadL i (ξ j) + aheadL j (ξ i)) j
      = wave w (ξ j) + aheadL j d := fun j => by
    simp only [netFlow, map_add, smul_add, Finset.sum_add_distrib, wave_eq, hd, map_sum, map_smul,
      backL_aheadL _ j]
  have tot : total w (fun i j => aheadL i (ξ j) + aheadL j (ξ i)) = d + d := by
    simp only [total, map_add, smul_add, Finset.sum_add_distrib, backward_aheadL, hd]
  have kn : knot w (fun i j => aheadL i (ξ j) + aheadL j (ξ i)) = 0 := by
    have e : ∑ k, w k • backL k (wave w (ξ k)) = wave w d := by
      simp only [hd, map_sum, map_smul, wave_backL]
    simp only [knot, flow, tot, map_add, smul_add, Finset.sum_add_distrib, e, ← wave_eq]
    abel
  simp only [bend, flow, tot, kn, map_add, map_zero, smul_zero, ite_self, add_zero, wave_aheadL,
    aheadL_comm j i]
  abel

/-- The rule is conserved whatever the strut lengths do. -/
theorem bend_conserved (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (h : Fin 4 → Fin 4 → Node → ℝ)
    (j : Fin 4) : ∑ i, w i • backL i (bend w h i j) = 0 := by
  have e1 : ∑ i, w i • backL i (wave w (h i j)) = wave w (netFlow w h j) := by
    simp only [netFlow, map_sum, map_smul, wave_backL]
  have e3 : ∑ i, w i • backL i (aheadL j (netFlow w h i))
      = aheadL j (∑ i, w i • backL i (netFlow w h i)) := by
    simp only [map_sum, map_smul, backL_aheadL]
  have e5 : ∑ i, w i • backL i (if i = j then (w i)⁻¹ • onward i (knot w h) else 0)
      = aheadL j (knot w h) := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp [smul_smul, hw j, backL_onward]
  simp only [bend, map_add, map_sub, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, e1, e3, e5, ← wave_eq, wave_aheadL]
  simp only [knot, map_sub]
  abel

/-- Gravity can only answer to a conserved source. -/
theorem only_conserved_sources (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (κ : ℝ) (hκ : κ ≠ 0)
    (h S : Fin 4 → Fin 4 → Node → ℝ) (law : ∀ i j, bend w h i j = κ • S i j) (j : Fin 4) :
    ∑ i, w i • backL i (S i j) = 0 := by
  have := bend_conserved w hw h j
  simp only [law, map_smul, smul_comm _ κ, ← Finset.smul_sum] at this
  exact (smul_eq_zero.mp this).resolve_left hκ

/-- Weights of light with tick number lam. -/
noncomputable def lightWeights (lam : ℝ) : Fin 4 → ℝ := ![-lam⁻¹, 1, 1, 1]

/-- Strut lengths around a mass at rest with potential φ. -/
noncomputable def newtonStruts (lam : ℝ) (φ : Node → ℝ) (i j : Fin 4) : Node → ℝ :=
  if i = j then (-2 * (if i = 0 then lam else 1)) • onward i φ else 0

/-- Newton's law on the struts: a potential at rest bends only the time part, by its double
    differences in space. -/
theorem newton_on_truss (lam : ℝ) (hl : lam ≠ 0) (φ : Node → ℝ) (still : aheadL 0 φ = 0)
    (i j : Fin 4) : bend (lightWeights lam) (newtonStruts lam φ) i j
      = if i = 0 ∧ j = 0 then (-4 * lam) • ∑ k : Fin 3, backL k.succ (aheadL k.succ φ) else 0 := by
  set L : Node → ℝ := ∑ k : Fin 3, backL k.succ (aheadL k.succ φ) with hL
  have still' : ∀ k, aheadL 0 (aheadL k φ) = 0 := fun k => by rw [aheadL_comm, still, map_zero]
  have wv : wave (lightWeights lam) φ = L := by
    rw [wave_eq, Fin.sum_univ_succ, still]; simp [lightWeights, hL, Fin.sum_univ_three]
  have flow : ∀ j, netFlow (lightWeights lam) (newtonStruts lam φ) j
      = (if j = 0 then (2 : ℝ) else -2) • aheadL j φ := fun j => by
    rw [netFlow, Finset.sum_eq_single j (fun k _ hk => by simp [newtonStruts, hk]) (by simp)]
    fin_cases j <;> simp [newtonStruts, lightWeights, backL_onward, smul_smul, still]
  have tot : total (lightWeights lam) (newtonStruts lam φ) = (-4 : ℝ) • φ := by
    simp only [total, newtonStruts, ite_true, map_smul, backward_onward, Fin.sum_univ_four,
      lightWeights]
    funext x; simp; field_simp; ring
  have kn : knot (lightWeights lam) (newtonStruts lam φ) = (2 : ℝ) • L := by
    have : ∑ k, lightWeights lam k • backL k (netFlow (lightWeights lam) (newtonStruts lam φ) k)
        = (-2 : ℝ) • L := by
      simp only [flow, Fin.sum_univ_four, hL, Fin.sum_univ_three]
      simp [still, lightWeights, smul_add]
    rw [knot, this, tot, map_smul, wv]; module
  have onL : ∀ f : Node → ℝ, aheadL 0 f = 0 → onward 0 f = f := fun f hf => by
    funext x; have := congrFun hf x
    simp only [aheadL, LinearMap.coe_mk, AddHom.coe_mk, ahead, Pi.zero_apply] at this
    simp only [onward, LinearMap.coe_mk, AddHom.coe_mk, step]; linarith
  have stL : aheadL 0 L = 0 := by
    simp only [hL, map_sum, ← backL_aheadL, still', map_zero, Finset.sum_const_zero]
  have wo : ∀ i, wave (lightWeights lam) (onward i φ) = onward i L := fun i => by
    have : onward i φ = aheadL i φ + φ := by funext x; simp [onward, aheadL, ahead, step]
    rw [this, map_add, wave_aheadL, wv]; funext x; simp [onward, aheadL, ahead, step]
  by_cases hij : i = j
  · subst hij
    simp only [bend, flow, tot, kn, newtonStruts, ite_true, map_smul, wo, and_self]
    by_cases h0 : i = 0
    · subst h0
      simp only [still, map_zero, ite_true, onL L stL]
      simp [lightWeights]; module
    · have hw : lightWeights lam i = 1 := by fin_cases i <;> simp_all [lightWeights]
      simp only [h0, ite_false, hw]; module
  · have hc : ¬(i = 0 ∧ j = 0) := fun h => hij (h.1.trans h.2.symm)
    simp only [bend, flow, tot, newtonStruts, hij, hc, ite_false, map_smul, map_zero, aheadL_comm j i]
    by_cases h0 : i = 0
    · subst h0; simp [still']
    · by_cases h1 : j = 0
      · subst h1; simp [aheadL_comm i 0, still']
      · simp only [h0, h1, ite_false]; module

/-- The energy of matter at rest is what pulls. The time part of gravity's law, with strength
    κ = 4 lam g, is Poisson's law with the energy sin²ω · f² as its source. -/
theorem energy_attracts (lam : ℝ) (hl : lam ≠ 0) (g ω δ : ℝ) (φ f : Node → ℝ)
    (still : aheadL 0 φ = 0) (rest : ∀ x, f (x + step 0) = f x) (x : Node) :
    bend (lightWeights lam) (newtonStruts lam φ) 0 0 x
        = -(4 * lam * g) * matter (fun y => cos (ω * y 0 + δ) * f y) 0 0 x
      ↔ ∑ k : Fin 3, backL k.succ (aheadL k.succ φ) x = g * (sin ω ^ 2 * f x ^ 2) := by
  rw [newton_on_truss lam hl φ still, (matter_at_rest ω δ f rest x).1]
  simp only [and_self, ite_true, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  constructor
  · intro h
    have : (4 * lam) * (∑ k : Fin 3, backL k.succ (aheadL k.succ φ) x)
        = (4 * lam) * (g * (sin ω ^ 2 * f x ^ 2)) := by linarith
    exact mul_left_cancel₀ (by simpa using hl) this
  · intro h; rw [h]; ring

end MatterGravity

/-! ## §86 Matter falls

In §85 matter makes gravity. Here gravity acts back: matter keeps its wave rule, but runs it on the
stretched struts.

* Stretching changes how stiff each strut is for the wave (`stiffness`) and how much each cell counts
  (`cell`). Around a mass at rest only the tick struts and the cells change (`newton_stretch`).
* The push on matter is the slope of the potential, exactly, node by node (`gravity_pushes`).
  Matter at rest and light are pushed in the ratio 1 : 2 at equal energy.
* The tone of a wave in a potential follows from the rule (`tone_solves`).
* A packet moves as its tone says. Then it falls (`fall_law`): matter at rest with acceleration
  −λ φ′/(1 − λM/4) (`rest_matter_falls`) and light crossing the slope with twice −λ φ′, up to the same
  kind of correction (`light_falls_double`). Such packets exist (`packet_exists`). Here λ is c² in strut and tick units.
* So mass drops out, except for the truss correction λM/4 (`nearly_alike`): heavier waves fall very
  slightly faster.

**What is assumed.** Matter runs the same rule on the stretched struts, to first order in the
stretching, with the potential at rest. Packets follow the ray rule: position changes as tone over
phase step, phase step as minus tone over position. That is the usual limit of wide packets, and it is
not derived here. The correction is for one elementary wave, not for a body made of many. -/

section Falling

/-- Stiffness factor of the struts in direction k. -/
noncomputable def stiffness (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (k : Fin 4) (x : Node) : ℝ :=
  1 + total w h x / 2 - w k * backward k (h k k) x

/-- Size factor of a cell. -/
noncomputable def cell (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (x : Node) : ℝ :=
  1 + total w h x / 2

/-- The wave rule of matter on stretched struts. -/
def Feels (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (M : ℝ) (q : Node → ℝ) : Prop :=
  ∀ x, ∑ k, back k (fun y => w k * stiffness w h k y * ahead k q y) x = M * cell w h x * q x

/-- With no gravity it is the old rule. -/
theorem feels_nothing (w : Fin 4 → ℝ) (M : ℝ) (q : Node → ℝ) :
    Feels w (fun _ _ => 0) M q ↔ ∀ x, wave w q x = M * q x := by
  have t : total w (fun _ _ => 0) = 0 := by simp [total]
  refine forall_congr' fun x => ?_
  simp only [stiffness, cell, t, wave_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
    Pi.zero_apply, zero_div, add_zero, mul_zero, sub_zero, mul_one]
  rw [Finset.sum_congr rfl fun k _ => show back k (fun y => w k * ahead k q y) x
    = w k * backL k (aheadL k q) x by simp only [back, backL, aheadL, LinearMap.coe_mk, AddHom.coe_mk]; ring]

theorem newton_total (lam : ℝ) (hl : lam ≠ 0) (φ : Node → ℝ) (x : Node) :
    total (lightWeights lam) (newtonStruts lam φ) x = -4 * φ x := by
  simp only [total, newtonStruts, ite_true, map_smul, backward_onward, Fin.sum_univ_four,
    lightWeights]
  simp; field_simp; ring

/-- Around a mass at rest, only the tick struts and the cells change for a wave. -/
theorem newton_stretch (lam : ℝ) (hl : lam ≠ 0) (φ : Node → ℝ) (k : Fin 4) (x : Node) :
    stiffness (lightWeights lam) (newtonStruts lam φ) k x = (if k = 0 then 1 - 4 * φ x else 1)
      ∧ cell (lightWeights lam) (newtonStruts lam φ) x = 1 - 2 * φ x := by
  rw [stiffness, cell, newton_total lam hl]
  refine ⟨?_, by ring⟩
  simp only [newtonStruts, ite_true, map_smul, backward_onward, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [lightWeights] <;> field_simp <;> ring

/-- The rule of matter around a mass at rest. -/
theorem felt_rule (lam : ℝ) (hl : lam ≠ 0) (M : ℝ) (φ q : Node → ℝ)
    (still : ∀ x, φ (x + step 0) = φ x) :
    Feels (lightWeights lam) (newtonStruts lam φ) M q ↔ ∀ x, wave (lightWeights lam) q x
      = M * (1 - 2 * φ x) * q x - 4 * φ x * (lam⁻¹ * back 0 (ahead 0 q) x) := by
  refine forall_congr' fun x => ?_
  have s : φ (x - Pi.single 0 1) = φ x := by
    have := still (x - Pi.single 0 1); rwa [step, sub_add_cancel, eq_comm] at this
  simp only [(newton_stretch lam hl φ _ _).1, (newton_stretch lam hl φ 0 x).2, wave_eq,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  simp only [back, backL, aheadL, LinearMap.coe_mk, AddHom.coe_mk, s, lightWeights]
  simp
  constructor <;> intro h <;> linarith

/-! ### The push -/

/-- Whatever pushes a wave changes its energy and momentum like this. -/
theorem push_law (w : Fin 4 → ℝ) (g q : Node → ℝ) (rule : ∀ x, wave w q x = g x) (j : Fin 4)
    (x : Node) : ∑ i, w i * back i (matter q i j) x = q (x + step j) * g x - q x * g (x + step j) := by
  have r : ∀ y, ∑ i, w i * (q (y + step i) + q (y - step i)) = g y + 2 * (∑ i, w i) * q y := fun y => by
    have h := rule y
    rw [wave_eq] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← h, mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [backL, aheadL, LinearMap.coe_mk, AddHom.coe_mk, back, ahead, step, sub_add_cancel]
    ring
  have e : ∀ i, w i * back i (matter q i j) x
      = q (x + step j) * (w i * (q (x + step i) + q (x - step i)))
        - q x * (w i * (q (x + step j + step i) + q (x + step j - step i))) := fun i => by
    have h1 : x - Pi.single i 1 + step i = x := sub_add_cancel _ _
    have h2 : x - Pi.single i 1 + step j = x + step j - step i := by simp only [step]; abel
    simp only [back, matter, h1, h2, add_right_comm x (step i) (step j)]
    simp only [step]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, r]
  ring

/-- Gravity pushes on matter with the slope of the potential, exactly. Ω² = 2(1 − cos ω)/λ is the
    squared tone. At rest Ω² = M, which gives 2M; for light M = 0, which gives 4Ω², twice as much. -/
theorem gravity_pushes (lam : ℝ) (hl : lam ≠ 0) (M ω δ : ℝ) (φ f : Node → ℝ)
    (still : ∀ x, φ (x + step 0) = φ x) (rest : ∀ x, f (x + step 0) = f x)
    (rule : Feels (lightWeights lam) (newtonStruts lam φ) M fun y => cos (ω * y 0 + δ) * f y)
    (j : Fin 4) (x : Node) : let q := fun y : Node => cos (ω * y 0 + δ) * f y
    ∑ i, lightWeights lam i * back i (matter q i j) x
      = -(4 * (2 * (1 - cos ω) / lam) - 2 * M) * ahead j φ x * (q x * q (x + step j)) := by
  intro q
  have swing : ∀ y, back 0 (ahead 0 q) y = -(2 * (1 - cos ω)) * q y := fun y => by
    have r1 : f (y - Pi.single 0 1) = f y := by
      have := rest (y - Pi.single 0 1); rwa [step, sub_add_cancel, eq_comm] at this
    have r2 : f (y + Pi.single 0 1) = f y := rest y
    have c1 : ω * (((y + Pi.single 0 1 : Node) 0 : ℤ) : ℝ) + δ = (ω * y 0 + δ) + ω := by simp; ring
    have c2 : ω * (((y - Pi.single 0 1 : Node) 0 : ℤ) : ℝ) + δ = (ω * y 0 + δ) - ω := by simp; ring
    simp only [back, ahead, q, sub_add_cancel, r1, r2, c1, c2, cos_add _ ω, cos_sub _ ω]
    ring
  rw [push_law _ _ q ((felt_rule lam hl M φ q still).mp rule) j x]
  simp only [swing, ahead]
  simp only [step]
  field_simp
  ring

/-! ### The tone of a wave in a potential -/

/-- Share of the largest possible tone, in potential p. B is the bending across the slope, k the phase
    step along it. -/
noncomputable def toneShare (lam M B k p : ℝ) : ℝ :=
  lam * (B + 2 * (1 - cos k) + M * (1 - 2 * p)) / (4 * (1 - 4 * p))

/-- The tone: phase per tick. -/
noncomputable def tone (lam M B k p : ℝ) : ℝ := arccos (1 - 2 * toneShare lam M B k p)

/-- A plane wave with this tone obeys the rule of matter in a level potential p. -/
theorem tone_solves (lam : ℝ) (hl : lam ≠ 0) (M A δ p : ℝ) (hp : p ≠ 1 / 4) (θ : Fin 4 → ℝ)
    (h0 : 0 ≤ toneShare lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p)
    (h1 : toneShare lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p ≤ 1)
    (ht : θ 0 = tone lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p) :
    Feels (lightWeights lam) (newtonStruts lam fun _ => p) M (planeWave A δ θ) := by
  have hp' : 1 - 4 * p ≠ 0 := fun h => hp (by linarith)
  have hc : cos (θ 0) = 1 - 2 * toneShare lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p := by
    rw [ht, tone, cos_arccos (by linarith) (by linarith)]
  have dd : ∀ (i : Fin 4) (x : Node), back i (ahead i (planeWave A δ θ)) x
      = -(2 * (1 - cos (θ i))) * planeWave A δ θ x := fun i x => by
    have a := planeWave_step A δ θ x i
    have b := planeWave_step A δ θ (x - Pi.single i 1) i
    have c : planeWave A δ θ (x - Pi.single i 1) = A * cos (∑ k, θ k * x k + δ - θ i) := by
      have : ∑ k, θ k * (((x - Pi.single i 1 : Node) k : ℤ) : ℝ) = ∑ k, θ k * x k - θ i := by
        simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
      rw [planeWave, this]; congr 2; ring
    simp only [step] at a
    simp only [back, ahead, sub_add_cancel, a, c, cos_add _ (θ i), cos_sub _ (θ i)]
    rw [planeWave]
    ring
  rw [felt_rule lam hl M _ _ fun _ => rfl]
  intro x
  rw [wave_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  have key : 4 * (1 - 4 * p) * toneShare lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p
      = lam * (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3)) + 2 * (1 - cos (θ 1)) + M * (1 - 2 * p)) := by
    rw [toneShare]; field_simp
  generalize toneShare lam M (2 * (1 - cos (θ 2)) + 2 * (1 - cos (θ 3))) (θ 1) p = R at key hc
  simp only [backL, aheadL, LinearMap.coe_mk, AddHom.coe_mk, dd, hc, lightWeights]
  simp
  field_simp
  linear_combination planeWave A δ θ x * key

/-! ### Falling -/

theorem arccos_share (f : ℝ → ℝ) (f' x : ℝ) (d : HasDerivAt f f' x) (h0 : 0 < f x) (h1 : f x < 1) :
    HasDerivAt (fun y => arccos (1 - 2 * f y)) (f' / √(f x * (1 - f x))) x := by
  have hs : 0 < f x * (1 - f x) := mul_pos h0 (by linarith)
  have hq : √(1 - (1 - 2 * f x) ^ 2) = 2 * √(f x * (1 - f x)) := by
    rw [show 1 - (1 - 2 * f x) ^ 2 = 2 ^ 2 * (f x * (1 - f x)) by ring, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num)]
  have e : HasDerivAt (fun y => 1 - 2 * f y) (-(2 * f')) x := (d.const_mul 2).const_sub 1
  have a := HasDerivAt.comp (h₂ := arccos) (h := fun y => 1 - 2 * f y) x
    (hasDerivAt_arccos (by linarith) (by linarith)) e
  rw [hq] at a
  refine HasDerivAt.congr_deriv a ?_
  have := (sqrt_pos.mpr hs).ne'
  field_simp

/-- How the tone changes with the phase step: the speed of a packet. -/
theorem tone_speed (lam M B k p : ℝ) (h0 : 0 < toneShare lam M B k p)
    (h1 : toneShare lam M B k p < 1) :
    HasDerivAt (fun k => tone lam M B k p) (sin k * (lam / (2 * (1 - 4 * p)
      * √(toneShare lam M B k p * (1 - toneShare lam M B k p))))) k := by
  have c : HasDerivAt (fun k => B + 2 * (1 - cos k) + M * (1 - 2 * p)) (2 * sin k) k :=
    ((((hasDerivAt_cos k).const_sub 1).const_mul 2).const_add B |>.add_const _).congr_deriv (by ring)
  have d : HasDerivAt (fun k => toneShare lam M B k p) (lam * (2 * sin k) / (4 * (1 - 4 * p))) k :=
    (c.const_mul lam).div_const _
  refine (arccos_share _ _ k d h0 h1).congr_deriv ?_
  generalize √(toneShare lam M B k p * (1 - toneShare lam M B k p)) = r
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- How the tone changes with the potential, taken where the potential is zero. -/
theorem tone_slope (lam M B k : ℝ) (h0 : 0 < toneShare lam M B k 0) (h1 : toneShare lam M B k 0 < 1) :
    HasDerivAt (fun p => tone lam M B k p) ((4 * toneShare lam M B k 0 - lam * M / 2)
      / √(toneShare lam M B k 0 * (1 - toneShare lam M B k 0))) 0 := by
  have n : HasDerivAt (fun p => lam * (B + 2 * (1 - cos k) + M * (1 - 2 * p))) (-(2 * lam * M)) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 1).const_mul M |>.const_add _
      |>.const_mul lam).congr_deriv (by ring)
  have m : HasDerivAt (fun p : ℝ => 4 * (1 - 4 * p)) (-16) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul 4).const_sub 1 |>.const_mul 4).congr_deriv (by norm_num)
  have d : HasDerivAt (fun p => toneShare lam M B k p) (4 * toneShare lam M B k 0 - lam * M / 2) 0 :=
    (n.fun_div m (by norm_num)).congr_deriv (by rw [toneShare]; ring)
  exact arccos_share _ _ 0 d h0 h1

/-- A packet near time t: place X along the slope and phase step K, moving as its tone says in the
    potential φ. -/
structure Packet (lam M B : ℝ) (φ : ℝ → ℝ) (X K : ℝ → ℝ) (t : ℝ) : Prop where
  move : ∀ᶠ u in 𝓝 t, HasDerivAt X (deriv (fun k => tone lam M B k (φ (X u))) (K u)) u
  turn : ∀ᶠ u in 𝓝 t, HasDerivAt K (-deriv (fun x => tone lam M B (K u) (φ x)) (X u)) u

/-- Falling packets exist: on an even slope s, a wave can start from rest at zero potential. -/
theorem packet_exists (lam M B s t : ℝ) (h0 : 0 < lam * (B + M) / 4) (h1 : lam * (B + M) / 4 < 1) :
    ∃ X K, Packet lam M B (fun x => s * x) X K t ∧ X t = 0 ∧ K t = 0 := by
  let F : ℝ × ℝ → ℝ := fun y => tone lam M B y.2 (s * y.1)
  have hR : toneShare lam M B 0 (s * 0) = lam * (B + M) / 4 := by rw [toneShare, cos_zero]; ring
  have cF : ContDiffAt ℝ 2 F (0, 0) := by
    have n : ContDiffAt ℝ 2 (fun y : ℝ × ℝ =>
        lam * (B + 2 * (1 - cos y.2) + M * (1 - 2 * (s * y.1)))) (0, 0) := by fun_prop
    have m : ContDiffAt ℝ 2 (fun y : ℝ × ℝ => 4 * (1 - 4 * (s * y.1))) (0, 0) := by fun_prop
    have sh : ContDiffAt ℝ 2 (fun y : ℝ × ℝ => 1 - 2 * toneShare lam M B y.2 (s * y.1)) (0, 0) :=
      contDiffAt_const.sub (contDiffAt_const.mul (n.fun_div m (by norm_num)))
    refine ContDiffAt.comp (g := arccos) (0, 0) (contDiffAt_arccos ?_ ?_) sh
    · simp only [hR]; linarith
    · simp only [hR]; linarith
  let V : ℝ × ℝ → ℝ × ℝ := fun y => (fderiv ℝ F y (0, 1), -fderiv ℝ F y (1, 0))
  have cV : ContDiffAt ℝ 1 V (0, 0) := by
    have d : ContDiffAt ℝ 1 (fderiv ℝ F) (0, 0) := cF.fderiv_right (by norm_num)
    exact (d.clm_apply contDiffAt_const).prodMk (d.clm_apply contDiffAt_const).neg
  obtain ⟨α, hα, ε, hε, h⟩ := cV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  have near : ∀ᶠ u in 𝓝 t, HasDerivAt α (V (α u)) u :=
    Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) h
  have good : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ F (α u) := by
    have e := (cF.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
    rw [← hα] at e
    exact near.self_of_nhds.continuousAt.eventually e
  refine ⟨fun u => (α u).1, fun u => (α u).2, ⟨?_, ?_⟩, by simp [hα], by simp [hα]⟩
  · filter_upwards [near, good] with u a b
    have p : HasDerivAt (fun k => F ((α u).1, k)) (fderiv ℝ F (α u) (0, 1)) (α u).2 :=
      HasFDerivAt.comp_hasDerivAt (f := fun k => ((α u).1, k)) _ b.hasFDerivAt
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    exact (hasFDerivAt_fst.comp_hasDerivAt u a).congr_deriv p.deriv.symm
  · filter_upwards [near, good] with u a b
    have p : HasDerivAt (fun x => F (x, (α u).2)) (fderiv ℝ F (α u) (1, 0)) (α u).1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun x => (x, (α u).2)) _ b.hasFDerivAt
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    exact (hasFDerivAt_snd.comp_hasDerivAt u a).congr_deriv (congrArg Neg.neg p.deriv.symm)

/-- **Falling.** When a packet is not moving along the slope, its acceleration is the slope times
    λ (2 − (λM/4)/R)/(1 − R), downhill, where R is its share of the largest tone. -/
theorem fall_law (lam M B : ℝ) (φ X K : ℝ → ℝ) (t : ℝ) (P : Packet lam M B φ X K t) (s : ℝ)
    (slope : HasDerivAt φ s (X t)) (level : φ (X t) = 0) (turning : K t = 0)
    (h0 : 0 < lam * (B + M) / 4) (h1 : lam * (B + M) / 4 < 1) :
    HasDerivAt (deriv X) (-(lam * s) * (2 - lam * M / 4 / (lam * (B + M) / 4))
      / (1 - lam * (B + M) / 4)) t := by
  have hR : toneShare lam M B (K t) (φ (X t)) = lam * (B + M) / 4 := by
    rw [turning, level, toneShare, cos_zero]; ring
  set R := lam * (B + M) / 4 with hRdef
  have hs : 0 < R * (1 - R) := mul_pos h0 (by linarith)
  have dφ : HasDerivAt (fun u => φ (X u)) (s * _) t := slope.comp t P.move.self_of_nhds
  have dK := P.turn.self_of_nhds
  have kick : deriv (fun x => tone lam M B (K t) (φ x)) (X t) = (4 * R - lam * M / 2) / √(R * (1 - R)) * s := by
    have h := hR; rw [level] at h
    have a := tone_slope lam M B (K t) (by rw [h]; exact h0) (by rw [h]; exact h1)
    rw [h, ← level] at a
    exact (a.comp (X t) slope).deriv
  rw [kick] at dK
  have dS : DifferentiableAt ℝ (fun u => toneShare lam M B (K u) (φ (X u))) t := by
    have d1 := dφ.differentiableAt
    have d2 := dK.differentiableAt
    have n : DifferentiableAt ℝ (fun u => lam * (B + 2 * (1 - cos (K u)) + M * (1 - 2 * φ (X u)))) t :=
      ((((d2.cos.const_sub 1).const_mul 2).const_add B).fun_add
        (((d1.const_mul 2).const_sub 1).const_mul M)).const_mul lam
    have m : DifferentiableAt ℝ (fun u => 4 * (1 - 4 * φ (X u))) t :=
      ((d1.const_mul 4).const_sub 1).const_mul 4
    exact n.fun_div m (by rw [level]; norm_num)
  have near0 : ∀ᶠ u in 𝓝 t, 0 < toneShare lam M B (K u) (φ (X u)) :=
    dS.continuousAt.eventually (lt_mem_nhds (by simpa only [hR] using h0))
  have near1 : ∀ᶠ u in 𝓝 t, toneShare lam M B (K u) (φ (X u)) < 1 :=
    dS.continuousAt.eventually (gt_mem_nhds (by simpa only [hR] using h1))
  have speed : deriv X =ᶠ[𝓝 t] fun u => sin (K u) * (lam / (2 * (1 - 4 * φ (X u))
      * √(toneShare lam M B (K u) (φ (X u)) * (1 - toneShare lam M B (K u) (φ (X u)))))) := by
    filter_upwards [P.move, near0, near1] with u m a b
    rw [m.deriv, (tone_speed lam M B (K u) (φ (X u)) a b).deriv]
  have dG : DifferentiableAt ℝ (fun u => lam / (2 * (1 - 4 * φ (X u))
      * √(toneShare lam M B (K u) (φ (X u)) * (1 - toneShare lam M B (K u) (φ (X u)))))) t := by
    have d1 := dφ.differentiableAt
    have d3 : DifferentiableAt ℝ (fun u => √(toneShare lam M B (K u) (φ (X u))
        * (1 - toneShare lam M B (K u) (φ (X u))))) t :=
      (dS.fun_mul (dS.const_sub 1)).sqrt (by simp only [hR]; exact hs.ne')
    have d4 : DifferentiableAt ℝ (fun u => 2 * (1 - 4 * φ (X u))) t :=
      ((d1.const_mul 4).const_sub 1).const_mul 2
    refine (differentiableAt_const lam).fun_div (d4.fun_mul d3) ?_
    rw [hR, level]
    have := (sqrt_pos.mpr hs).ne'
    simpa using this
  refine HasDerivAt.congr_of_eventuallyEq ?_ speed
  refine ((dK.sin).mul dG.hasDerivAt).congr_deriv ?_
  have hR0 := hR
  rw [turning, level] at hR0
  rw [turning, sin_zero, cos_zero, level, hR0]
  have q : √(R * (1 - R)) * √(R * (1 - R)) = R * (1 - R) := mul_self_sqrt hs.le
  have n := (sqrt_pos.mpr hs).ne'
  have r1 : 1 - R ≠ 0 := by linarith
  have r0 := h0.ne'
  rw [zero_mul, add_zero, one_mul, mul_zero, sub_zero, mul_one]
  calc _ = -(lam * s) * (2 * R - lam * M / 4) / (√(R * (1 - R)) * √(R * (1 - R))) := by
        field_simp; ring
    _ = _ := by rw [q]; field_simp

/-- Matter at rest falls with the slope of the potential. Its mass enters only through the truss
    correction λM/4. -/
theorem rest_matter_falls (lam M : ℝ) (φ X K : ℝ → ℝ) (t : ℝ) (P : Packet lam M 0 φ X K t) (s : ℝ)
    (slope : HasDerivAt φ s (X t)) (level : φ (X t) = 0) (turning : K t = 0)
    (h0 : 0 < lam * M / 4) (h1 : lam * M / 4 < 1) :
    HasDerivAt (deriv X) (-(lam * s) / (1 - lam * M / 4)) t := by
  have := fall_law lam M 0 φ X K t P s slope level turning (by rwa [zero_add]) (by rwa [zero_add])
  rw [zero_add, div_self h0.ne'] at this
  exact this.congr_deriv (by ring)

/-- Light crossing the slope falls twice as fast, up to its own truss correction. -/
theorem light_falls_double (lam B : ℝ) (φ X K : ℝ → ℝ) (t : ℝ) (P : Packet lam 0 B φ X K t) (s : ℝ)
    (slope : HasDerivAt φ s (X t)) (level : φ (X t) = 0) (turning : K t = 0)
    (h0 : 0 < lam * B / 4) (h1 : lam * B / 4 < 1) :
    HasDerivAt (deriv X) (-(2 * (lam * s)) / (1 - lam * B / 4)) t := by
  have := fall_law lam 0 B φ X K t P s slope level turning (by rwa [add_zero]) (by rwa [add_zero])
  rw [add_zero] at this
  exact this.congr_deriv (by ring)

/-- Everything falls alike, up to twice the truss correction. -/
theorem nearly_alike (a μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1 / 2) : |a / (1 - μ) - a| ≤ 2 * μ * |a| := by
  have hp : 0 < 1 - μ := by linarith
  have e : a / (1 - μ) - a = a * (μ / (1 - μ)) := by field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (div_nonneg h0 hp.le), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg a)
  rw [div_le_iff₀ hp]; nlinarith

end Falling

/-! ## §87 The wanderer

Found by an audit of the earlier sections: escape (§48), heat (§62) and the three dimensions of space
(§65) are one fact.

Let a walker hop at random from node to node, choosing each strut in proportion to its weight w. It
starts at the mass M and is lost when it reaches the edge of the region. Then, for a truss of any shape,

  depth of the well × total weight of the struts at the mass × chance of never coming back = 4πGM

(`well_depth`). Here `home n x` is the chance that the walker at x reaches the mass within n hops before
it is lost; `homing` is its limit.

* A mass can be escaped exactly when a walker starting there can get lost for good, however large the
  region (`escape_iff_lost`). Which trusses allow that is the subject of §89: three dimensions do, a
  plane does not. That is §65 without its assumption of round shells.
* The weight of the struts at the mass is also their entanglement, up to a constant (§9). So for a given
  mass, more entanglement makes a shallower well (`depth_from_entanglement`).
* The well has a bottom. In weak gravity a single node on a cubic truss of Planck-length struts cannot
  hold a quarter of a Planck mass without an escape speed above that of light (`node_mass_limit`).

A second fact came out of the same audit. Mass and perfect light exclude each other: the largest tick
number 1/3, at which light along a body diagonal has no lag, is allowed only if nothing has mass
(`mass_spoils_perfect_light`).

**What is known.** The link between walks, resistance and finite-energy flows is classical (Pólya 1921,
Nash-Williams 1959, Lyons 1983), and so is a ceiling on mass from discrete time (Jaroszkiewicz and
Norton 1997). The reading in terms of gravity was not found in a short search of the literature, which
is no proof that it is new. -/

section Wanderer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total weight of the struts at a node. -/
def grip (w : V → V → ℝ) (x : V) : ℝ := ∑ y, w x y

/-- One hop: the average over neighbours, each weighted by its strut. -/
noncomputable def hop (w : V → V → ℝ) (u : V → ℝ) (x : V) : ℝ := (∑ y, w x y * u y) / grip w x

/-- Chance that a walker at x reaches a within n hops, before it is lost at the edge. -/
noncomputable def home (w : V → V → ℝ) (a : V) (edge : Finset V) : ℕ → V → ℝ
  | 0, x => if x = a then 1 else 0
  | n + 1, x => if x = a then 1 else if x ∈ edge then 0 else hop w (home w a edge n) x

omit [DecidableEq V] in
theorem hop_mono (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (u v : V → ℝ) (h : ∀ x, u x ≤ v x) (x : V) :
    hop w u x ≤ hop w v x :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hw x y))
    (Finset.sum_nonneg fun y _ => hw x y)

omit [DecidableEq V] in
theorem hop_range (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (u : V → ℝ) (h : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (x : V) : 0 ≤ hop w u x ∧ hop w u x ≤ 1 := by
  have g : 0 ≤ grip w x := Finset.sum_nonneg fun y _ => hw x y
  refine ⟨div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hw x y) (h y).1) g, ?_⟩
  refine div_le_one_of_le₀ (Finset.sum_le_sum fun y _ => ?_) g
  exact mul_le_of_le_one_right (hw x y) (h y).2

theorem home_range (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (n : ℕ) (x : V) :
    0 ≤ home w a edge n x ∧ home w a edge n x ≤ 1 := by
  induction n generalizing x with
  | zero => unfold home; split_ifs <;> norm_num
  | succ n ih =>
    unfold home; split_ifs
    · norm_num
    · norm_num
    · exact hop_range w hw _ ih x

/-- More hops, more chance to get home. -/
theorem home_mono (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (x : V) :
    Monotone fun n => home w a edge n x := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing x with
  | zero =>
    by_cases h : x = a
    · simp [home, h]
    · simpa [home, h] using (home_range w hw a edge 1 x).1
  | succ n ih =>
    show home w a edge (n + 1) x ≤ home w a edge (n + 1 + 1) x
    rw [home, home]; split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact hop_mono w hw _ _ ih x

/-- Chance that a walker at x ever reaches a. -/
noncomputable def homing (w : V → V → ℝ) (a : V) (edge : Finset V) (x : V) : ℝ :=
  ⨆ n, home w a edge n x

theorem home_tendsto (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (x : V) :
    Tendsto (fun n => home w a edge n x) atTop (𝓝 (homing w a edge x)) :=
  tendsto_atTop_ciSup (home_mono w hw a edge x) ⟨1, by rintro _ ⟨n, rfl⟩; exact (home_range w hw a edge n x).2⟩

theorem homing_range (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (x : V) :
    0 ≤ homing w a edge x ∧ homing w a edge x ≤ 1 :=
  ⟨ge_of_tendsto' (home_tendsto w hw a edge x) fun n => (home_range w hw a edge n x).1,
    le_of_tendsto' (home_tendsto w hw a edge x) fun n => (home_range w hw a edge n x).2⟩

theorem homing_start (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) :
    homing w a edge a = 1 :=
  tendsto_nhds_unique (home_tendsto w hw a edge a)
    (tendsto_const_nhds.congr fun n => by cases n <;> simp [home])

theorem homing_edge (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (ha : a ∉ edge)
    (x : V) (hx : x ∈ edge) : homing w a edge x = 0 :=
  tendsto_nhds_unique (home_tendsto w hw a edge x)
    (tendsto_const_nhds.congr fun n => by
      have : x ≠ a := fun h => ha (h ▸ hx)
      cases n <;> simp [home, this, hx])

/-- Elsewhere the chance is the average of the chances next door. -/
theorem homing_hop (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (x : V)
    (hx : x ∉ edge) (hxa : x ≠ a) : homing w a edge x = hop w (homing w a edge) x := by
  refine tendsto_nhds_unique ((home_tendsto w hw a edge x).comp (tendsto_add_atTop_nat 1)) ?_
  have : Tendsto (fun n => hop w (home w a edge n) x) atTop (𝓝 (hop w (homing w a edge) x)) :=
    (tendsto_finsetSum _ fun y _ => (home_tendsto w hw a edge y).const_mul (w x y)).div_const _
  exact this.congr fun n => by simp [home, hx, hxa]

/-- Chance that a walker starting at a never comes back. -/
noncomputable def lost (w : V → V → ℝ) (a : V) (edge : Finset V) : ℝ := 1 - hop w (homing w a edge) a

theorem lost_range (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) :
    0 ≤ lost w a edge ∧ lost w a edge ≤ 1 := by
  have := hop_range w hw _ (homing_range w hw a edge) a
  exact ⟨by unfold lost; linarith, by unfold lost; linarith⟩

omit [DecidableEq V] in
theorem lap_hop (w : V → V → ℝ) (u : V → ℝ) (x : V) (hg : grip w x ≠ 0) :
    lap w u x = grip w x * (hop w u x - u x) := by
  rw [mul_sub, hop, mul_div_cancel₀ _ hg, lap, grip, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **The well and the wanderer.** On a truss of any shape, the depth of the well of a mass M at a,
    times the strut weight at a, times the chance that a random walker from a never returns, is 4πGM.
    The potential is measured from the edge. -/
theorem well_depth (G M : ℝ) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (a : V) (edge : Finset V) (ha : a ∉ edge) (hg : ∀ x, 0 < grip w x) (φ : V → ℝ)
    (rim : ∀ x ∈ edge, φ x = 0)
    (field : ∀ x, x ∉ edge → lap w φ x = 4 * π * G * if x = a then M else 0) :
    -φ a * grip w a * lost w a edge = 4 * π * G * M := by
  have green := lap_selfadjoint w hs (homing w a edge) φ
  have l : ∑ x, homing w a edge x * lap w φ x = 4 * π * G * M := by
    rw [Finset.sum_eq_single a]
    · rw [homing_start w hw, field a ha, ite_eq_left rfl, one_mul]
    · intro x _ hx
      by_cases he : x ∈ edge
      · rw [homing_edge w hw a edge ha x he, zero_mul]
      · rw [field x he, ite_eq_right hx]; ring
    · simp
  have r : ∑ x, φ x * lap w (homing w a edge) x = -φ a * grip w a * lost w a edge := by
    rw [Finset.sum_eq_single a]
    · rw [lap_hop w _ a (hg a).ne', homing_start w hw, lost]; ring
    · intro x _ hx
      by_cases he : x ∈ edge
      · rw [rim x he, zero_mul]
      · rw [lap_hop w _ x (hg x).ne', ← homing_hop w hw a edge x he hx]; ring
    · simp
  rw [← r, ← green, l]

/-- The well in terms of entanglement: the struts at the mass carry entropy s × weight (§9), so more
    entanglement makes a shallower well. -/
theorem depth_from_entanglement (G M s : ℝ) (hs0 : 0 < s) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (a : V) (edge : Finset V) (ha : a ∉ edge) (hg : ∀ x, 0 < grip w x)
    (hl : 0 < lost w a edge) (φ : V → ℝ) (rim : ∀ x ∈ edge, φ x = 0)
    (field : ∀ x, x ∉ edge → lap w φ x = 4 * π * G * if x = a then M else 0) :
    -φ a = 4 * π * G * M * s / ((s * grip w a) * lost w a edge) := by
  have h := well_depth G M w hw hs a edge ha hg φ rim field
  have := hg a
  rw [eq_div_iff (by positivity), ← h]; ring

/-- Mass on one node: where the escape speed stays below c, the mass is at most W c²/(8πG). -/
theorem node_mass_bound (G M c : ℝ) (hG : 0 < G) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (a : V) (edge : Finset V) (ha : a ∉ edge) (hg : ∀ x, 0 < grip w x)
    (φ : V → ℝ) (rim : ∀ x ∈ edge, φ x = 0)
    (field : ∀ x, x ∉ edge → lap w φ x = 4 * π * G * if x = a then M else 0)
    (slow : 2 * -φ a ≤ c ^ 2) : M ≤ grip w a * c ^ 2 / (8 * π * G) := by
  have h := well_depth G M w hw hs a edge ha hg φ rim field
  have g := hg a
  obtain ⟨l0, l1⟩ := lost_range w hw a edge
  have hπ := pi_pos
  rw [le_div_iff₀ (by positivity)]
  have b : 2 * -φ a * (grip w a * lost w a edge) ≤ c ^ 2 * (grip w a * lost w a edge) :=
    mul_le_mul_of_nonneg_right slow (by positivity)
  have b2 : c ^ 2 * (grip w a * lost w a edge) ≤ c ^ 2 * (grip w a * 1) := by gcongr
  nlinarith

/-- A node with six struts of Planck length and Planck area holds less than a quarter of a Planck mass
    √(ħc/G), if its escape speed stays below c in weak gravity. -/
theorem node_mass_limit (K : Consts) (M : ℝ) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (a : V) (edge : Finset V) (ha : a ∉ edge) (hg : ∀ x, 0 < grip w x)
    (six : grip w a = 6 * lp K) (φ : V → ℝ) (rim : ∀ x ∈ edge, φ x = 0)
    (field : ∀ x, x ∉ edge → lap w φ x = 4 * π * K.G * if x = a then M else 0)
    (slow : 2 * -φ a ≤ K.c ^ 2) : M < √(K.ħ * K.c / K.G) / 4 := by
  have hc := K.c_pos
  have hG := K.G_pos
  have hh := K.ħ_pos
  have b := node_mass_bound K.G M K.c hG w hw hs a edge ha hg φ rim field slow
  have e : lp K * K.c ^ 2 / K.G = √(K.ħ * K.c / K.G) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by have := lp_pos K; positivity)]
    have := lp_sq K
    rw [show lp K * K.c ^ 2 / K.G * (lp K * K.c ^ 2 / K.G) = lp K ^ 2 * K.c ^ 4 / K.G ^ 2 by ring,
      this, lp2]
    field_simp
  rw [six, show 6 * lp K * K.c ^ 2 / (8 * π * K.G) = lp K * K.c ^ 2 / K.G * (3 / (4 * π)) by
    field_simp; ring, e] at b
  have p : 0 < √(K.ħ * K.c / K.G) := by positivity
  refine b.trans_lt ?_
  rw [div_eq_mul_inv _ (4 : ℝ)]
  refine mul_lt_mul_of_pos_left ?_ p
  rw [div_lt_iff₀ (by positivity)]
  linarith [pi_gt_three]

end Wanderer

/-- **Escape and the lost walker.** Take larger and larger regions around a mass, of any shape. The
    energy needed to leave stays bounded exactly when the chance of getting lost stays above some
    p > 0. -/
theorem escape_iff_lost (G M W : ℝ) (hG : 0 < G) (hM : 0 < M) (hW : 0 < W) (V : ℕ → Type*)
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (w : ∀ n, V n → V n → ℝ)
    (hw : ∀ n x y, 0 ≤ w n x y) (hs : ∀ n x y, w n x y = w n y x) (a : ∀ n, V n)
    (edge : ∀ n, Finset (V n)) (ha : ∀ n, a n ∉ edge n) (hg : ∀ n x, 0 < grip (w n) x)
    (same : ∀ n, grip (w n) (a n) = W) (φ : ∀ n, V n → ℝ) (rim : ∀ n, ∀ x ∈ edge n, φ n x = 0)
    (field : ∀ n x, x ∉ edge n → lap (w n) (φ n) x = 4 * π * G * if x = a n then M else 0) :
    (∃ D, ∀ n, -φ n (a n) ≤ D) ↔ ∃ p > 0, ∀ n, p ≤ lost (w n) (a n) (edge n) := by
  have hc : 0 < 4 * π * G * M := by have := pi_pos; positivity
  have h : ∀ n, -φ n (a n) * W * lost (w n) (a n) (edge n) = 4 * π * G * M := fun n => by
    rw [← same n]; exact well_depth G M (w n) (hw n) (hs n) _ _ (ha n) (hg n) _ (rim n) (field n)
  have l0 : ∀ n, 0 ≤ lost (w n) (a n) (edge n) := fun n => (lost_range _ (hw n) _ _).1
  constructor
  · rintro ⟨D, hD⟩
    have hD1 : 0 < |D| + 1 := by positivity
    refine ⟨4 * π * G * M / ((|D| + 1) * W), by positivity, fun n => ?_⟩
    rw [div_le_iff₀ (by positivity), ← h n]
    have : -φ n (a n) ≤ |D| + 1 := (hD n).trans ((le_abs_self D).trans (by linarith))
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hW.le (l0 n))
    linarith
  · rintro ⟨p, hp, hl⟩
    refine ⟨4 * π * G * M / (W * p), fun n => ?_⟩
    rw [le_div_iff₀ (by positivity), ← h n]
    have d : 0 ≤ -φ n (a n) := by
      by_contra hn
      have := mul_nonneg hW.le (l0 n)
      have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hn).le this
      linarith [h n]
    have := mul_le_mul_of_nonneg_left (hl n) (mul_nonneg d hW.le)
    linarith

/-! ### Mass and perfect light -/

/-- With squared mass M, every wave on a cubic truss has a real tone iff λ(12 + M) ≤ 4. -/
theorem massive_tick_limit (lam M : ℝ) (hl : 0 < lam) :
    (∀ θ : Fin 3 → ℝ, lam * (∑ i, sin (θ i / 2) ^ 2 + M / 4) ≤ 1) ↔ M ≤ 4 * (1 / lam - 3) := by
  have e : M ≤ 4 * (1 / lam - 3) ↔ lam * (3 + M / 4) ≤ 1 := by
    rw [show 4 * (1 / lam - 3) = (4 - 12 * lam) / lam by field_simp; ring, le_div_iff₀ hl]
    constructor <;> intro h <;> linarith
  rw [e]
  constructor
  · intro h; simpa using h fun _ => π
  · intro h θ
    have : ∑ i, sin (θ i / 2) ^ 2 ≤ 3 :=
      (Finset.sum_le_sum fun i _ => sin_sq_le_one (θ i / 2)).trans (by simp)
    exact (mul_le_mul_of_nonneg_left (by linarith) hl.le).trans h

/-- **Mass spoils perfect light.** Light along a body diagonal lags by the factor 1/3 − λ (§68). If
    anything has mass, every wave being stable, that lag is at least λM/12: it cannot vanish. -/
theorem mass_spoils_perfect_light (lam M : ℝ) (hl : 0 < lam) (hM : 0 < M)
    (stable : ∀ θ : Fin 3 → ℝ, lam * (∑ i, sin (θ i / 2) ^ 2 + M / 4) ≤ 1) :
    lam * M / 12 ≤ 1 / 3 - lam ∧ lam < 1 / 3 := by
  have h := stable fun _ => π
  simp at h
  have : 0 < lam * M := mul_pos hl hM
  constructor <;> linarith

/-! ## §88 Five laws for any shape

These hold whatever the truss looks like: crystal, rough, curved or with wormholes.

* **Gravity is the chance of finding the mass** (`well_exists`). The potential at a place is that at the
  mass times the chance that a walker from the place gets to the mass before it is lost.
* **Gravity counts visits** (`gravity_counts_visits`). The potential at a place is 4πGM times the mean
  number of times a walker from the mass passes there, divided by the strut weight of the place.
* **Action equals reaction** (`action_reaction`). For masses at rest, the energy of the second in the
  field of the first is that of the first in the field of the second.
* **Entanglement makes wells shallower** (`more_struts_shallower`). Adding or strengthening struts
  anywhere, a wormhole included, never deepens the well of a given mass. So entanglement can free a
  mass but never trap it (`struts_never_trap`).
* **Merging counts nodes** (`merging_counts_nodes`). Take the energy released when two equal masses m on
  neighbouring nodes move onto one of them, averaged over which one. Added up over all struts, each
  counted with its weight, it is 2πGm² times the number of nodes inside the edge, whatever the shape.

It also turns out that the truss correction to falling in §86 is a function of the tone alone: matter
falls faster by 1/cos² of half its phase per tick (`fall_by_tone`).

**What is known.** As facts about electrical networks these are classical: Green's function and visits,
reciprocity, Rayleigh's monotonicity law and Foster's theorem (1949). Here they are read as laws of
gravity, in the weak-field rule of §9b, with the potential measured from the edge of the region. -/

section AnyShape

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- φ is the field of a mass M at a, measured from the edge. -/
structure Well (G M : ℝ) (w : V → V → ℝ) (edge : Finset V) (a : V) (φ : V → ℝ) : Prop where
  rim : ∀ x ∈ edge, φ x = 0
  field : ∀ x, x ∉ edge → lap w φ x = 4 * π * G * if x = a then M else 0

/-- Testing the field of a mass with any function that vanishes at the edge. -/
theorem Well.test {G M : ℝ} {w : V → V → ℝ} {edge : Finset V} {a : V} {φ : V → ℝ}
    (h : Well G M w edge a φ) (ha : a ∉ edge) (u : V → ℝ) (hu : ∀ x ∈ edge, u x = 0) :
    ∑ x, u x * lap w φ x = 4 * π * G * M * u a := by
  rw [Finset.sum_eq_single a]
  · rw [h.field a ha, ite_eq_left rfl]; ring
  · intro x _ hx
    by_cases he : x ∈ edge
    · rw [hu x he, zero_mul]
    · rw [h.field x he, ite_eq_right hx]; ring
  · simp

/-- **Gravity is the chance of finding the mass.** The potential at x is that at the mass times the chance
    that a walker from x gets there. This is a field of the mass M, so wells exist. -/
theorem well_exists (G M : ℝ) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hg : ∀ x, 0 < grip w x)
    (edge : Finset V) (a : V) (ha : a ∉ edge) (hl : 0 < lost w a edge) :
    Well G M w edge a fun x => -(4 * π * G * M / (grip w a * lost w a edge)) * homing w a edge x := by
  set k := -(4 * π * G * M / (grip w a * lost w a edge)) with hk
  have l : ∀ x, lap w (fun y => k * homing w a edge y) x = k * lap w (homing w a edge) x := fun x => by
    rw [lap, lap, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  refine ⟨fun x hx => by rw [homing_edge w hw a edge ha x hx, mul_zero], fun x hx => ?_⟩
  rw [l, lap_hop w _ x (hg x).ne']
  by_cases h : x = a
  · subst h
    have := (hg x).ne'
    have := hl.ne'
    rw [homing_start w hw, ite_eq_left rfl,
      show hop w (homing w x edge) x - 1 = -lost w x edge by rw [lost]; ring, hk]
    field_simp
  · rw [← homing_hop w hw a edge x hx h, ite_eq_right h]; ring

/-- **Gravity counts visits.** A walker from the mass at a reaches b with chance `homing w b edge a`, and
    once there passes it 1/`lost` times on average. -/
theorem gravity_counts_visits (G M : ℝ) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (hg : ∀ x, 0 < grip w x) (edge : Finset V) (a b : V) (ha : a ∉ edge)
    (hb : b ∉ edge) (φ : V → ℝ) (h : Well G M w edge a φ) :
    -φ b * grip w b * lost w b edge = 4 * π * G * M * homing w b edge a := by
  rw [← h.test ha (homing w b edge) fun x => homing_edge w hw b edge hb x,
    lap_selfadjoint w hs (homing w b edge) φ, Finset.sum_eq_single b]
  · rw [lap_hop w _ b (hg b).ne', homing_start w hw, lost]; ring
  · intro x _ hx
    by_cases he : x ∈ edge
    · rw [h.rim x he, zero_mul]
    · rw [lap_hop w _ x (hg x).ne', ← homing_hop w hw b edge x he hx]; ring
  · simp

/-- **Action equals reaction**, for masses at rest on a truss of any shape. -/
theorem action_reaction (G M m : ℝ) (hG : G ≠ 0) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (edge : Finset V) (a b : V) (ha : a ∉ edge) (hb : b ∉ edge) (φ ψ : V → ℝ)
    (h : Well G M w edge a φ) (k : Well G m w edge b ψ) : m * φ b = M * ψ a := by
  have e := lap_selfadjoint w hs ψ φ
  rw [h.test ha ψ k.rim, k.test hb φ h.rim] at e
  have : 4 * π * G ≠ 0 := by have := pi_pos; positivity
  exact mul_left_cancel₀ this (by linarith)

omit [DecidableEq V] in
/-- Strut energy as a sum over struts, never negative. -/
theorem energy_squares (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (φ : V → ℝ) :
    -∑ x, φ x * lap w φ x = (∑ x, ∑ y, w x y * (φ y - φ x) ^ 2) / 2 := by
  have e : ∑ x, φ x * lap w φ x = ∑ x, ∑ y, w x y * (φ x * (φ y - φ x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have f : ∑ x, ∑ y, w x y * (φ x * (φ y - φ x)) = ∑ x, ∑ y, w x y * (φ y * (φ x - φ y)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs]
  have g : ∑ x, ∑ y, w x y * (φ y - φ x) ^ 2
      = -(∑ x, ∑ y, w x y * (φ x * (φ y - φ x))) - ∑ x, ∑ y, w x y * (φ y * (φ x - φ y)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, g, ← f]; ring

/-- **More entanglement, shallower wells.** Strengthen struts or add new ones anywhere (w ≤ w'): the
    well of the same mass does not get deeper. -/
theorem more_struts_shallower (G M : ℝ) (hG : 0 < G) (hM : 0 < M) (w w' : V → V → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) (hs' : ∀ x y, w' x y = w' y x)
    (more : ∀ x y, w x y ≤ w' x y) (edge : Finset V) (a : V) (ha : a ∉ edge) (φ φ' : V → ℝ)
    (h : Well G M w edge a φ) (h' : Well G M w' edge a φ') : -φ' a ≤ -φ a := by
  have hc : 0 < 4 * π * G * M := by have := pi_pos; positivity
  have e1 := energy_squares w hs (fun x => φ x - φ' x)
  have l : ∀ x, lap w (fun y => φ y - φ' y) x = lap w φ x - lap w φ' x := fun x => by
    simp only [lap, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have p : 0 ≤ (∑ x, ∑ y, w x y * ((φ y - φ' y) - (φ x - φ' x)) ^ 2) / 2 :=
    div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hw x y) (sq_nonneg _)) (by norm_num)
  have t : ∑ x, (φ x - φ' x) * lap w (fun y => φ y - φ' y) x
      = ∑ x, φ x * lap w φ x - 2 * ∑ x, φ' x * lap w φ x + ∑ x, φ' x * lap w φ' x := by
    have s := lap_selfadjoint w hs φ φ'
    have : ∑ x, (φ x - φ' x) * lap w (fun y => φ y - φ' y) x
        = ∑ x, φ x * lap w φ x - ∑ x, φ' x * lap w φ x - ∑ x, φ x * lap w φ' x
          + ∑ x, φ' x * lap w φ' x := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [l]; ring
    rw [this, s]; ring
  rw [t, h.test ha φ h.rim, h.test ha φ' h'.rim] at e1
  have q : -∑ x, φ' x * lap w φ' x ≤ -∑ x, φ' x * lap w' φ' x := by
    rw [energy_squares w hs, energy_squares w' hs']
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (more x y) (sq_nonneg _)
  rw [h'.test ha φ' h'.rim] at q
  have : 0 ≤ 4 * π * G * M * (φ' a - φ a) := by linarith
  linarith [nonneg_of_mul_nonneg_right this hc]

/-- Energy released when masses m at neighbours x and y move onto one of them, averaged over which. The
    field at y of a unit mass at x is g x y. -/
noncomputable def merging (m : ℝ) (g : V → V → ℝ) (x y : V) : ℝ :=
  m ^ 2 / 2 * (g x x + g y y + g x y + g y x) - (2 * m ^ 2 * g x x + 2 * m ^ 2 * g y y) / 2

/-- **Merging counts nodes.** The sum is over ordered pairs, so each strut is halved. -/
theorem merging_counts_nodes (G m : ℝ) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (edge : Finset V)
    (g : V → V → ℝ) (h : ∀ x, x ∉ edge → Well G 1 w edge x (g x)) (h0 : ∀ x ∈ edge, ∀ y, g x y = 0) :
    (∑ x, ∑ y, w x y * merging m g x y) / 2 = 2 * π * G * m ^ 2 * (edgeᶜ).card := by
  have one : ∑ x, lap w (g x) x = 4 * π * G * (edgeᶜ).card := by
    rw [← Finset.sum_add_sum_compl edge, Finset.sum_eq_zero, zero_add,
      Finset.sum_congr rfl fun x hx => ?_, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [(h x (Finset.mem_compl.mp hx)).field x (Finset.mem_compl.mp hx), ite_eq_left rfl, mul_one]
    · exact fun x hx => by simp [lap, h0 x hx]
  have two : ∑ x, ∑ y, w x y * (g y x - g y y) = ∑ x, lap w (g x) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs]
  have split : ∑ x, ∑ y, w x y * merging m g x y
      = m ^ 2 / 2 * (∑ x, lap w (g x) x + ∑ x, ∑ y, w x y * (g y x - g y y)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lap, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [merging]; ring
  rw [split, two, one]; ring

end AnyShape

/-- **Entanglement never traps.** If a mass can be escaped, it still can after struts are added. -/
theorem struts_never_trap (G M : ℝ) (hG : 0 < G) (hM : 0 < M) (V : ℕ → Type*) [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (w w' : ∀ n, V n → V n → ℝ) (hw : ∀ n x y, 0 ≤ w n x y)
    (hs : ∀ n x y, w n x y = w n y x) (hs' : ∀ n x y, w' n x y = w' n y x)
    (more : ∀ n x y, w n x y ≤ w' n x y) (edge : ∀ n, Finset (V n)) (a : ∀ n, V n)
    (ha : ∀ n, a n ∉ edge n) (φ φ' : ∀ n, V n → ℝ) (h : ∀ n, Well G M (w n) (edge n) (a n) (φ n))
    (h' : ∀ n, Well G M (w' n) (edge n) (a n) (φ' n)) (free : ∃ D, ∀ n, -φ n (a n) ≤ D) :
    ∃ D, ∀ n, -φ' n (a n) ≤ D :=
  free.imp fun _ hD n => (more_struts_shallower G M hG hM (w n) (w' n) (hw n) (hs n) (hs' n) (more n)
    (edge n) (a n) (ha n) (φ n) (φ' n) (h n) (h' n)).trans (hD n)

/-- The truss correction to falling, by the tone ω of matter at rest: 1 − λM/4 = cos²(ω/2). -/
theorem fall_by_tone (lam M : ℝ) (h0 : 0 ≤ lam * M / 4) (h1 : lam * M / 4 ≤ 1) :
    1 - lam * M / 4 = cos (tone lam M 0 0 0 / 2) ^ 2 := by
  have e : toneShare lam M 0 0 0 = lam * M / 4 := by rw [toneShare, cos_zero]; ring
  rw [cos_sq, mul_div_cancel₀ _ (two_ne_zero' ℝ), tone, e, cos_arccos (by linarith) (by linarith)]
  ring

/-! ## §89 One corner of space sets you free

§65 found that masses can be escaped only in three or more dimensions, but it assumed round shells. Here
the truss may have any shape.

* **A corner is enough** (`corner_frees`). If a truss contains one corner of ordinary three-dimensional
  space, the nodes (x, y, z) with x, y, z ≥ 0 and struts of weight at least k, then the well of a mass M
  at the tip is at most 16πGM/k deep, whatever else is attached. The region ends where the corner reaches
  a level N, and the bound is the same for every N.
* **Flatland is a trap** (`flat_traps`). If the struts from each layer to the next weigh at most κ(n + 1)
  in total, as in a plane, the well gets deeper without limit as the region grows.

The proof of the first is a story about water. Pour one litre a second in at the tip. At the node
(x, y, z) on level n = x + y + z let it run on in the three directions in the ratio x+1 : y+1 : z+1. Then
every node of a level gets the same share (`level_step`). The levels have 1, 3, 6, 10, … nodes, the
triangular numbers, and the cost of the flow is at most the sum of their reciprocals,
1 + 1/3 + 1/6 + 1/10 + … = 2. In a plane the levels have 1, 2, 3, … nodes, and 1 + 1/2 + 1/3 + … has no
limit. That is the whole difference between two and three dimensions.

**What is known.** This is Pólya's theorem (1921) in the language of gravity. The flow comes from a known
proof with Pólya's urn, and the layer bound is that of Nash-Williams (1959). That a square lattice has
layers of this kind (8n + 4 struts) is simple counting, not done in Lean. -/

section ThreeDimensions

/-! ### Water on the corner -/

/-- Level n of the corner: the nodes with x + y + z = n. -/
def level (n : ℕ) : Finset (Fin 3 → ℕ) := Finset.piAntidiag Finset.univ n

theorem mem_level (n : ℕ) (v : Fin 3 → ℕ) : v ∈ level n ↔ ∑ i, v i = n := by
  simp [level, Finset.mem_piAntidiag]

/-- One step in direction i. -/
def onto (v : Fin 3 → ℕ) (i : Fin 3) : Fin 3 → ℕ := v + Pi.single i 1

theorem onto_sum (v : Fin 3 → ℕ) (i : Fin 3) : ∑ j, onto v i j = ∑ j, v j + 1 := by
  simp [onto, Finset.sum_add_distrib]

/-- Each node receives from below in proportion to its coordinates. -/
theorem level_shift (n : ℕ) (F : (Fin 3 → ℕ) → ℝ) (i : Fin 3) :
    ∑ v ∈ level n, ((v i : ℝ) + 1) * F (onto v i) = ∑ u ∈ level (n + 1), (u i : ℝ) * F u := by
  refine Finset.sum_of_injOn (fun v => onto v i) (fun v _ v' _ h => add_right_cancel h) ?_ ?_ ?_
  · intro v hv
    have := (mem_level n v).mp hv
    exact (mem_level _ _).mpr (by rw [onto_sum, this])
  · intro u hu hn
    by_cases h : u i = 0
    · simp [h]
    · refine absurd ?_ hn
      have e : onto (u - Pi.single i 1) i = u := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [onto]; omega
        · simp [onto, hj]
      refine ⟨u - Pi.single i 1, ?_, e⟩
      have a := onto_sum (u - Pi.single i 1) i
      rw [e, (mem_level _ _).mp hu] at a
      exact (mem_level _ _).mpr (by omega)
  · intro v _; simp [onto]

theorem level_shift_all (n : ℕ) (F : (Fin 3 → ℕ) → ℝ) :
    ∑ v ∈ level n, ∑ i, ((v i : ℝ) + 1) * F (onto v i) = (n + 1) * ∑ u ∈ level (n + 1), F u := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => level_shift n F i, Finset.sum_comm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have : ∑ i, (u i : ℝ) = n + 1 := by exact_mod_cast (mem_level _ _).mp hu
  rw [← Finset.sum_mul, this]

theorem level_weight (n : ℕ) (v : Fin 3 → ℕ) (hv : v ∈ level n) : ∑ i, ((v i : ℝ) + 1) = n + 3 := by
  have : ∑ i, (v i : ℝ) = n := by exact_mod_cast (mem_level _ _).mp hv
  rw [Finset.sum_add_distrib, this]; simp

/-- Level n has (n + 1)(n + 2)/2 nodes, a triangular number. -/
theorem level_card (n : ℕ) : ((level n).card : ℝ) = (n + 1) * (n + 2) / 2 := by
  induction n with
  | zero =>
    have : level 0 = {0} := by
      ext v; rw [mem_level]; simp [funext_iff]
    simp [this]
  | succ n ih =>
    have h := level_shift_all n fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
    rw [Finset.sum_congr rfl fun v hv => level_weight n v hv, Finset.sum_const, nsmul_eq_mul, ih] at h
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    exact mul_left_cancel₀ this (by linarith)

/-- Water in the strut from v in direction i, on level n. -/
noncomputable def water (n : ℕ) (v : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  ((v i : ℝ) + 1) / ((n + 3) * ((n + 1) * (n + 2) / 2))

/-- **Every node of a level gets the same share**: carried by the water, the mean of any function F moves
    from one level to the next. -/
theorem level_step (n : ℕ) (F : (Fin 3 → ℕ) → ℝ) :
    ∑ v ∈ level n, ∑ i, water n v i * (F (onto v i) - F v)
      = (∑ u ∈ level (n + 1), F u) / (level (n + 1)).card - (∑ v ∈ level n, F v) / (level n).card := by
  have a : ∑ v ∈ level n, ∑ i, ((v i : ℝ) + 1) * F v = (n + 3) * ∑ v ∈ level n, F v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv => by rw [← Finset.sum_mul, level_weight n v hv]
  have e : ∑ v ∈ level n, ∑ i, water n v i * (F (onto v i) - F v)
      = ((n + 1) * ∑ u ∈ level (n + 1), F u - (n + 3) * ∑ v ∈ level n, F v)
        / ((n + 3) * ((n + 1) * (n + 2) / 2)) := by
    rw [← level_shift_all, ← a, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [water]; ring
  rw [e, level_card, level_card]
  push_cast
  field_simp
  ring

/-- The cost of the water on level n is at most one over the number of nodes there. -/
theorem water_cost (n : ℕ) : ∑ v ∈ level n, ∑ i, water n v i ^ 2 ≤ 2 * (1 / (n + 1) - 1 / (n + 2)) := by
  have each : ∀ v ∈ level n, ∑ i, water n v i ^ 2 ≤ 1 / (((n : ℝ) + 1) * (n + 2) / 2) ^ 2 := fun v hv => by
    have s := level_weight n v hv
    have b : ∑ i, ((v i : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 3) ^ 2 := by
      rw [← s]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity
    have : ∑ i, water n v i ^ 2 = (∑ i, ((v i : ℝ) + 1) ^ 2) / (((n : ℝ) + 3) * ((n + 1) * (n + 2) / 2)) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [water, div_pow]
    rw [this, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ ((n + 1) * (n + 2) / 2 : ℝ) ^ 2)]
  refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, level_card]
  field_simp
  ring

/-- 1 + 1/3 + 1/6 + 1/10 + … never passes 2. -/
theorem triangular_sum (N : ℕ) : ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + 1) - 1 / (n + 2)) ≤ 2 := by
  have : ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + 1) - 1 / (n + 2)) = 2 - 2 / (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  rw [this]
  have : (0 : ℝ) ≤ 2 / (N + 1) := by positivity
  linarith

/-! ### Escape -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The water's nodes below level N. -/
def below (N : ℕ) : Finset ((_ : ℕ) × (_ : Fin 3 → ℕ) × Fin 3) :=
  (Finset.range N).sigma fun n => (level n).sigma fun _ => Finset.univ

/-- **One corner of space sets you free.** ι places the corner, up to level N, in a truss of any shape; its
    last level lies on the edge. The depth of the well at the tip does not depend on N. -/
theorem corner_frees (G M k : ℝ) (hG : 0 < G) (hM : 0 < M) (hk : 0 < k) (w : V → V → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) (edge : Finset V) (N : ℕ)
    (ι : (Fin 3 → ℕ) → V) (place : ∀ u v, ∑ i, u i ≤ N → ∑ i, v i ≤ N → ι u = ι v → u = v)
    (struts : ∀ v i, ∑ j, v j < N → k ≤ w (ι v) (ι (onto v i)))
    (last : ∀ v, ∑ i, v i = N → ι v ∈ edge) (tip : ι 0 ∉ edge) (φ : V → ℝ)
    (h : Well G M w edge (ι 0) φ) : -φ (ι 0) ≤ 16 * π * G * M / k := by
  have hc : 0 < 4 * π * G * M := by have := pi_pos; positivity
  set D := -φ (ι 0) with hD
  let p : ((_ : ℕ) × (_ : Fin 3 → ℕ) × Fin 3) → V × V := fun s => (ι s.2.1, ι (onto s.2.1 s.2.2))
  let dφ : ((_ : ℕ) × (_ : Fin 3 → ℕ) × Fin 3) → ℝ := fun s => φ (p s).2 - φ (p s).1
  -- what the water carries down is the whole depth
  have carried : ∑ s ∈ below N, water s.1 s.2.1 s.2.2 * dφ s = D := by
    have tele : ∀ m, ∑ n ∈ Finset.range m, ∑ v ∈ level n, ∑ i, water n v i * (φ (ι (onto v i)) - φ (ι v))
        = (∑ u ∈ level m, φ (ι u)) / (level m).card - φ (ι 0) := fun m => by
      induction m with
      | zero =>
        have : level 0 = {0} := by ext v; rw [mem_level]; simp [funext_iff]
        simp [this]
      | succ m ih => rw [Finset.sum_range_succ, ih, level_step m fun v => φ (ι v)]; ring
    have z : ∑ u ∈ level N, φ (ι u) = 0 :=
      Finset.sum_eq_zero fun u hu => h.rim _ (last u ((mem_level _ _).mp hu))
    have := tele N
    rw [z, zero_div, zero_sub] at this
    rw [hD, ← this, below, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun n _ => by rw [Finset.sum_sigma]
  have cost : ∑ s ∈ below N, water s.1 s.2.1 s.2.2 ^ 2 ≤ 2 := by
    rw [below, Finset.sum_sigma]
    refine (Finset.sum_le_sum fun n _ => ?_).trans (triangular_sum N)
    rw [Finset.sum_sigma]; exact water_cost n
  -- the struts of the corner hold part of the energy of the field
  have energy : k * ∑ s ∈ below N, dφ s ^ 2 ≤ 2 * (4 * π * G * M * D) := by
    have e := energy_squares w hs φ
    rw [h.test tip φ h.rim] at e
    have lev : ∀ s ∈ below N, ∑ j, s.2.1 j = s.1 ∧ s.1 < N := fun s hs => by
      simp only [below, Finset.mem_sigma, Finset.mem_range, mem_level] at hs; exact ⟨hs.2.1, hs.1⟩
    have inj : Set.InjOn p (below N) := by
      rintro ⟨n, v, i⟩ hs ⟨n', v', i'⟩ hs' e
      obtain ⟨a, b⟩ := lev _ hs
      obtain ⟨a', b'⟩ := lev _ hs'
      simp only [p, Prod.mk.injEq] at e a a' b b'
      obtain rfl := place v v' (by omega) (by omega) e.1
      have := place _ _ (by rw [onto_sum]; omega) (by rw [onto_sum]; omega) e.2
      have ii : i = i' := by
        by_contra ne
        have := congrFun this i
        simp [onto, ne] at this
      subst ii; subst a; subst a'; rfl
    calc k * ∑ s ∈ below N, dφ s ^ 2
        ≤ ∑ s ∈ below N, w (p s).1 (p s).2 * (φ (p s).2 - φ (p s).1) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          obtain ⟨a, b⟩ := lev s hs
          exact struts _ _ (by omega)
      _ = ∑ q ∈ (below N).image p, w q.1 q.2 * (φ q.2 - φ q.1) ^ 2 := 
          (Finset.sum_image (f := fun q : V × V => w q.1 q.2 * (φ q.2 - φ q.1) ^ 2) inj).symm
      _ ≤ ∑ q : V × V, w q.1 q.2 * (φ q.2 - φ q.1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ =>
            mul_nonneg (hw _ _) (sq_nonneg _)
      _ = 2 * (4 * π * G * M * D) := by rw [Fintype.sum_prod_type]; rw [hD]; linarith
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (below N) (fun s => water s.1 s.2.1 s.2.2) dφ
  rw [carried] at cs
  have e0 : 0 ≤ ∑ s ∈ below N, dφ s ^ 2 := Finset.sum_nonneg fun s _ => sq_nonneg _
  have c2 : D ^ 2 ≤ 2 * ∑ s ∈ below N, dφ s ^ 2 := cs.trans (mul_le_mul_of_nonneg_right cost e0)
  have c3 : k * D ^ 2 ≤ 4 * (4 * π * G * M) * D := by nlinarith
  rw [le_div_iff₀ hk]
  by_contra no
  push Not at no
  have dp : 0 < D := by
    by_contra hn
    have : D * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hk.le
    linarith
  nlinarith

/-! ### Flatland -/

/-- Layers make a well deep. Every node has a layer, struts join only equal or neighbouring layers, and
    those from layer n to n + 1 weigh C n in total. Then the well is at least 4πGM Σ 1/C n deep. -/
theorem layers_deepen (G M : ℝ) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (edge : Finset V) (a : V) (ha : a ∉ edge) (N : ℕ) (layer : V → ℕ) (start : layer a = 0)
    (rim : ∀ x ∈ edge, N ≤ layer x) (near : ∀ x y, w x y ≠ 0 → layer y ≤ layer x + 1)
    (C : ℕ → ℝ) (hC : ∀ n, 0 < C n)
    (total : ∀ n < N, ∑ x, ∑ y, (if layer x = n ∧ layer y = n + 1 then w x y else 0) ≤ C n)
    (φ : V → ℝ) (h : Well G M w edge a φ) (deep : 0 < 4 * π * G * M) :
    4 * π * G * M * ∑ n ∈ Finset.range N, 1 / C n ≤ -φ a := by
  let c := 4 * π * G * M
  let R := ∑ n ∈ Finset.range N, 1 / C n
  let ψ : V → ℝ := fun x => ∑ n ∈ Finset.range N, if layer x ≤ n then 1 / C n else 0
  have ψa : ψ a = R := by simp [ψ, R, start]
  have ψrim : ∀ x ∈ edge, ψ x = 0 := fun x hx =>
    Finset.sum_eq_zero fun n hn => ite_eq_right (by have := rim x hx; have := Finset.mem_range.mp hn; omega)
  -- squared step of ψ along a strut
  have up : ∀ x y, w x y * (ψ y - ψ x) ^ 2 = ∑ n ∈ Finset.range N,
      ((if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2
        + (if layer y = n ∧ layer x = n + 1 then w y x else 0) / C n ^ 2) := fun x y => by
    by_cases h0 : w x y = 0
    · rw [h0, zero_mul, eq_comm]
      exact Finset.sum_eq_zero fun n _ => by simp [hs y x, h0]
    have l1 := near x y h0
    have l2 := near y x (by rwa [hs])
    have gap : ∀ x y : V, layer y = layer x + 1 → ψ x - ψ y
        = if layer x < N then 1 / C (layer x) else 0 := fun x y e => by
      simp only [ψ, ← Finset.sum_sub_distrib]
      rw [show (if layer x < N then 1 / C (layer x) else 0)
        = ∑ n ∈ Finset.range N, if n = layer x then 1 / C n else 0 by simp]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : n = layer x
      · subst h1; simp [e]
      · by_cases h2 : layer x ≤ n
        · have : layer y ≤ n := by omega
          simp [h1, h2, this]
        · have : ¬ layer y ≤ n := by omega
          simp [h1, h2, this]
    have pick : ∀ x y : V, layer y = layer x + 1 → ∑ n ∈ Finset.range N,
        (if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2
          = if layer x < N then w x y / C (layer x) ^ 2 else 0 := fun x y e => by
      rw [show (if layer x < N then w x y / C (layer x) ^ 2 else 0)
        = ∑ n ∈ Finset.range N, if layer x = n then w x y / C n ^ 2 else 0 by simp]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : layer x = n
      · subst h1; simp [e]
      · simp [h1]
    have none : ∀ x y : V, layer y ≠ layer x + 1 → ∑ n ∈ Finset.range N,
        (if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2 = 0 := fun x y e =>
      Finset.sum_eq_zero fun n _ => by
        rw [ite_eq_right (by rintro ⟨rfl, h⟩; exact e h), zero_div]
    rw [Finset.sum_add_distrib]
    rcases (by omega : layer y = layer x + 1 ∨ layer x = layer y + 1 ∨ layer x = layer y) with e | e | e
    · rw [pick x y e, none y x (by omega), add_zero, show (ψ y - ψ x) ^ 2 = (ψ x - ψ y) ^ 2 by ring,
        gap x y e]
      split_ifs <;> ring
    · rw [pick y x e, none x y (by omega), zero_add, gap y x e, hs x y]
      split_ifs <;> ring
    · rw [none x y (by omega), none y x (by omega)]
      have : ψ y = ψ x := by simp only [ψ, e]
      rw [this]; ring
  have Eψ : (∑ x, ∑ y, w x y * (ψ y - ψ x) ^ 2) / 2 ≤ R := by
    have s : ∑ x, ∑ y, w x y * (ψ y - ψ x) ^ 2 = 2 * ∑ n ∈ Finset.range N,
        (∑ x, ∑ y, if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2 := by
      have one : ∑ x, ∑ y, ∑ n ∈ Finset.range N,
          (if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2
          = ∑ n ∈ Finset.range N,
            (∑ x, ∑ y, if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2 := by
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_div ..).symm
      have two : ∑ x, ∑ y, ∑ n ∈ Finset.range N,
          (if layer y = n ∧ layer x = n + 1 then w y x else 0) / C n ^ 2
          = ∑ x, ∑ y, ∑ n ∈ Finset.range N,
          (if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2 := Finset.sum_comm
      simp only [up, Finset.sum_add_distrib]
      rw [two, one]; ring
    rw [s, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    refine Finset.sum_le_sum fun n hn => ?_
    have := hC n
    rw [div_le_div_iff₀ (by positivity) this, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right (total n (Finset.mem_range.mp hn)) this.le]
  have pos : 0 ≤ -∑ x, (φ x + c * ψ x) * lap w (fun y => φ y + c * ψ y) x := by
    rw [energy_squares w hs]
    exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hw x y) (sq_nonneg _)) (by norm_num)
  have open' : ∑ x, (φ x + c * ψ x) * lap w (fun y => φ y + c * ψ y) x
      = ∑ x, φ x * lap w φ x + 2 * c * ∑ x, ψ x * lap w φ x + c ^ 2 * ∑ x, ψ x * lap w ψ x := by
    have s := lap_selfadjoint w hs φ ψ
    have : ∑ x, (φ x + c * ψ x) * lap w (fun y => φ y + c * ψ y) x
        = ∑ x, φ x * lap w φ x + c * ∑ x, φ x * lap w ψ x + c * ∑ x, ψ x * lap w φ x
          + c ^ 2 * ∑ x, ψ x * lap w ψ x := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [lap_add_smul]; ring
    rw [this, s]; ring
  have Eψ' : -∑ x, ψ x * lap w ψ x ≤ R := by rw [energy_squares w hs]; exact Eψ
  rw [open', h.test ha φ h.rim, h.test ha ψ ψrim, ψa] at pos
  have hcR : c ^ 2 * -∑ x, ψ x * lap w ψ x ≤ c ^ 2 * R := mul_le_mul_of_nonneg_left Eψ' (sq_nonneg c)
  have fin : 0 ≤ c * (-φ a - c * R) := by
    have : 4 * π * G * M = c := rfl
    rw [this] at pos; nlinarith
  have := nonneg_of_mul_nonneg_right fin deep
  show c * R ≤ -φ a
  linarith

end ThreeDimensions

/-- **Flatland is a trap.** If the layers around a mass grow no faster than in a plane, no finite energy is
    enough to leave every region. -/
theorem flat_traps (G M κ : ℝ) (hG : 0 < G) (hM : 0 < M) (hκ : 0 < κ) (V : ℕ → Type*)
    [∀ N, Fintype (V N)] [∀ N, DecidableEq (V N)] (w : ∀ N, V N → V N → ℝ)
    (hw : ∀ N x y, 0 ≤ w N x y) (hs : ∀ N x y, w N x y = w N y x) (edge : ∀ N, Finset (V N))
    (a : ∀ N, V N) (ha : ∀ N, a N ∉ edge N) (layer : ∀ N, V N → ℕ) (start : ∀ N, layer N (a N) = 0)
    (rim : ∀ N, ∀ x ∈ edge N, N ≤ layer N x)
    (near : ∀ N x y, w N x y ≠ 0 → layer N y ≤ layer N x + 1)
    (flat : ∀ N, ∀ n < N, ∑ x, ∑ y, (if layer N x = n ∧ layer N y = n + 1 then w N x y else 0)
      ≤ κ * (n + 1)) (φ : ∀ N, V N → ℝ) (h : ∀ N, Well G M (w N) (edge N) (a N) (φ N)) :
    ¬∃ D, ∀ N, -φ N (a N) ≤ D := by
  rintro ⟨D, hD⟩
  have hc : 0 < 4 * π * G * M := by have := pi_pos; positivity
  have low : ∀ N, 4 * π * G * M / κ * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ≤ D := fun N => by
    have := layers_deepen G M (w N) (hw N) (hs N) (edge N) (a N) (ha N) N (layer N) (start N) (rim N)
      (near N) (fun n => κ * (n + 1)) (fun n => by positivity) (flat N) (φ N) (h N) hc
    refine le_trans (le_of_eq ?_) (this.trans (hD N))
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by field_simp
  have up := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (div_pos hc hκ)
  obtain ⟨N, hN⟩ := (up.eventually (eventually_gt_atTop D)).exists
  exact absurd (low N) (not_le.mpr hN)

/-! ## §90 Crystal stars

Two questions: are stars lattices, and does fusion work best in a lattice?

Put nuclei on a closed ring, so that there is no edge, with any gaps between them. Let each pair have an
energy, or a fusion rate, that depends on distance in a convex way: it falls, ever more slowly. Then the
evenly spaced ring has the **least** total (`even_is_least`), and if the curve is strictly convex it is the
only one that does (`only_even_is_least`).

* **Repulsion is such a curve**, so cold charged nuclei settle into a crystal (`repulsion_makes_crystals`).
* **Tunnelling is such a curve**, so at the same density the perfect crystal fuses **slowest**
  (`crystal_fuses_least`). The evenness that makes a crystal calm keeps every pair apart, and fusion feeds
  on close pairs. Jostling only helps (`jostling_helps`).

So the one inequality answers both questions: cold dense matter does form lattices, and at the same
density the perfect lattice is the worst arrangement for fusion, not the best.

What stars like the Sun use is heat. Fusion in a hot gas has one sweet spot of energy (`gamow_peak`), and
more heat always makes it easier (`hotter_fuses_faster`).

Whether a star is a crystal depends on the grip Γ, the repulsion of neighbours over the heat. Simulations
put freezing near Γ = 175. In the core of the Sun Γ is below 1/2 (`sun_is_not_crystal`); in an old white
dwarf it is above 175 (`old_dwarf_is_crystal`).

**What this does not say.** A ring is one-dimensional; in three dimensions the best pattern is a harder
problem. Tunnelling is taken at a fixed decay length. It leaves out electrons in a metal, which weaken the
repulsion, and it leaves out how long fuel can be held together. None of this uses the truss of space: a
crystal star is a lattice of nuclei in space, not evidence that space is a lattice.

**What is known.** All of it is standard physics. Freezing was predicted by Kirzhnits, Abrikosov and
Salpeter about 1960 and seen in Gaia's star survey (Tremblay and others, 2019). -/

section Stars

variable {n : ℕ} [NeZero n]

/-- Distance from nucleus i to the k-th one further round the ring, for gaps g. -/
def reach (g : ZMod n → ℝ) (k : ℕ) (i : ZMod n) : ℝ := ∑ j ∈ Finset.range k, g (i + j)

/-- Total over pairs of a quantity f of their distance, each nucleus with its next m along the ring. -/
def ringSum (f : ℝ → ℝ) (m : ℕ) (g : ZMod n → ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 m, ∑ i, f (reach g k i)

theorem reach_sum (g : ZMod n → ℝ) (k : ℕ) : ∑ i, reach g k i = k * ∑ i, g i := by
  unfold reach
  rw [Finset.sum_comm, Finset.sum_congr rfl fun (j : ℕ) _ =>
    show ∑ i, g (i + (j : ZMod n)) = ∑ i, g i from Equiv.sum_comp (Equiv.addRight (j : ZMod n)) g]
  simp

omit [NeZero n] in
theorem reach_pos (g : ZMod n → ℝ) (hg : ∀ i, 0 < g i) (k : ℕ) (hk : 1 ≤ k) (i : ZMod n) :
    0 < reach g k i :=
  Finset.sum_pos (fun _ _ => hg _) ⟨0, Finset.mem_range.mpr hk⟩

/-- The average of a convex function is at least its value at the average. -/
theorem mean_le (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f) (r : ZMod n → ℝ) (hr : ∀ i, 0 < r i) :
    n * f ((∑ i, r i) / n) ≤ ∑ i, f (r i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h := hf.map_sum_le (t := Finset.univ) (w := fun _ : ZMod n => (1 : ℝ) / n) (p := r)
    (fun _ _ => by positivity) (by simp [hn.ne']) (fun i _ => hr i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [one_div_mul_eq_div, one_div_mul_eq_div, le_div_iff₀ hn] at h
  linarith

/-- **Even spacing has the least total**, for any convex pair law, any number of neighbours and any gaps
    with the same mean d, that is at the same density. -/
theorem even_is_least (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f) (m : ℕ) (g : ZMod n → ℝ)
    (hg : ∀ i, 0 < g i) (d : ℝ) (hd : ∑ i, g i = n * d) : ringSum f m (fun _ : ZMod n => d) ≤ ringSum f m g := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine Finset.sum_le_sum fun k hk => ?_
  have h := mean_le f hf (reach g k) (reach_pos g hg k (Finset.mem_Icc.mp hk).1)
  rw [reach_sum, hd, show (k : ℝ) * (n * d) / n = k * d by field_simp] at h
  simpa [reach] using h

/-- **Only even spacing does**, if the law is strictly convex. -/
theorem only_even_is_least (f : ℝ → ℝ) (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (m : ℕ) (hm : 1 ≤ m)
    (g : ZMod n → ℝ) (hg : ∀ i, 0 < g i) (d : ℝ) (hd : ∑ i, g i = n * d) (i j : ZMod n)
    (uneven : g i ≠ g j) : ringSum f m (fun _ : ZMod n => d) < ringSum f m g := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have weak : ∀ k ∈ Finset.Icc 1 m, ∑ i : ZMod n, f (reach (fun _ : ZMod n => d) k i)
      ≤ ∑ i, f (reach g k i) := fun k hk => by
    have h := mean_le f hf.convexOn (reach g k) (reach_pos g hg k (Finset.mem_Icc.mp hk).1)
    rw [reach_sum, hd, show (k : ℝ) * (n * d) / n = k * d by field_simp] at h
    simpa [reach] using h
  refine Finset.sum_lt_sum weak ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, ?_⟩
  have h := hf.map_sum_lt (t := Finset.univ) (w := fun _ : ZMod n => (1 : ℝ) / n) (p := g)
    (fun _ _ => by positivity) (by simp [hn.ne']) (fun i _ => hg i)
    ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, uneven⟩
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [one_div_mul_eq_div, one_div_mul_eq_div, hd, mul_div_cancel_left₀ _ hn.ne', lt_div_iff₀ hn] at h
  simp [reach]
  linarith

/-- Repulsion q²/r is strictly convex. -/
theorem repulsion_convex (q : ℝ) (hq : q ≠ 0) : StrictConvexOn ℝ (Set.Ioi 0) fun r => q ^ 2 / r := by
  have h := strictConvexOn_zpow (m := -1) (by norm_num) (by norm_num)
  refine ⟨h.1, fun x hx y hy xy a b ha hb ab => ?_⟩
  have := mul_lt_mul_of_pos_left (h.2 hx hy xy ha hb ab) (by positivity : 0 < q ^ 2)
  simp only [zpow_neg_one, smul_eq_mul] at this ⊢
  calc q ^ 2 / (a * x + b * y) = q ^ 2 * (a * x + b * y)⁻¹ := div_eq_mul_inv _ _
    _ < q ^ 2 * (a * x⁻¹ + b * y⁻¹) := this
    _ = a * (q ^ 2 / x) + b * (q ^ 2 / y) := by ring

/-- Tunnelling over a distance r, with decay rate κ and prefactor A, is strictly convex. -/
theorem tunnelling_convex (A κ : ℝ) (hA : 0 < A) (hκ : κ ≠ 0) :
    StrictConvexOn ℝ (Set.Ioi 0) fun r => A * exp (-κ * r) := by
  refine ⟨convex_Ioi 0, fun x _ y _ xy a b ha hb ab => ?_⟩
  have ne : -κ * x ≠ -κ * y := fun h => xy (mul_left_cancel₀ (neg_ne_zero.mpr hκ) h)
  have := mul_lt_mul_of_pos_left
    (strictConvexOn_exp.2 (Set.mem_univ (-κ * x)) (Set.mem_univ (-κ * y)) ne ha hb ab) hA
  simp only [smul_eq_mul] at this ⊢
  rw [show -κ * (a * x + b * y) = a * (-κ * x) + b * (-κ * y) by ring]
  linarith

/-- **Repulsion makes crystals**: of all rings with the same density, only the even one has the least
    energy. -/
theorem repulsion_makes_crystals (q : ℝ) (hq : q ≠ 0) (m : ℕ) (hm : 1 ≤ m) (g : ZMod n → ℝ)
    (hg : ∀ i, 0 < g i) (d : ℝ) (hd : ∑ i, g i = n * d) (i j : ZMod n) (uneven : g i ≠ g j) :
    ringSum (fun r => q ^ 2 / r) m (fun _ : ZMod n => d) < ringSum (fun r => q ^ 2 / r) m g :=
  only_even_is_least _ (repulsion_convex q hq) m hm g hg d hd i j uneven

/-- **The perfect crystal fuses least**: every uneven arrangement of the same density tunnels more. -/
theorem crystal_fuses_least (A κ : ℝ) (hA : 0 < A) (hκ : κ ≠ 0) (m : ℕ) (hm : 1 ≤ m) (g : ZMod n → ℝ)
    (hg : ∀ i, 0 < g i) (d : ℝ) (hd : ∑ i, g i = n * d) (i j : ZMod n) (uneven : g i ≠ g j) :
    ringSum (fun r => A * exp (-κ * r)) m (fun _ : ZMod n => d)
      < ringSum (fun r => A * exp (-κ * r)) m g :=
  only_even_is_least _ (tunnelling_convex A κ hA hκ) m hm g hg d hd i j uneven

end Stars

/-- Jostling helps: a gap that swings by s either way tunnels cosh(κs) times as much on average. -/
theorem jostling_helps (A κ d s : ℝ) :
    (A * exp (-κ * (d - s)) + A * exp (-κ * (d + s))) / 2 = A * exp (-κ * d) * cosh (κ * s) := by
  rw [cosh_eq, show -κ * (d - s) = -κ * d + κ * s by ring, show -κ * (d + s) = -κ * d + -(κ * s) by ring,
    exp_add, exp_add]
  ring

/-! ### Why hot gas fuses well -/

/-- **The sweet spot of hot fusion** (Gamow, 1928). In a gas of heat τ = kT few pairs have much energy E,
    which costs E/τ, and slow pairs rarely tunnel, which costs b/√E. Write E = s². The total cost is least
    at just one energy, s₀² with 2s₀³ = bτ, and it is 3s₀²/τ there. -/
theorem gamow_peak (b τ s s₀ : ℝ) (hτ : 0 < τ) (hs : 0 < s) (h0 : 0 < s₀) (peak : 2 * s₀ ^ 3 = b * τ) :
    3 * s₀ ^ 2 / τ ≤ s ^ 2 / τ + b / s ∧ (s ^ 2 / τ + b / s = 3 * s₀ ^ 2 / τ ↔ s = s₀) := by
  have e : s ^ 2 / τ + b / s = 3 * s₀ ^ 2 / τ + (s - s₀) ^ 2 * (s + 2 * s₀) / (τ * s) := by
    have : b = 2 * s₀ ^ 3 / τ := by rw [peak]; field_simp
    rw [this]; field_simp; ring
  constructor
  · rw [e]; have : 0 ≤ (s - s₀) ^ 2 * (s + 2 * s₀) / (τ * s) := by positivity
    linarith
  · rw [e, add_eq_left, div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero,
      or_iff_left (by positivity), sq_eq_zero_iff, sub_eq_zero]

/-- **Hotter is easier**: the least cost falls as the gas heats up. -/
theorem hotter_fuses_faster (b τ τ' s₀ s₁ : ℝ) (hb : 0 < b) (hτ : 0 < τ) (hot : τ < τ') (h0 : 0 < s₀)
    (h1 : 0 < s₁) (peak : 2 * s₀ ^ 3 = b * τ) (peak' : 2 * s₁ ^ 3 = b * τ') :
    3 * s₁ ^ 2 / τ' < 3 * s₀ ^ 2 / τ := by
  have hτ' := hτ.trans hot
  have u : ∀ s t : ℝ, 0 < s → 0 < t → 2 * s ^ 3 = b * t → 3 * s ^ 2 / t = 3 * b / (2 * s) :=
    fun s t hs ht h => by rw [div_eq_div_iff ht.ne' (by positivity)]; linarith
  rw [u _ _ h1 hτ' peak', u _ _ h0 hτ peak]
  have : s₀ < s₁ := by
    refine lt_of_pow_lt_pow_left₀ 3 h1.le ?_
    have := mul_lt_mul_of_pos_left hot hb
    linarith
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

/-! ### Which stars are frozen -/

/-- The grip: repulsion of neighbours of charge Z at distance a, over the heat k T. Here
    2.307 × 10⁻²⁸ J m is e²/(4πε₀) and 1.381 × 10⁻²³ J/K is Boltzmann's constant. -/
noncomputable def coulombGrip (Z a T : ℝ) : ℝ := Z ^ 2 * 2.307e-28 / (a * (1.381e-23 * T))

/-- **The Sun is not a crystal.** In its core at 15 million kelvin, with at most 1.5 × 10³² nuclei per
    cubic metre, the grip is below 1/2, even if all of them were helium. -/
theorem sun_is_not_crystal (Z a N : ℝ) (hZ0 : 0 ≤ Z) (hZ : Z ≤ 2) (ha : 0 < a) (hN : 0 < N)
    (dense : N ≤ 1.5e32) (spacing : 4 / 3 * π * a ^ 3 * N = 1) : coulombGrip Z a 1.5e7 < 1 / 2 := by
  have low : 1e-11 < a := by
    by_contra h
    have h3 : a ^ 3 ≤ (1e-11) ^ 3 := pow_le_pow_left₀ ha.le (not_lt.mp h) 3
    have : 4 / 3 * π * a ^ 3 * N ≤ 4 / 3 * 3.15 * (1e-11) ^ 3 * 1.5e32 := by
      have := pi_lt_d2
      gcongr
    norm_num at this; linarith
  rw [coulombGrip, div_lt_iff₀ (by positivity)]
  have : Z ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hZ0 hZ 2
  nlinarith

/-- **An old white dwarf is a crystal.** With a carbon core (Z = 6) of at least 5 × 10³⁴ nuclei per cubic
    metre, about a million times as dense as water, cooled to 1.9 million kelvin or less, the grip is
    above 175. -/
theorem old_dwarf_is_crystal (a N T : ℝ) (ha : 0 < a) (hT : 0 < T) (cold : T ≤ 1.9e6)
    (dense : 5e34 ≤ N) (spacing : 4 / 3 * π * a ^ 3 * N = 1) : 175 < coulombGrip 6 a T := by
  have high : a < 1.7e-12 := by
    by_contra h
    have h3 : (1.7e-12) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 3
    have : 4 / 3 * 3.14 * (1.7e-12) ^ 3 * 5e34 ≤ 4 / 3 * π * a ^ 3 * N := by
      have := pi_gt_d2
      gcongr
    norm_num at this; linarith
  rw [coulombGrip, lt_div_iff₀ (by positivity)]
  have : a * T ≤ 1.7e-12 * 1.9e6 := by gcongr
  nlinarith

/-! ## §91 The hidden symmetry

The most serious objection to QTS (§76) is that a lattice picks out a frame of rest, and nature shows none.
This section finds exactly where that frame comes from.

Take the nodes of §84, with time and distance in matching units: every point of spacetime with whole-number
coordinates. There is a boost, a change to a moving observer, that carries nodes to nodes and leaves none
out (`boost_bijective`). It keeps every spacetime interval exactly (`boost_interval`). Repeated, it reaches
speeds as near to light as you like (`no_fastest_boost`). So **the nodes have no frame of rest** among all
these observers: each of them sees the very same nodes.

The struts are another matter. If each node has finitely many struts, and at least one has any extent in
time, the pattern cannot look the same to all of these observers (`struts_pick_a_frame`). The same holds
for the weights of any rule with finitely many terms (`finite_rule_picks_a_frame`).

So the preferred frame of §76 comes from the struts, not from the nodes, and the choice is sharp. Either
struts are few and there is a preferred frame, or there is none and each node has infinitely many struts. §92
shows that those struts cannot even fade with distance.
This does not answer §76. It proves what an answer must look like: with these nodes, infinitely many struts
at each, or some reason why the frame does not show.

The theorems are for one tick per strut length of light travel. The wave rule on a cubic truss needs ticks
shorter than that (§61), a case that is not covered here.

**What is known.** Whole-number Lorentz transformations go back to Schild (1949). That a discrete spacetime
with the full symmetry needs links without limit is a known theme of causal set theory. -/

/-- The spacetime interval between the origin and a node, in units where light has speed 1. -/
def interval (v : Node) : ℤ := -v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

/-- A boost between the first two directions, with a mirror in it, in whole numbers. -/
def boost (v : Node) : Node :=
  ![3 * v 0 + 2 * v 1 + 2 * v 2, 2 * v 0 + v 1 + 2 * v 2, 2 * v 0 + 2 * v 1 + v 2, v 3]

/-- The way back. -/
def unboost (v : Node) : Node :=
  ![3 * v 0 - 2 * v 1 - 2 * v 2, -2 * v 0 + v 1 + 2 * v 2, -2 * v 0 + 2 * v 1 + v 2, v 3]

/-- **Every interval is kept exactly**, so light still moves at the speed of light. -/
theorem boost_interval (u v : Node) : interval (boost u - boost v) = interval (u - v) := by
  simp [interval, boost]; ring

theorem unboost_boost (v : Node) : unboost (boost v) = v := by
  funext i; fin_cases i <;> simp [boost, unboost] <;> ring

theorem boost_unboost (v : Node) : boost (unboost v) = v := by
  funext i; fin_cases i <;> simp [boost, unboost] <;> ring

/-- **Nodes go to nodes, and none is left out.** -/
theorem boost_bijective : Function.Bijective boost :=
  ⟨Function.LeftInverse.injective unboost_boost, Function.RightInverse.surjective boost_unboost⟩

/-- One tick at rest, seen after n boosts. -/
def seen (n : ℕ) : Node := boost^[n] ![1, 0, 0, 0]

theorem seen_interval (n : ℕ) : interval (seen n) = -1 := by
  induction n with
  | zero => simp [seen, interval]
  | succ n ih =>
    have z : boost 0 = 0 := by funext i; fin_cases i <;> simp [boost]
    have h := boost_interval (seen n) 0
    rw [z, sub_zero, sub_zero] at h
    rw [seen, Function.iterate_succ_apply', ← seen, h, ih]

theorem seen_grows (n : ℕ) : (3 : ℤ) ^ n ≤ seen n 0 ∧ 0 ≤ seen n 1 ∧ 0 ≤ seen n 2 := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    have p : (0 : ℤ) < 3 ^ n := by positivity
    rw [seen, Function.iterate_succ_apply', ← seen]
    simp only [boost, pow_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **No fastest boost.** After n boosts the squared speed of something that was at rest is at least
    1 − 1/9ⁿ, in units of light speed, and still below 1. -/
theorem no_fastest_boost (n : ℕ) :
    1 - 1 / 9 ^ n ≤ ((seen n 1 : ℝ) ^ 2 + (seen n 2 : ℝ) ^ 2 + (seen n 3 : ℝ) ^ 2) / (seen n 0 : ℝ) ^ 2 ∧
      ((seen n 1 : ℝ) ^ 2 + (seen n 2 : ℝ) ^ 2 + (seen n 3 : ℝ) ^ 2) / (seen n 0 : ℝ) ^ 2 < 1 := by
  have i : -(seen n 0 : ℝ) ^ 2 + (seen n 1 : ℝ) ^ 2 + (seen n 2 : ℝ) ^ 2 + (seen n 3 : ℝ) ^ 2 = -1 := by
    exact_mod_cast seen_interval n
  have g : (3 : ℝ) ^ n ≤ seen n 0 := by exact_mod_cast (seen_grows n).1
  have p : (0 : ℝ) < 3 ^ n := by positivity
  have t : 0 < (seen n 0 : ℝ) := p.trans_le g
  have sq : (9 : ℝ) ^ n ≤ (seen n 0 : ℝ) ^ 2 := by
    rw [show (9 : ℝ) ^ n = (3 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact pow_le_pow_left₀ p.le g 2
  have e : ((seen n 1 : ℝ) ^ 2 + (seen n 2 : ℝ) ^ 2 + (seen n 3 : ℝ) ^ 2) / (seen n 0 : ℝ) ^ 2
      = 1 - 1 / (seen n 0 : ℝ) ^ 2 := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity)]; linarith
  rw [e]
  refine ⟨sub_le_sub_left (one_div_le_one_div_of_le (by positivity) sq) 1, ?_⟩
  have : 0 < 1 / (seen n 0 : ℝ) ^ 2 := by positivity
  linarith

/-- **Finitely many struts pick a frame.** If a finite set of struts looks the same after the boost, none
    of them has any extent in time. -/
theorem struts_pick_a_frame (S : Finset Node) (same : ∀ v ∈ S, boost v ∈ S) :
    ∀ v ∈ S, v 0 = 0 ∧ v 1 + v 2 = 0 := by
  have back : ∀ v ∈ S, unboost v ∈ S := fun v hv => by
    have im : S.image boost = S := Finset.eq_of_subset_of_card_le
      (fun u hu => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu; exact same x hx)
      (Finset.card_image_of_injective S boost_bijective.1).ge
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (im.symm ▸ hv)
    rwa [unboost_boost]
  have still : ∀ v ∈ S, v 0 = 0 := by
    intro v hv
    obtain ⟨m, hm, top⟩ := S.exists_max_image (fun u => |u 0|) ⟨v, hv⟩
    have a := top _ (same m hm)
    have b := top _ (back m hm)
    have s : boost m 0 + unboost m 0 = 6 * m 0 := by simp [boost, unboost]; ring
    have six : |6 * m 0| ≤ |m 0| + |m 0| := by rw [← s]; exact (abs_add_le _ _).trans (add_le_add a b)
    rw [abs_mul, show |(6 : ℤ)| = 6 by norm_num] at six
    have := top v hv
    have := abs_nonneg (v 0)
    exact abs_eq_zero.mp (by omega)
  intro v hv
  have h := still _ (same v hv)
  have := still v hv
  simp [boost] at h
  exact ⟨this, by omega⟩

/-- **So does every rule with finitely many terms.** Weights w on the struts, zero on all but finitely
    many, that are the same for both observers vanish on every strut with any extent in time. -/
theorem finite_rule_picks_a_frame (w : Node → ℝ) (few : (Function.support w).Finite)
    (same : ∀ v, w (boost v) = w v) (v : Node) (hv : v 0 ≠ 0) : w v = 0 := by
  by_contra h
  refine hv (struts_pick_a_frame few.toFinset (fun u hu => ?_) v (by simpa using h)).1
  simp only [Set.Finite.mem_toFinset, Function.mem_support] at hu ⊢
  rwa [same]

/-! ## §92 Fading struts do not help

§91 left a way out: keep the symmetry with infinitely many struts at each node, whose weights fade with
distance. This section closes it. If the weights of a rule can be added up at all, however slowly they fade,
and the rule looks the same after the boost, then every strut with an extent in time has weight zero
(`fading_rule_picks_a_frame`). So **a linear rule with fixed weights that keeps the symmetry has weights
whose sizes add up to infinity** (`symmetric_rule_diverges`).

The reason is simple. The boost carries each strut to infinitely many others, and all of them must have the
same weight. Weights that are equal infinitely often cannot fade.

**What is left.** The rule must give up one of three things: the symmetry, weights that can be added up, or
weights that are fixed in advance. Causal set theory meets the same
choice. Its wave rules with infinitely many neighbours fail for some basic fields, and Boguñá and Krioukov
(2025) propose a local rule instead, built from distances measured inside the set. Their sets are random, not
a regular truss. Whether such a rule can work for QTS is open. -/

/-- **Fading struts pick a frame too.** If the weights can be added up, and the rule is the same after the
    boost, no strut with an extent in time has any weight. -/
theorem fading_rule_picks_a_frame (w : Node → ℝ) (fades : Summable w)
    (same : ∀ v, w (boost v) = w v) (v : Node) (hv : v 0 ≠ 0) : w v = 0 := by
  by_contra h
  have far : ∀ᶠ u in cofinite, |w u| < |w v| :=
    (tendsto_order.1 (fades.tendsto_cofinite_zero.abs)).2 _ (by simpa using h)
  have few : {u | w u = w v}.Finite :=
    (Filter.eventually_cofinite.mp far).subset fun u (hu : w u = w v) => by simp [hu]
  refine hv (struts_pick_a_frame few.toFinset (fun u hu => ?_) v (by simp)).1
  have hu' : w u = w v := by simpa using hu
  simpa [same] using hu'

/-- **The price of the symmetry.** A rule that keeps it, and has any strut with an extent in time, has
    weights that cannot be added up. -/
theorem symmetric_rule_diverges (w : Node → ℝ) (same : ∀ v, w (boost v) = w v) (v : Node)
    (hv : v 0 ≠ 0) (h : w v ≠ 0) : ¬ Summable w :=
  fun fades => h (fading_rule_picks_a_frame w fades same v hv)

/-! ## §93 The price of negative energy

§57 showed that negative energy exists on a truss. Here is what it costs.

**A floor for the gap.** In smooth space the energy between two walls falls without limit as they close. On a
truss it cannot: −πħ√s/(16N) bounds a gap of N links (`gap_price`), so no gap, however narrow, holds less than
−πħ√s/16 (`gap_floor`).

**A floor for every node.** The energy of a node is a sum of squares, so it is never below zero. Measured from
the vacuum it can therefore sink by at most the vacuum's own share (`node_floor`). Smooth space has no such
floor, because there that share is infinite.

**Someone pays.** If the truss as a whole is not below its vacuum, whatever one region is short, the rest
has in surplus (`debt_is_covered`).

**News is worth energy.** Shift one node by any amount you like, chosen from any news about the rest of the
truss. The energy released is at most the mean square force on that node over twice its stiffness
(`kick_floor`). The same shift every time gains nothing if the mean force is zero (`no_news_no_gain`).
A shift in proportion to a message gains exactly (message–force correlation)² over twice the mean square
message times the stiffness (`news_price`). This is quantum energy teleportation (Hotta 2008), in the
part where a position is measured and another node is shifted.

**Entanglement makes struts cheap.** Fitting a new strut between two nodes never releases energy
(`new_strut_costs`). Its price falls as the two ends move together, and it is free exactly when they always
agree (`free_strut_iff`). Cutting a strut releases that same energy and no more.

**A wormhole's bill.** An exotic energy −c⁴r/G, spread over n nodes that each go at most κ Planck energies
below the vacuum, needs r ≤ κ·n·ℓ_P (`wormhole_bill`). That is at least one such node for every Planck length
of radius. The floor does not forbid a wormhole; it counts what one needs. Nothing here says how to bring
nodes to the floor.

**What is assumed.** Expectation values are averages over positions, which all commute, so they can be treated
as ordinary random numbers; here they take finitely many values. The estimate c⁴r/G is the one of §6. -/

section Gap

/-- **The most negative energy of a gap**: −πħ√s/(16N) at worst for N links. The long-gap value is
    −πħ√s/(24N) (`casimir_limit`). -/
theorem gap_price (ħ s : ℝ) (hħ : 0 ≤ ħ) (N : ℕ) (hN : 0 < N) :
    -(π * (ħ * √s) / (16 * N)) ≤ casimirEnergy ħ s N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  rw [casimir_eq ħ s N hN]
  set h := π / (4 * (N : ℝ)) with hh
  have h0 : 0 < h := by positivity
  have h1 : h ≤ 1 := by rw [hh, div_le_one₀ (by positivity)]; linarith [Real.pi_lt_four]
  have hs : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three])
  have key : -(h / 2) ≤ Real.cos h / Real.sin h - 1 / h := by
    rw [div_sub_div _ _ hs.ne' h0.ne', le_div_iff₀ (mul_pos hs h0)]
    have a := mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x := h)) h0.le
    have b := mul_le_mul_of_nonneg_right (Real.sin_le h0.le) (show 0 ≤ 1 - h ^ 2 / 2 by nlinarith)
    linarith
  have e : -(π * (ħ * √s) / (16 * N)) = ħ * √s / 2 * -(h / 2) := by rw [hh]; field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- **No gap goes below this floor**, however narrow. -/
theorem gap_floor (ħ s : ℝ) (hħ : 0 ≤ ħ) (N : ℕ) (hN : 0 < N) :
    -(π * (ħ * √s) / 16) ≤ casimirEnergy ħ s N := by
  refine le_trans (neg_le_neg ?_) (gap_price ħ s hħ N hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

end Gap

section States

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **A floor for every node.** A node's energy is a sum of squares |p|² + Σ|Dₖ|². In any state it lies below
    its vacuum value by at most that value. -/
theorem node_floor {κ : Type*} [Fintype κ] (p : H →ₗ[ℝ] H) (D : κ → H →ₗ[ℝ] H) (ψ vac : H) :
    -(‖p vac‖ ^ 2 + ∑ k, ‖D k vac‖ ^ 2)
      ≤ (‖p ψ‖ ^ 2 + ∑ k, ‖D k ψ‖ ^ 2) - (‖p vac‖ ^ 2 + ∑ k, ‖D k vac‖ ^ 2) := by
  have : 0 ≤ ‖p ψ‖ ^ 2 + ∑ k, ‖D k ψ‖ ^ 2 := by positivity
  linarith

/-- **Someone pays.** If the whole truss is not below its vacuum, what a region R lacks is covered by the
    surplus of the rest. -/
theorem debt_is_covered {V : Type*} [Fintype V] [DecidableEq V] (e vac : V → ℝ)
    (whole : ∑ x, vac x ≤ ∑ x, e x) (R : Finset V) :
    ∑ x ∈ R, (vac x - e x) ≤ ∑ x ∈ Rᶜ, (e x - vac x) := by
  rw [← Finset.sum_add_sum_compl R vac, ← Finset.sum_add_sum_compl R e] at whole
  simp only [Finset.sum_sub_distrib]; linarith

end States

section Kicks

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

/-- Energy stored in the struts for displacements q and stiffness K. -/
noncomputable def stored (K : V → V → ℝ) (q : V → ℝ) : ℝ := (∑ x, ∑ y, K x y * q x * q y) / 2

/-- Force needed to hold node b. -/
def pull (K : V → V → ℝ) (b : V) (q : V → ℝ) : ℝ := ∑ y, K b y * q y

/-- Shifting node b by t costs t × force + ½ stiffness × t². -/
theorem kick (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (q : V → ℝ) (b : V) (t : ℝ) :
    stored K (q + Pi.single b t) - stored K q = t * pull K b q + K b b * t ^ 2 / 2 := by
  have e : ∑ x, ∑ y, K x y * (q + Pi.single b t : V → ℝ) x * (q + Pi.single b t : V → ℝ) y
      = ∑ x, ∑ y, K x y * q x * q y + t * (∑ x, K x b * q x) + t * (∑ y, K b y * q y)
        + K b b * t ^ 2 := by
    have s1 : ∀ x y, K x y * (q + Pi.single b t : V → ℝ) x * (q + Pi.single b t : V → ℝ) y
        = K x y * q x * q y + (K x y * q x) * (Pi.single b t : V → ℝ) y
          + (Pi.single b t : V → ℝ) x * (K x y * q y)
          + (Pi.single b t : V → ℝ) x * (K x y * (Pi.single b t : V → ℝ) y) := by
      intro x y; simp only [Pi.add_apply]; ring
    have h3 : ∑ x, ∑ y, (Pi.single b t : V → ℝ) x * (K x y * q y) = t * ∑ y, K b y * q y := by
      rw [Finset.sum_comm]; simp [Pi.single_apply, Finset.mul_sum]
    simp only [s1, Finset.sum_add_distrib, h3]
    simp only [Pi.single_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      reduceIte, ← Finset.sum_mul]
    ring
  have s : ∑ x, K x b * q x = ∑ y, K b y * q y := Finset.sum_congr rfl fun x _ => by rw [sym]
  rw [stored, stored, e, s, pull]; ring

/-- **The most energy any shift of one node can release**, on average, even when the shift is chosen from
    perfect news of the whole truss: mean square force over twice the stiffness. -/
theorem kick_floor (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (b : V) (stiff : 0 < K b b)
    (P : Ω → ℝ) (hP : ∀ i, 0 ≤ P i) (q : Ω → V → ℝ) (t : Ω → ℝ) :
    -((∑ i, P i * pull K b (q i) ^ 2) / (2 * K b b))
      ≤ ∑ i, P i * (stored K (q i + Pi.single b (t i)) - stored K (q i)) := by
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [kick K sym, mul_div_assoc, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (hP i)
  rw [neg_le_iff_add_nonneg]
  have : t i * pull K b (q i) + K b b * t i ^ 2 / 2 + pull K b (q i) ^ 2 / (2 * K b b)
      = (K b b * t i + pull K b (q i)) ^ 2 / (2 * K b b) := by field_simp; ring
  rw [this]; positivity

/-- **The price of news.** For a shift θ × message m, the mean energy change is a parabola in θ. Its lowest
    point is −(mean of m × force)² / (2 × mean m² × stiffness). -/
theorem news_price (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (b : V) (stiff : 0 < K b b)
    (P : Ω → ℝ) (q : Ω → V → ℝ) (m : Ω → ℝ) (hm : 0 < ∑ i, P i * m i ^ 2) :
    IsLeast (Set.range fun θ : ℝ => ∑ i, P i * (stored K (q i + Pi.single b (θ * m i)) - stored K (q i)))
      (-((∑ i, P i * (m i * pull K b (q i))) ^ 2 / (2 * (∑ i, P i * m i ^ 2) * K b b))) := by
  set C := ∑ i, P i * (m i * pull K b (q i)) with hC
  set M := ∑ i, P i * m i ^ 2 with hM
  have e : ∀ θ : ℝ, ∑ i, P i * (stored K (q i + Pi.single b (θ * m i)) - stored K (q i))
      = θ * C + K b b * M * θ ^ 2 / 2 := by
    intro θ
    rw [hC, hM, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [kick K sym]; ring
  constructor
  · refine ⟨-C / (K b b * M), ?_⟩
    simp only [e]; field_simp; ring
  · rintro _ ⟨θ, rfl⟩
    simp only [e]
    rw [neg_le_iff_add_nonneg]
    have : θ * C + K b b * M * θ ^ 2 / 2 + C ^ 2 / (2 * M * K b b)
        = (K b b * M * θ + C) ^ 2 / (2 * M * K b b) := by field_simp; ring
    rw [this]; positivity

/-- **No news, no gain.** The same shift every time costs energy if the mean force is zero. -/
theorem no_news_no_gain (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (b : V) (stiff : 0 ≤ K b b)
    (P : Ω → ℝ) (hP : ∀ i, 0 ≤ P i) (q : Ω → V → ℝ) (still : ∑ i, P i * pull K b (q i) = 0) (t : ℝ) :
    0 ≤ ∑ i, P i * (stored K (q i + Pi.single b t) - stored K (q i)) := by
  have e : ∑ i, P i * (stored K (q i + Pi.single b t) - stored K (q i))
      = t * ∑ i, P i * pull K b (q i) + ∑ i, P i * (K b b * t ^ 2 / 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [kick K sym]; ring
  rw [e, still, mul_zero, zero_add]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (by positivity)

end Kicks

section Struts

variable {Ω : Type*} [Fintype Ω]

/-- Mean energy of a strut of weight w between two nodes with displacements a and b. -/
noncomputable def strutCost (w : ℝ) (P a b : Ω → ℝ) : ℝ := ∑ i, P i * (w * (a i - b i) ^ 2 / 2)

/-- The price of a strut falls as the correlation of its two ends rises. -/
theorem strut_cost_eq (w : ℝ) (P a b : Ω → ℝ) :
    strutCost w P a b
      = w / 2 * (∑ i, P i * a i ^ 2 + ∑ i, P i * b i ^ 2 - 2 * ∑ i, P i * (a i * b i)) := by
  rw [strutCost, Finset.mul_sum _ _ (2 : ℝ), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A new strut never releases energy.** -/
theorem new_strut_costs (w : ℝ) (hw : 0 ≤ w) (P a b : Ω → ℝ) (hP : ∀ i, 0 ≤ P i) :
    0 ≤ strutCost w P a b :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (by positivity)

/-- **A strut is free exactly when its two ends always agree.** -/
theorem free_strut_iff (w : ℝ) (hw : 0 < w) (P a b : Ω → ℝ) (hP : ∀ i, 0 < P i) :
    strutCost w P a b = 0 ↔ a = b := by
  rw [strutCost, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hP i).le (by positivity)]
  constructor
  · intro h; funext i
    have := h i (Finset.mem_univ i)
    have hp := (hP i).ne'
    have : (a i - b i) ^ 2 = 0 := by simpa [hp, hw.ne'] using this
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  · rintro rfl i _; simp

end Struts

/-- **A wormhole's bill.** Exotic energy −c⁴r/G, held by n nodes that each go at most κ Planck energies below
    the vacuum, needs at least r/(κℓ_P) nodes. -/
theorem wormhole_bill (K : Consts) (r κ : ℝ) (n : ℕ) (e : Fin n → ℝ) (floor : ∀ i, -(κ * Ep K) ≤ e i)
    (need : ∑ i, e i ≤ -(K.c ^ 4 * r / K.G)) : r ≤ κ * n * lp K := by
  have hc := K.c_pos; have hG := K.G_pos
  have low : -(n * (κ * Ep K)) ≤ ∑ i, e i := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => floor i
    simpa using this
  have h : K.c ^ 4 / K.G * r ≤ K.c ^ 4 / K.G * (κ * n * lp K) := by
    have e1 : n * (κ * Ep K) = K.c ^ 4 / K.G * (κ * n * lp K) := by unfold Ep; ring
    have e2 : K.c ^ 4 * r / K.G = K.c ^ 4 / K.G * r := by ring
    linarith
  exact le_of_mul_le_mul_left h (by positivity)

/-- **Two black holes' worth.** The exotic energy c⁴r/G of a wormhole is exactly twice the energy Mc² of a
    black hole of the same radius, r = 2GM/c². -/
theorem bill_is_two_black_holes (K : Consts) (M r : ℝ) (hole : r = 2 * K.G * M / K.c ^ 2) :
    K.c ^ 4 * r / K.G = 2 * (M * K.c ^ 2) := by
  have hc := K.c_pos.ne'; have hG := K.G_pos.ne'
  rw [hole]; field_simp

/-! ## §94 Time

Time does several jobs at once. Here they are taken apart, and each one is proved on its own.

**What a clock counts: turns.** Every path on the truss can be built from 45° members, each covering as much
time as distance. A path of such steps with lengths tᵢ and directions nᵢ shows a clock time τ with
τ² = ½ Σᵢⱼ tᵢtⱼ|nᵢ − nⱼ|² (`time_is_turning`). Only pairs of steps in *different* directions count. Light never
turns, so no time passes for it, and nothing else has that property (`no_turn_no_time`). On one line, R steps
right and L steps left give τ = 2√(RL) (`there_and_back`). A clock that ends where it began shows all the time
there is, and any other shows less (`full_time_iff`).

**Moving clocks run slow**, by √(1 − v²) (`moving_clock_slow`), because more of their steps point one way. Two
legs of a journey never show more time than the direct path between the same two events (`twins`), and a
traveller who leaves and comes back is younger (`traveller_younger`).

**Matter is a clock.** The phase of a wave of mass m, followed along with the wave, is m × clock time
(`matter_counts_time`). Ticks set a limit: no wave on the truss beats faster than once in two ticks
(`fastest_beat`).

**What "before" means.** All observers agree that one event comes before another exactly when light steps lead
from the first to the second (`before_iff_light_steps`). For other pairs some observer sees them at the same time
(`same_time_for_someone`). So the order of events is a fact about struts, and "now" is not.

**Gravity slows clocks.** The tick struts are shorter deeper in a well, by the potential. Two clocks at different
heights drift apart by the difference in potential for each tick (`lower_clock_slow`). Near the Earth one
millimetre of height makes about one part in 10¹⁹ (`millimetre_of_time`).

**A beginning.** A finite truss with no loops in time has a first event, with nothing before it, and a last one
(`first_moment`, `last_moment`). An endless past needs infinitely many events.

**The direction of time.** A rule on finitely many states brings every state back, sooner or later, exactly
when it never merges two states into one (`returns_iff_remembers`). So a lasting arrow needs lost information
(`arrow_needs_forgetting`). That is why waves run backwards as well as forwards while heat does not (§62).

**What is assumed.** The interval t² − x² of §11, with distances in units of light travel, and observers
slower than light. The path of 45° steps is a straight-line count in flat spacetime. It does not say that
particles really zigzag. The slowing in a well uses the stretched struts of §86. The tick itself, and the fact
that there is time at all, are put in, not derived. -/

section LightSteps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The time shown by a clock that moves evenly between two events, T apart in time and X in space. -/
noncomputable def clockTime (T : ℝ) (X : E) : ℝ := √(T ^ 2 - ‖X‖ ^ 2)

variable {ι : Type*} [Fintype ι]

/-- **Time is light changing direction.** For a path of 45° steps, the square of the clock time is half the sum,
    over all pairs of steps, of their lengths times the square of the gap between their directions. -/
theorem time_is_turning (t : ι → ℝ) (n : ι → E) (hn : ∀ i, ‖n i‖ = 1) :
    (∑ i, t i) ^ 2 - ‖∑ i, t i • n i‖ ^ 2 = (∑ i, ∑ j, t i * t j * ‖n i - n j‖ ^ 2) / 2 := by
  have h1 : ‖∑ i, t i • n i‖ ^ 2 = ∑ i, ∑ j, t i * t j * inner ℝ (n i) (n j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have h2 : (∑ i, t i) ^ 2 = ∑ i, ∑ j, t i * t j := by rw [sq, Finset.sum_mul_sum]
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_sub_sq_real, hn, hn]; ring

/-- **No turn, no time.** A path of 45° steps takes no clock time exactly when every step points the same way,
    as light does. -/
theorem no_turn_no_time (t : ι → ℝ) (n : ι → E) (ht : ∀ i, 0 < t i) (hn : ∀ i, ‖n i‖ = 1) :
    clockTime (∑ i, t i) (∑ i, t i • n i) = 0 ↔ ∀ i j, n i = n j := by
  have h0 : ∀ i j, 0 ≤ t i * t j * ‖n i - n j‖ ^ 2 := fun i j =>
    mul_nonneg (mul_pos (ht i) (ht j)).le (sq_nonneg _)
  have hs : 0 ≤ ∑ i, ∑ j, t i * t j * ‖n i - n j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 i j
  unfold clockTime
  rw [time_is_turning t n hn, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h i j
    have h' : ∑ i, ∑ j, t i * t j * ‖n i - n j‖ ^ 2 = 0 := by linarith
    have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => h0 i j).mp h' i (Finset.mem_univ _)
    have b := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 i j).mp a j (Finset.mem_univ _)
    have c := (mul_eq_zero.mp b).resolve_left (mul_pos (ht i) (ht j)).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp c))
  · intro h
    have : ∑ i, ∑ j, t i * t j * ‖n i - n j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [h i j]; simp
    rw [this, zero_div]

/-- On one line: R steps right and L steps left show the clock time 2√(RL). -/
theorem there_and_back (R L : ℝ) : clockTime (R + L) (R - L) = 2 * √(R * L) := by
  unfold clockTime
  rw [Real.norm_eq_abs, sq_abs, show (R + L) ^ 2 - (R - L) ^ 2 = 2 ^ 2 * (R * L) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

omit [InnerProductSpace ℝ E] in
/-- A clock shows the whole time T exactly when it ends where it began. -/
theorem full_time_iff (T : ℝ) (X : E) (hT : 0 < T) : clockTime T X = T ↔ X = 0 := by
  unfold clockTime
  constructor
  · intro h
    have h1 : 0 < T ^ 2 - ‖X‖ ^ 2 := Real.sqrt_pos.mp (by rw [h]; exact hT)
    have h2 := Real.sq_sqrt h1.le
    rw [h] at h2
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  · rintro rfl
    simp [Real.sqrt_sq hT.le]

/-- **Moving clocks run slow.** At velocity v a clock shows T√(1 − v²). -/
theorem moving_clock_slow (T : ℝ) (v : E) (hT : 0 ≤ T) :
    clockTime T (T • v) = T * √(1 - ‖v‖ ^ 2) := by
  unfold clockTime
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    show T ^ 2 - T ^ 2 * ‖v‖ ^ 2 = T ^ 2 * (1 - ‖v‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT]

/-- **The straight path is the longest in time.** Two legs never show more time than the direct path, in any
    number of dimensions. -/
theorem twins (T₁ T₂ : ℝ) (X₁ X₂ : E) (h₁ : ‖X₁‖ ≤ T₁) (h₂ : ‖X₂‖ ≤ T₂) :
    clockTime T₁ X₁ + clockTime T₂ X₂ ≤ clockTime (T₁ + T₂) (X₁ + X₂) := by
  have n₁ := norm_nonneg X₁
  have n₂ := norm_nonneg X₂
  have a₁ : 0 ≤ T₁ ^ 2 - ‖X₁‖ ^ 2 := by nlinarith
  have a₂ : 0 ≤ T₂ ^ 2 - ‖X₂‖ ^ 2 := by nlinarith
  have hi := real_inner_le_norm X₁ X₂
  have hp : ‖X₁‖ * ‖X₂‖ ≤ T₁ * T₂ := mul_le_mul h₁ h₂ n₂ (n₁.trans h₁)
  have key : √(T₁ ^ 2 - ‖X₁‖ ^ 2) * √(T₂ ^ 2 - ‖X₂‖ ^ 2) ≤ T₁ * T₂ - ‖X₁‖ * ‖X₂‖ := by
    rw [← Real.sqrt_mul a₁]
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (T₁ * ‖X₂‖ - T₂ * ‖X₁‖)]
  unfold clockTime
  refine Real.le_sqrt_of_sq_le ?_
  rw [add_sq, Real.sq_sqrt a₁, Real.sq_sqrt a₂, norm_add_sq_real]
  nlinarith

omit [InnerProductSpace ℝ E] in
/-- **The traveller comes back younger.** Out along X in time T and back again, a clock shows less than the 2T
    of one that stayed. -/
theorem traveller_younger (T : ℝ) (X : E) (hX : X ≠ 0) (h : ‖X‖ ≤ T) :
    clockTime T X + clockTime T (-X) < clockTime (T + T) (X + -X) := by
  have hn := norm_pos_iff.mpr hX
  have hT : 0 < T := hn.trans_le h
  have : clockTime T X < T := by
    unfold clockTime
    exact (Real.sqrt_lt' hT).mpr (by nlinarith)
  have e : clockTime T (-X) = clockTime T X := by unfold clockTime; rw [norm_neg]
  rw [e, add_neg_cancel, (full_time_iff (T + T) (0 : E) (by linarith)).mpr rfl]
  linarith

/-- **Matter is a clock.** A wave of mass m and momentum p, followed at its own velocity p/ω, turns through a
    phase of m times the clock time. -/
theorem matter_counts_time (m ω T : ℝ) (p : E) (hm : 0 ≤ m) (hω : 0 < ω) (hT : 0 ≤ T)
    (h : ω ^ 2 = m ^ 2 + ‖p‖ ^ 2) :
    ω * T - inner ℝ p ((T / ω) • p) = m * clockTime T ((T / ω) • p) := by
  have e : clockTime T ((T / ω) • p) = T * (m / ω) := by
    unfold clockTime
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show T ^ 2 - (T / ω) ^ 2 * ‖p‖ ^ 2 = (T * (m / ω)) ^ 2 by
        rw [show ‖p‖ ^ 2 = ω ^ 2 - m ^ 2 by linarith]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq, show ‖p‖ ^ 2 = ω ^ 2 - m ^ 2 by linarith]
  field_simp; ring

/-- **"Before" means light can get there.** All observers slower than light agree that an event T later and X
    away comes after this one exactly when two 45° steps, one each way, can lead to it. -/
theorem before_iff_light_steps [Nontrivial E] (T : ℝ) (X : E) :
    (∀ v : E, ‖v‖ < 1 → 0 < T - inner ℝ v X) ↔
      0 < T ∧ ∃ (a b : ℝ) (n : E), 0 ≤ a ∧ 0 ≤ b ∧ ‖n‖ = 1 ∧ T = a + b ∧ X = a • n + b • (-n) := by
  constructor
  · intro h
    have hT : 0 < T := by simpa using h 0 (by simp)
    have hX : ‖X‖ ≤ T := by
      by_contra hlt
      push Not at hlt
      have hp : 0 < ‖X‖ := hT.trans hlt
      have := h ((T / ‖X‖ ^ 2) • X) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          show T / ‖X‖ ^ 2 * ‖X‖ = T / ‖X‖ by field_simp]
        exact (div_lt_one hp).mpr hlt)
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity)] at this
      linarith
    refine ⟨hT, (T + ‖X‖) / 2, (T - ‖X‖) / 2, ?_⟩
    have e (n : E) : ((T + ‖X‖) / 2) • n + ((T - ‖X‖) / 2) • (-n) = ‖X‖ • n := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1; ring
    have hn := norm_nonneg X
    by_cases hX0 : X = 0
    · obtain ⟨n, hn1⟩ := exists_norm_eq E zero_le_one
      exact ⟨n, by linarith, by linarith, hn1, by ring, by rw [e, hX0]; simp⟩
    · have hp := norm_pos_iff.mpr hX0
      refine ⟨‖X‖⁻¹ • X, by linarith, by linarith, ?_, by ring, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
      · rw [e, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  · rintro ⟨hT, a, b, n, ha, hb, hn, rfl, rfl⟩ v hv
    have h1 := abs_le.mp (abs_real_inner_le_norm v n)
    rw [hn, mul_one] at h1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right]
    rcases ha.eq_or_lt with rfl | ha'
    · nlinarith
    · nlinarith [mul_pos ha' (show 0 < 1 - inner ℝ v n by linarith),
        mul_nonneg hb (show 0 ≤ 1 + inner ℝ v n by linarith)]

/-- **"Now" is not shared.** Two events too far apart for light have some observer, slower than light, who sees
    them at the same time. -/
theorem same_time_for_someone (T : ℝ) (X : E) (h : |T| < ‖X‖) :
    ∃ v : E, ‖v‖ < 1 ∧ T - inner ℝ v X = 0 := by
  have hp : 0 < ‖X‖ := (abs_nonneg T).trans_lt h
  refine ⟨(T / ‖X‖ ^ 2) • X, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < ‖X‖ ^ 2 by positivity),
      show |T| / ‖X‖ ^ 2 * ‖X‖ = |T| / ‖X‖ by field_simp]
    exact (div_lt_one hp).mpr h
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity), sub_self]

end LightSteps

/-- **The fastest beat.** No wave on a truss turns by more than half a cycle in a tick, so a full cycle takes at
    least two ticks. -/
theorem fastest_beat {ι : Type*} [Fintype ι] (lam mu : ℝ) (θ : ι → ℝ) (h : 0 < tickPhase lam mu θ) :
    2 ≤ 2 * π / tickPhase lam mu θ := by
  rw [le_div_iff₀ h]
  have : tickPhase lam mu θ ≤ π := Real.arccos_le_pi _
  linarith

section Wells

/-- Time shown after N ticks by a clock at rest where the potential is φ (in units of c²): each tick strut there
    has length 1 + φ, to first order in φ (§86). -/
def restingClock (φ N : ℝ) : ℝ := N * (1 + φ)

/-- **Lower clocks run slow.** After the same N ticks two resting clocks differ by N times the difference in
    potential, so the one deeper in the well is behind. -/
theorem lower_clock_slow (φ₁ φ₂ N : ℝ) (hN : 0 < N) (h : φ₁ < φ₂) :
    restingClock φ₂ N - restingClock φ₁ N = N * (φ₂ - φ₁) ∧ restingClock φ₁ N < restingClock φ₂ N := by
  unfold restingClock
  constructor
  · ring
  · nlinarith

/-- Near the ground, one millimetre of height changes a clock's rate, g·h/c², by about 1.09 parts in 10¹⁹. -/
theorem millimetre_of_time :
    1.09e-19 < 9.80665 * 0.001 / SI.c ^ 2 ∧ 9.80665 * 0.001 / SI.c ^ 2 < 1.10e-19 := by
  constructor <;> norm_num [SI]

end Wells

section Beginnings
variable {V : Type*} [Fintype V] [Nonempty V]

/-- **A finite past has a beginning.** On a finite truss with no loops in time some event has nothing before it. -/
theorem first_moment (step : V → V → Prop) (h : ∀ x, ¬ Relation.TransGen step x x) :
    ∃ x, ∀ y, ¬ step y x := by
  obtain ⟨t, ht⟩ := time_of_acyclic step h
  obtain ⟨x, hx⟩ := Finite.exists_min t
  exact ⟨x, fun y hy => (ht y x hy).not_ge (hx y)⟩

/-- …and some event has nothing after it. -/
theorem last_moment (step : V → V → Prop) (h : ∀ x, ¬ Relation.TransGen step x x) :
    ∃ x, ∀ y, ¬ step x y := by
  obtain ⟨t, ht⟩ := time_of_acyclic step h
  obtain ⟨x, hx⟩ := Finite.exists_max t
  exact ⟨x, fun y hy => (ht x y hy).not_ge (hx y)⟩

end Beginnings

section Arrow
variable {S : Type*}

/-- **Time comes round again exactly when nothing is forgotten.** On finitely many states, a rule brings every
    state back after some number of ticks if and only if it never merges two states into one. -/
theorem returns_iff_remembers [Finite S] (F : S → S) :
    (∀ s, ∃ n, 0 < n ∧ F^[n] s = s) ↔ Function.Injective F := by
  constructor
  · intro h s s' hs
    obtain ⟨n, hn, e⟩ := h s
    obtain ⟨m, hm, e'⟩ := h s'
    have a : F^[m * n] s = s := by
      rw [mul_comm, Function.iterate_mul]; exact Function.iterate_fixed e m
    have b : F^[m * n] s' = s' := by
      rw [Function.iterate_mul]; exact Function.iterate_fixed e' n
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hm hn).ne'
    rw [hk, Function.iterate_succ_apply] at a b
    rw [← a, ← b, hs]
  · intro h s
    obtain ⟨n, hn, e⟩ := h.mem_periodicPts s
    exact ⟨n, hn, e⟩

/-- **A lasting arrow needs forgetting.** If some state of a finite truss never comes back, its rule sends two
    different states to the same one, so the past cannot be worked out from the present. -/
theorem arrow_needs_forgetting [Finite S] (F : S → S) (s : S) (h : ∀ n, 0 < n → F^[n] s ≠ s) :
    ∃ a b, a ≠ b ∧ F a = F b := by
  by_contra hc
  push Not at hc
  obtain ⟨n, hn, e⟩ := (returns_iff_remembers F).mpr (fun a b hab => by
    by_contra hne; exact hc a b hne hab) s
  exact h n hn e

end Arrow

/-! ## §95 Time travel

**To the future: yes.** Any factor is allowed. For every k ≥ 1 there is a speed below light at which a
traveller ages k times less than those at home (`future_is_open`). Only energy stands in the way.

**To the past: first, a way to send a message there.** If anything can outrun light *for every observer alike*,
then two friends moving apart can pass a note so that the answer comes before the question. The reply is early
exactly when v > 2w/(1 + w²), with w the speed of the signal (`reply_before_question`), and some v below light
always does it (`any_faster_than_light_breaks_time`). On a truss whose ticks all observers must obey, no signal,
however fast, can do this (`one_tick_count_no_loop`). So the hidden frame of the truss, which is the strongest
objection to QTS, is also what would make faster-than-light signals safe.

**What a loop in time demands.** Follow the world once round the loop: the rule F must bring it back as it was.
A history is a state s with F s = s.

* The grandfather paradox is a rule with no such state (`grandfather`).
* Every rule can be lived with exactly when there is at most one state to be in (`free_choice_needs_no_loop`).
  A loop in time and a real choice do not go together.
* Of the nⁿ rules on n states, (n − 1)ⁿ are paradoxes (`count_paradoxes`). For many states the share tends to
  1/e, about 37% (`share_of_paradoxes`).
* Added over all rules, the histories number exactly nⁿ (`one_history_on_average`). So a loop in time has
  **exactly one history on average**, whatever the number of states.
* If chances are allowed in place of certain states, every rule has a consistent history (`chance_heals_loops`).
  This is David Deutsch's way out (1991), in its classical form.

**What a loop forbids.** A quantity that never falls along time cannot change on a loop (`nothing_grows_on_a_loop`),
so a traveller whose memory only grows can never meet their own past (`memory_breaks_loops`).

**What others found first.** Lorenzo Gavassino (2024) showed, for a spaceship as a whole, that entropy must come
back on a closed path in time, that memories are wiped, and that energy levels become discrete. The truss gives
short proofs of the same facts for its own ticks. The count of histories and the theorem on two clocks are
simple once seen. We found no earlier source that reads them this way.

**Matter does not fit.** A wave on a loop of N ticks must come back in step, so N times its phase per tick is a
whole number of turns (`loop_keeps_whole_beats`). Two kinds of matter at rest whose beats have an irrational
ratio can therefore never share a loop, of any length (`two_clocks_close_the_door`).

**Heavy clocks gain.** On a truss a particle at rest beats at 2·arcsin(M/2) per tick, with M = mc²h/ħ, and not at M
(`rest_beat`). So it beats a little fast (`clock_runs_fast`), and one clock of mass a + b beats faster than the
beats of a and b added together (`heavy_clock_gains`). In smooth time the two are equal. This is a prediction of
the truss, by about M³/24 per tick. For atoms and a Planck-sized tick that is far too small to see.

**What is assumed.** Special relativity for the messages and for the traveller. For loops: a finite number of
states and one rule for the trip round. For the beats: the rule of matter of §66. Nothing here shows that loops in
time exist, and §16 shows that a truss with a clock has none. -/

/-- **Travel to the future is open.** For every k ≥ 1 some speed below light makes a traveller age k times less. -/
theorem future_is_open (T k : ℝ) (hT : 0 ≤ T) (hk : 1 ≤ k) :
    ∃ v : ℝ, 0 ≤ v ∧ v < 1 ∧ clockTime T (T • v) = T / k := by
  have h0 : 0 < k := by linarith
  have h1 : 0 ≤ 1 - (1 / k) ^ 2 := by
    have : 1 / k ≤ 1 := (div_le_one h0).mpr hk
    nlinarith [show 0 < 1 / k by positivity]
  refine ⟨√(1 - (1 / k) ^ 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos]
    nlinarith [show 0 < (1 / k) ^ 2 by positivity]
  · rw [moving_clock_slow T _ hT, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1, sub_sub_cancel,
      Real.sqrt_sq (by positivity)]
    ring

section Messages

/-- When the answer arrives. A signal goes out at speed w to a friend L away who recedes at v, and the friend
    answers at once with the same speed w *as the friend measures it*. -/
noncomputable def replyTime (L w v : ℝ) : ℝ := L / w + L * (1 - w * v) / (w - v)

/-- **The answer comes before the question** exactly when v > 2w/(1 + w²). -/
theorem reply_before_question (L w v : ℝ) (hL : 0 < L) (hw : 0 < w) (hv : v < w) :
    replyTime L w v < 0 ↔ 2 * w / (1 + w ^ 2) < v := by
  have h1 : 0 < w - v := by linarith
  have h2 : (0 : ℝ) < 1 + w ^ 2 := by positivity
  have e : replyTime L w v = L * (2 * w - v * (1 + w ^ 2)) / (w * (w - v)) := by
    unfold replyTime; field_simp; ring
  rw [e, div_lt_iff₀ (by positivity), zero_mul, div_lt_iff₀ h2]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hL.le (show 0 ≤ 2 * w - v * (1 + w ^ 2) by linarith)]
  · intro h
    exact mul_neg_of_pos_of_neg hL (by linarith)

/-- **Anything faster than light for every observer breaks time.** Some friend slower than light then answers
    before the question is sent. -/
theorem any_faster_than_light_breaks_time (L w : ℝ) (hL : 0 < L) (hw : 1 < w) :
    ∃ v, 0 < v ∧ v < 1 ∧ replyTime L w v < 0 := by
  have h2 : (0 : ℝ) < 1 + w ^ 2 := by positivity
  have h3 : 2 * w / (1 + w ^ 2) < 1 := by rw [div_lt_one h2]; nlinarith [sq_pos_of_pos (sub_pos.mpr hw)]
  have h4 : 0 < 2 * w / (1 + w ^ 2) := by positivity
  obtain ⟨v, hv, hv1⟩ := exists_between h3
  exact ⟨v, h4.trans hv, hv1, (reply_before_question L w v hL (by linarith) (by linarith)).mpr hv⟩

/-- Light itself never does. -/
theorem light_keeps_order (L v : ℝ) (hL : 0 < L) (hv : v < 1) : 0 < replyTime L 1 v := by
  have : replyTime L 1 v = 2 * L := by
    unfold replyTime
    rw [one_mul, mul_div_assoc, div_self (by linarith : (1 : ℝ) - v ≠ 0)]; ring
  linarith

/-- **One count of ticks, no time machine.** If every signal, however fast, arrives later by a count of ticks that
    all share, no chain of signals gets back to where and when it began. -/
theorem one_tick_count_no_loop {V : Type*} (signal : V → V → Prop) (tick : V → ℝ)
    (h : ∀ x y, signal x y → tick x < tick y) (x : V) : ¬ Relation.TransGen signal x x := by
  intro hx
  have : ∀ y, Relation.TransGen signal x y → tick x < tick y := by
    intro y hy
    induction hy with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact ih.trans (h _ _ h2)
  exact lt_irrefl _ (this x hx)

end Messages

section Loops
variable {S : Type*}

/-- **The grandfather paradox.** A loop that undoes its own cause has no history. -/
theorem grandfather : ¬ ∃ alive : Bool, (!alive) = alive := by
  rintro ⟨b, h⟩; cases b <;> simp at h

/-- **A loop in time leaves no room for choice.** Every rule round the loop has a consistent history exactly when
    there is only one state to be in. -/
theorem free_choice_needs_no_loop [Nonempty S] :
    (∀ F : S → S, ∃ s, F s = s) ↔ Subsingleton S := by
  classical
  constructor
  · intro h
    by_contra hs
    rw [not_subsingleton_iff_nontrivial] at hs
    choose F hF using fun s : S => exists_ne s
    obtain ⟨s, hs⟩ := h F
    exact hF s hs
  · intro _ F
    obtain ⟨s⟩ := ‹Nonempty S›
    exact ⟨s, Subsingleton.elim _ _⟩

variable [Fintype S] [DecidableEq S]

/-- Of the rules on n states, (n − 1)ⁿ have no consistent history. -/
theorem count_paradoxes :
    Fintype.card {F : S → S // ∀ s, F s ≠ s} = (Fintype.card S - 1) ^ Fintype.card S := by
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun s y => y ≠ s)), Fintype.card_pi]
  simp [Fintype.card_subtype_compl]

/-- **A loop in time has one history on average.** Added over all rules, the consistent histories are exactly as
    many as the rules. -/
theorem one_history_on_average [Nonempty S] :
    ∑ F : S → S, Fintype.card {s // F s = s} = Fintype.card (S → S) := by
  have h1 : ∀ F : S → S, Fintype.card {s // F s = s} = ∑ s, if F s = s then 1 else 0 := fun F => by
    rw [Fintype.card_subtype, Finset.card_filter]
  have h2 : ∀ s : S, (∑ F : S → S, if F s = s then 1 else 0)
      = Fintype.card S ^ (Fintype.card S - 1) := fun s => by
    have hp : (Finset.univ.filter fun F : S → S => F s = s)
        = Fintype.piFinset fun x => if x = s then {s} else Finset.univ := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h x
        by_cases hx : x = s
        · subst hx; simp [h]
        · simp [hx]
      · intro h; simpa using h s
    rw [← Finset.card_filter, hp, Fintype.card_piFinset,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    rw [Finset.prod_congr rfl fun x hx => by rw [ite_eq_right (Finset.ne_of_mem_erase hx)]]
    simp
  rw [Finset.sum_congr rfl fun F _ => h1 F, Finset.sum_comm, Finset.sum_congr rfl fun s _ => h2 s]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun]
  exact mul_pow_sub_one Fintype.card_ne_zero _

omit [DecidableEq S] in
/-- **Chance heals every loop.** If the traveller may meet a mixture of states in place of one certain state, every
    rule has a mixture that comes back unchanged. -/
theorem chance_heals_loops [Nonempty S] (F : S → S) :
    ∃ p : S → ℝ, (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧ ∀ A : S → ℝ, ∑ s, p s * A (F s) = ∑ s, p s * A s := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => F^[n] s₀
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  set a := F^[i] s₀
  set n := j - i
  have hn : 0 < n := Nat.sub_pos_of_lt hlt
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : F^[n] a = a := by
    change F^[j - i] (F^[i] s₀) = F^[i] s₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact e.symm
  have key : ∀ B : S → ℝ, ∑ s, (∑ k ∈ Finset.range n, if F^[k] a = s then (1 : ℝ) / n else 0) * B s
      = (∑ k ∈ Finset.range n, B (F^[k] a)) / n := fun B => by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [ite_mul, div_eq_inv_mul]
  refine ⟨fun s => ∑ k ∈ Finset.range n, if F^[k] a = s then (1 : ℝ) / n else 0, ?_, ?_, ?_⟩
  · exact fun s => Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
  · have := key fun _ => 1
    simpa [hn'] using this
  · intro A
    rw [key fun s => A (F s), key A]
    congr 1
    have h1 := Finset.sum_range_succ (fun k => A (F^[k] a)) n
    have h2 := Finset.sum_range_succ' (fun k => A (F^[k] a)) n
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id] at h1 h2
    rw [ha] at h1
    linarith

end Loops

/-- **More than a third of all loops are paradoxes.** With many states the share without a history tends to 1/e. -/
theorem share_of_paradoxes :
    Tendsto (fun n : ℕ => ((n : ℝ) - 1) ^ n / (n : ℝ) ^ n) atTop (𝓝 (exp (-1))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-1)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← div_pow]; congr 1; field_simp; ring

section Growth
variable {V : Type*}

/-- **Nothing grows on a loop.** A quantity that never falls along time is the same all the way round. -/
theorem nothing_grows_on_a_loop (step : V → V → Prop) (m : V → ℝ) (h : ∀ x y, step x y → m x ≤ m y)
    {x y : V} (hxy : Relation.TransGen step x y) (hyx : Relation.TransGen step y x) : m x = m y := by
  have : ∀ a b, Relation.TransGen step a b → m a ≤ m b := by
    intro a b hab
    induction hab with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact ih.trans (h _ _ h2)
  exact le_antisymm (this x y hxy) (this y x hyx)

/-- **Memory breaks loops.** If memory never fades along time and something new is learned on the way from x to y,
    there is no way back from y to x. -/
theorem memory_breaks_loops {M : Type*} (step : V → V → Prop) (knows : V → Set M)
    (h : ∀ x y, step x y → knows x ⊆ knows y) {x y : V} (_ : Relation.TransGen step x y)
    (new : ∃ f, f ∈ knows y ∧ f ∉ knows x) : ¬ Relation.TransGen step y x := by
  intro hyx
  obtain ⟨f, hf, hf'⟩ := new
  have : ∀ a b, Relation.TransGen step a b → knows a ⊆ knows b := by
    intro a b hab
    induction hab with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact ih.trans (h _ _ h2)
  exact hf' (this y x hyx hf)

end Growth

section Beats

/-- **A loop keeps only whole beats.** A wave that turns by Ω each tick fits a loop of N ticks exactly when N·Ω is a
    whole number of turns. -/
theorem loop_keeps_whole_beats (N : ℕ) (Ω : ℝ) :
    Complex.exp (Ω * Complex.I) ^ N = 1 ↔ ∃ k : ℤ, N * Ω = 2 * π * k := by
  rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  constructor
  · intro h
    have := congrArg Complex.im h
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  · intro h
    have h' : ((N : ℂ) * (Ω : ℂ)) = 2 * π * k := by exact_mod_cast h
    rw [← mul_assoc, h']; ring

/-- **Two clocks close the door.** If the beats of two kinds of matter have an irrational ratio, no loop in time, of
    any length, can hold both at rest. -/
theorem two_clocks_close_the_door (Ω₁ Ω₂ : ℝ) (h : Irrational (Ω₁ / Ω₂)) (N : ℕ) (hN : N ≠ 0) :
    ¬ (Complex.exp (Ω₁ * Complex.I) ^ N = 1 ∧ Complex.exp (Ω₂ * Complex.I) ^ N = 1) := by
  rw [loop_keeps_whole_beats, loop_keeps_whole_beats]
  rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  refine h ⟨(k : ℚ) / l, ?_⟩
  have : Ω₁ / Ω₂ = (N * Ω₁) / (N * Ω₂) := by rw [mul_div_mul_left _ _ hN']
  rw [this, hk, hl, mul_div_mul_left _ _ (by positivity : (2 * π : ℝ) ≠ 0)]
  push_cast; rfl

/-- The beat, per tick, of a particle at rest, with M = mc²h/ħ. -/
noncomputable def restBeat (M : ℝ) : ℝ := 2 * arcsin (M / 2)

/-- That is the beat the rule of matter of §66 gives at rest. -/
theorem rest_beat {ι : Type*} [Fintype ι] (lam M : ℝ) (h0 : 0 ≤ M) (h2 : M ≤ 2) :
    tickPhase lam (M ^ 2 / 2) (fun _ : ι => 0) = restBeat M := by
  have a0 := Real.arcsin_nonneg.mpr (show 0 ≤ M / 2 by linarith)
  have a1 := Real.arcsin_le_pi_div_two (M / 2)
  have hs := Real.sin_arcsin (show -1 ≤ M / 2 by linarith) (by linarith)
  have hc : 1 - M ^ 2 / 2 = cos (restBeat M) := by
    unfold restBeat
    rw [Real.cos_two_mul, Real.cos_sq', hs]; ring
  unfold tickPhase
  simp only [Real.cos_zero, sub_self, Finset.sum_const_zero, mul_zero, sub_zero]
  rw [hc, Real.arccos_cos] <;> unfold restBeat <;> linarith

/-- **Every clock on a truss runs a little fast**: a particle at rest beats faster than its mass alone would say. -/
theorem clock_runs_fast (M : ℝ) (h0 : 0 < M) (h2 : M ≤ 2) : M < restBeat M := by
  have a0 := Real.arcsin_pos.mpr (show 0 < M / 2 by linarith)
  have hs := Real.sin_arcsin (show -1 ≤ M / 2 by linarith) (by linarith)
  have := Real.sin_lt a0
  unfold restBeat; linarith

/-- **Heavy clocks gain.** One clock of mass a + b beats faster than the beats of a and b added together. In smooth
    time the two would be equal. -/
theorem heavy_clock_gains (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ 2) :
    restBeat a + restBeat b < restBeat (a + b) := by
  have hu := Real.arcsin_pos.mpr (show 0 < a / 2 by linarith)
  have hv := Real.arcsin_pos.mpr (show 0 < b / 2 by linarith)
  have hu2 : arcsin (a / 2) < π / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  have hv2 : arcsin (b / 2) < π / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  have su := Real.sin_arcsin (show -1 ≤ a / 2 by linarith) (by linarith)
  have sv := Real.sin_arcsin (show -1 ≤ b / 2 by linarith) (by linarith)
  set u := arcsin (a / 2)
  set v := arcsin (b / 2)
  have cu : cos u < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hu
    simpa using this
  have cv : cos v < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hv
    simpa using this
  have cv0 : 0 < cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, hv2⟩
  have hle : u + v ≤ π / 2 := by
    by_contra hc
    push Not at hc
    have h1 : sin (π / 2 - v) < sin u :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hu2.le (by linarith)
    rw [Real.sin_pi_div_two_sub] at h1
    nlinarith [Real.sin_sq_add_cos_sq v, show 0 < sin v by rw [sv]; linarith]
  have hsin : sin (u + v) < (a + b) / 2 := by
    rw [Real.sin_add, su, sv]
    nlinarith
  have : u + v < arcsin ((a + b) / 2) := by
    rw [← Real.arcsin_sin (by linarith : -(π / 2) ≤ u + v) hle]
    refine Real.arcsin_lt_arcsin ?_ hsin (by linarith)
    exact Real.neg_one_le_sin _
  unfold restBeat; linarith

end Beats

/-! ## §96 Minds and memory

**This section does not explain consciousness.** No theorem here says what it is like to be someone, or that a truss
can feel. That is not a statement about struts and numbers, and nobody has a proof. What can be proved is what *any*
mind must obey if it is made of parts, lives in time and remembers.

**A moment has width.** News from both ends of something of size d cannot meet sooner than d/2 later, and exactly
then only halfway (`moment_has_width`, `meeting_point`). So no mind with size has an instant "now": its present is a
stretch of time. For a brain 15 cm across and nerve signals at 100 m/s that is at least 0.75 milliseconds
(`moment_of_a_brain`).

**Remembering costs forgetting.** A memory that can always take in what it sees, whatever it held before, must merge
different pasts (`remembering_forgets`). So on a finite truss some state never comes back
(`memory_makes_an_arrow`): **whatever can always remember lives in a time that runs one way.** A perfect copy that
forgets nothing works only if the page was blank (`blank_page_remembers`).

**No mind holds itself.** A mind cannot carry inside it a picture of each of its own possible yes-or-no answers
(`no_complete_self_portrait`).

**No fortune teller for the contrary.** Someone told the forecast of their own choice can make it false, whatever it
was. That is possible for anyone with at least two options (`forecast_can_be_broken`), and it is the same theorem as
the grandfather paradox of §95: news from your own future is a loop in time (`forecast_is_a_loop`).

**What is known.** The cost of memory is due to Rolf Landauer (1961) and Charles Bennett. The self-portrait is Georg
Cantor's diagonal argument. The forecast argument is old in philosophy. What QTS adds is where they come from: the
same struts, ticks and loops as the rest of time.

**What is assumed.** Signals no faster than light (or than the nerves), finitely many states, and that a mind can be
described by states and a rule. Whether that is all there is to a mind is not assumed and not decided. -/

section Width
variable {E : Type*} [NormedAddCommGroup E]

/-- **A moment has width.** If news from two places reaches one point within a time T, at speed c, the places are at
    most 2cT apart. So parts a distance d apart share nothing sooner than d/(2c). -/
theorem moment_has_width (a b p : E) (c T : ℝ) (ha : ‖p - a‖ ≤ c * T) (hb : ‖p - b‖ ≤ c * T) :
    ‖a - b‖ ≤ 2 * (c * T) := by
  have : a - b = (p - b) - (p - a) := by abel
  rw [this]
  linarith [norm_sub_le (p - b) (p - a)]

/-- Halfway between, the two meet exactly that soon. -/
theorem meeting_point [NormedSpace ℝ E] (a b : E) :
    ‖midpoint ℝ a b - a‖ = ‖a - b‖ / 2 ∧ ‖midpoint ℝ a b - b‖ = ‖a - b‖ / 2 := by
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_midpoint_left, dist_midpoint_right]
  norm_num
  ring

/-- For a brain 15 cm across with signals at 100 m/s, the shortest shared moment is 0.75 milliseconds. -/
theorem moment_of_a_brain (T : ℝ) (h : (0.15 : ℝ) ≤ 2 * (100 * T)) : 0.00075 ≤ T := by linarith

end Width

section Memory
variable {X M : Type*}

/-- **Remembering costs forgetting.** A memory that always ends up holding what was seen, whatever it held before,
    sends two different pasts to the same present. -/
theorem remembering_forgets [Nonempty X] [Nontrivial M] (learn : X × M → X × M) (note : X → M)
    (h : ∀ x m, learn (x, m) = (x, note x)) : ¬ Function.Injective learn := by
  intro hi
  obtain ⟨m, m', hm⟩ := exists_pair_ne M
  obtain ⟨x⟩ := ‹Nonempty X›
  exact hm (Prod.ext_iff.mp (hi ((h x m).trans (h x m').symm))).2

/-- **Memory makes an arrow.** In a finite world with such a memory, some state never comes back. -/
theorem memory_makes_an_arrow [Finite X] [Finite M] [Nonempty X] [Nontrivial M] (learn : X × M → X × M)
    (note : X → M) (h : ∀ x m, learn (x, m) = (x, note x)) :
    ∃ s, ∀ n, 0 < n → learn^[n] s ≠ s := by
  by_contra hc
  push Not at hc
  exact remembering_forgets learn note h ((returns_iff_remembers learn).mp hc)

/-- **A blank page remembers for free.** Adding the note to what is there forgets nothing, and gives the note itself
    exactly when the page was blank. -/
theorem blank_page_remembers [AddGroup M] (note : X → M) :
    Function.Injective (fun s : X × M => (s.1, s.2 + note s.1)) ∧ ∀ x m, m + note x = note x ↔ m = 0 := by
  refine ⟨?_, fun x m => by simp⟩
  rintro ⟨x, m⟩ ⟨y, n⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simpa using h

end Memory

section Limits
variable {S : Type*}

/-- **No mind holds itself.** If every inner state is a picture of a pattern of yes-or-no answers to all inner states,
    some pattern is missing. -/
theorem no_complete_self_portrait (picture : S → S → Bool) : ∃ answer : S → Bool, ∀ s, picture s ≠ answer :=
  ⟨fun s => !picture s s, fun s h => by have := congrFun h s; simp at this⟩

/-- **A forecast can be broken.** Anyone with at least two options has a way of acting that makes every forecast
    told to them false. -/
theorem forecast_can_be_broken [Nontrivial S] : ∃ act : S → S, ∀ told, act told ≠ told := by
  choose act h using fun s : S => exists_ne s
  exact ⟨act, h⟩

/-- **A forecast is a loop in time.** Every way of acting leaves room for a true forecast, told in advance, exactly
    when there is only one option. This is `free_choice_needs_no_loop` of §95, read for news in place of travellers. -/
theorem forecast_is_a_loop [Nonempty S] :
    (∀ act : S → S, ∃ told, act told = told) ↔ Subsingleton S := free_choice_needs_no_loop

end Limits

/-! ## §97 Coupled sources

What a correction to the matter source of §85 must do once matter no longer follows its free wave rule.
Preliminary algebra: nothing here recovers the nonlinear equations of general relativity. -/

namespace CoupledAction

/-- The free matter equation residual controls the exact source divergence. -/
theorem residual_identity (w : Fin 4 → ℝ) (M : ℝ) (q r : Node → ℝ)
    (rule : ∀ x, wave w q x = M * q x + r x) (j : Fin 4) (x : Node) :
    ∑ i, w i * back i (matter q i j) x =
      q (x + step j) * r x - q x * r (x + step j) := by
  rw [push_law w (fun y => M * q y + r y) q rule j x]
  ring

/-- A correction to the matter source must carry the opposite divergence.
    This is a necessary condition, not an existence theorem. -/
theorem correction_required (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0)
    (κ : ℝ) (hκ : κ ≠ 0) (h C : Fin 4 → Fin 4 → Node → ℝ)
    (q : Node → ℝ)
    (law : ∀ i j, bend w h i j = κ • (matter q i j + C i j))
    (j : Fin 4) :
    (∑ i, w i • backL i (C i j)) =
      -(∑ i, w i • backL i (matter q i j)) := by
  have e := only_conserved_sources w hw κ hκ h
    (fun i j => matter q i j + C i j) law j
  simp only [map_add, smul_add, Finset.sum_add_distrib] at e
  exact eq_neg_of_add_eq_zero_right e

/-- A scalar interaction prototype: exact mixed finite variation. -/
noncomputable def interaction (c h q : ℝ) : ℝ := c * h * q ^ 2

theorem mixed_variation (c h q u v : ℝ) :
    interaction c (h + u) (q + v) - interaction c (h + u) q -
      interaction c h (q + v) + interaction c h q =
      c * u * (2 * q * v + v ^ 2) := by
  unfold interaction
  ring

end CoupledAction

/-! ## §98 Full gravity

The nonlinear equations of gravity on a truss of four-dimensional blocks.

* **Light decides.** Gravity's weak law along nine struts of light fixes all of it, except one constant Λ. Jacobson
  (1995) used the same step on smooth spacetime.
* **Schläfli's identity**, assumed in §18, is proved here in four dimensions, for any truss.
* **Full gravity.** With it, stationary action gives Regge's equations with nothing assumed about the geometry.

What is not proved. Blocks here have ordinary (Euclidean) angles; §100 adds time. That solutions of Regge's equations
close in on Einstein's when the struts are short is the conclusion of published studies; §101 proves the step for the rule
of §85. Stationary action (see §102), the area law for it and the coupling to matter are assumed, and G and Λ are not predicted. Every triangle is
compared with a full turn, so the truss has no edge. -/

namespace FullGravity

/-! ### Light decides -/
section Light

/-- A direction that light can take, for struts of weight w. -/
def IsLight (w k : Fin 4 → ℝ) : Prop := ∑ i, (w i)⁻¹ * k i ^ 2 = 0

/-- The flat geometry of the truss. -/
noncomputable def flat (w : Fin 4 → ℝ) (i j : Fin 4) : ℝ := if i = j then (w i)⁻¹ else 0

/-- Nine light directions: both ways along each axis, and three slanted ones. -/
noncomputable def nine : Fin 9 → Fin 4 → ℝ :=
  ![![1, 1, 0, 0], ![1, -1, 0, 0], ![1, 0, 1, 0], ![1, 0, -1, 0], ![1, 0, 0, 1], ![1, 0, 0, -1],
    ![5, 3, 4, 0], ![5, 0, 3, 4], ![5, 4, 0, 3]]

/-- All nine are directions of light. -/
theorem nine_are_light (a : Fin 9) : IsLight (lightWeights 1) (nine a) := by
  fin_cases a <;> simp [IsLight, nine, lightWeights, Fin.sum_univ_four] <;> norm_num

/-- **Nine struts of light are enough.** A symmetric tensor that stretches none of them is a multiple of the
    flat geometry. -/
theorem nine_light_struts (S : Fin 4 → Fin 4 → ℝ) (sym : ∀ i j, S i j = S j i)
    (zero : ∀ a, stretch S (nine a) = 0) : ∃ φ : ℝ, ∀ i j, S i j = φ * flat (lightWeights 1) i j := by
  have z := fun a => zero a
  simp only [stretch, Fin.sum_univ_four] at z
  have z0 := z 0; have z1 := z 1; have z2 := z 2; have z3 := z 3; have z4 := z 4
  have z5 := z 5; have z6 := z 6; have z7 := z 7; have z8 := z 8
  simp [nine] at z0 z1 z2 z3 z4 z5 z6 z7 z8
  have s1 := sym 1 0; have s2 := sym 2 0; have s3 := sym 3 0
  have s4 := sym 2 1; have s5 := sym 3 1; have s6 := sym 3 2
  refine ⟨-S 0 0, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [flat, lightWeights] <;> linarith

/-- Where each of the ten numbers of a symmetric tensor sits. -/
def slot : Fin 4 → Fin 4 → Fin 10 := ![![0, 1, 2, 3], ![1, 4, 5, 6], ![2, 5, 7, 8], ![3, 6, 8, 9]]

/-- **Eight never are**, whichever directions they take. -/
theorem eight_are_not_enough (k : Fin 8 → Fin 4 → ℝ) : ∃ S : Fin 4 → Fin 4 → ℝ, (∀ i j, S i j = S j i) ∧
    (∀ a, stretch S (k a) = 0) ∧ ¬ ∃ φ : ℝ, ∀ i j, S i j = φ * flat (lightWeights 1) i j := by
  let f : (Fin 10 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) :=
    { toFun := fun v => Fin.cons (v 9) fun a => stretch (fun i j => v (slot i j)) (k a)
      map_add' := fun u v => by
        funext a; refine Fin.cases ?_ (fun a => ?_) a
        · simp
        · simp only [Fin.cons_succ, Pi.add_apply, stretch, ← Finset.sum_add_distrib, add_mul]
      map_smul' := fun c v => by
        funext a; refine Fin.cases ?_ (fun a => ?_) a
        · simp
        · simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, stretch, Finset.mul_sum, RingHom.id_apply,
            mul_assoc] }
  have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp hk
  rw [LinearMap.mem_ker] at hv
  refine ⟨fun i j => v (slot i j), fun i j => by fin_cases i <;> fin_cases j <;> rfl,
    fun a => by have := congrFun hv a.succ; simpa [f] using this, ?_⟩
  rintro ⟨φ, h⟩
  have h9 : v 9 = 0 := by have := congrFun hv 0; simpa [f] using this
  have p : φ = 0 := by have := h 3 3; simp [slot, flat, lightWeights, h9] at this; exact this.symm
  subst p
  apply hne
  have all : ∀ i j, v (slot i j) = 0 := fun i j => by simpa using h i j
  funext n
  fin_cases n
  exacts [all 0 0, all 0 1, all 0 2, all 0 3, all 1 1, all 1 2, all 1 3, all 2 2, all 2 3, all 3 3]

/-- The same for any weight of the ticks. -/
theorem light_decides (lam : ℝ) (hl : 0 < lam) (S : Fin 4 → Fin 4 → ℝ) (sym : ∀ i j, S i j = S j i)
    (zero : ∀ k, IsLight (lightWeights lam) k → stretch S k = 0) :
    ∃ φ : ℝ, ∀ i j, S i j = φ * flat (lightWeights lam) i j := by
  set c := √lam with hc
  have c0 : 0 < c := Real.sqrt_pos.mpr hl
  have cc : c ^ 2 = lam := Real.sq_sqrt hl.le
  let r : Fin 4 → ℝ := ![c⁻¹, 1, 1, 1]
  have z : ∀ a, stretch (fun i j => S i j * r i * r j) (nine a) = 0 := fun a => by
    have l : IsLight (lightWeights lam) (fun i => r i * nine a i) := by
      have := nine_are_light a
      simp only [IsLight, Fin.sum_univ_four, lightWeights, r] at this ⊢
      simp at this ⊢
      have e : lam * (c⁻¹ * nine a 0) ^ 2 = nine a 0 ^ 2 := by rw [← cc]; field_simp
      linarith
    rw [← zero _ l]
    simp only [stretch]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨φ, h⟩ := nine_light_struts _ (fun i j => by simp only [sym i j]; ring) z
  refine ⟨φ, fun i j => ?_⟩
  have e := h i j
  fin_cases i <;> fin_cases j <;> simp [flat, lightWeights, r] at e ⊢ <;>
    try first | exact e | (rcases e with e | e <;> [exact e; exact absurd e c0.ne'])
  rw [← cc]; field_simp at e; linarith

/-- Bending is symmetric when the stretch is. -/
theorem bend_symm (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (sym : ∀ i j, h i j = h j i) (i j : Fin 4) :
    bend w h i j = bend w h j i := by
  by_cases e : i = j
  · rw [e]
  · simp only [bend, e, Ne.symm e, ite_false, sym i j, aheadL_comm i j]; abel

/-- A number that no step changes is the same everywhere. -/
theorem same_everywhere (φ : Node → ℝ) (flat : ∀ j, backL j φ = 0) (x y : Node) : φ x = φ y := by
  have one : ∀ j (z : Node), φ (z + step j) = φ z := fun j z => by
    have := congrFun (flat j) (z + step j)
    simp only [backL, LinearMap.coe_mk, AddHom.coe_mk, back, step, add_sub_cancel_right, Pi.zero_apply] at this
    simp only [step]; linarith
  have many : ∀ j (n : ℤ) (z : Node), φ (z + n • step j) = φ z := fun j n => by
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [add_smul, one_smul, ← add_assoc, one, ih]
    | pred n ih => intro z; rw [← one j, sub_smul, one_smul, add_assoc, sub_add_cancel, ih]
  have e : x = y + (x 0 - y 0) • step 0 + (x 1 - y 1) • step 1 + (x 2 - y 2) • step 2 + (x 3 - y 3) • step 3 := by
    funext i; fin_cases i <;> simp [step]
  rw [e, many, many, many, many]

/-- **Einstein's weak equations from light alone.** If gravity obeys its law along every strut of light, and the
    source is conserved, then the whole law holds, with one constant Λ shared by the whole truss. -/
theorem einstein_from_light (lam : ℝ) (hl : 0 < lam) (κ : ℝ) (h S : Fin 4 → Fin 4 → Node → ℝ)
    (hs : ∀ i j, h i j = h j i) (Ss : ∀ i j, S i j = S j i)
    (kept : ∀ j, ∑ i, lightWeights lam i • backL i (S i j) = 0)
    (law : ∀ x k, IsLight (lightWeights lam) k →
      stretch (fun i j => bend (lightWeights lam) h i j x) k = κ * stretch (fun i j => S i j x) k) :
    ∃ Λ : ℝ, ∀ i j x, bend (lightWeights lam) h i j x = κ * S i j x + Λ * flat (lightWeights lam) i j := by
  have w0 : ∀ i, lightWeights lam i ≠ 0 := fun i => by fin_cases i <;> simp [lightWeights, hl.ne']
  have pt : ∀ x, ∃ φ : ℝ, ∀ i j, bend (lightWeights lam) h i j x - κ * S i j x
      = φ * flat (lightWeights lam) i j := fun x => by
    refine light_decides lam hl _ (fun i j => by rw [bend_symm _ h hs i j, Ss i j]) fun k hk => ?_
    have := law x k hk
    simp only [stretch, Finset.mul_sum] at this ⊢
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  choose φ hφ using pt
  have eq : ∀ i j, bend (lightWeights lam) h i j
      = κ • S i j + flat (lightWeights lam) i j • φ := fun i j => by
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hφ x i j]
  have const : ∀ j, backL j φ = 0 := fun j => by
    have b := bend_conserved (lightWeights lam) w0 h j
    have c : ∑ i, lightWeights lam i • κ • backL i (S i j) = 0 := by
      simp_rw [smul_comm _ κ]; rw [← Finset.smul_sum, kept j, smul_zero]
    simp only [eq, map_add, map_smul, smul_add, Finset.sum_add_distrib] at b
    rw [c, zero_add, Finset.sum_eq_single j (fun i _ hi => by simp [flat, hi]) (by simp)] at b
    simpa [flat, smul_smul, w0 j] using b
  refine ⟨φ 0, fun i j x => ?_⟩
  rw [← same_everywhere φ const x 0]; linarith [hφ x i j]
end Light

/-! ### Schläfli's identity in four dimensions -/
section Block

/-- If walls always close up, the changes in their angles cancel. True for any signature. -/
theorem closing_costs_nothing {ι : Type*} [Fintype ι] (c : ι → ι → ℝ → ℝ) (u : ι → ℝ → ℝ) (c' : ι → ι → ℝ)
    (u' : ι → ℝ) (t : ℝ) (sym : ∀ a b, c a b t = c b a t)
    (closed : ∀ a, ∀ᶠ s in 𝓝 t, ∑ b, c a b s * u b s = 0)
    (dc : ∀ a b, HasDerivAt (c a b) (c' a b) t) (du : ∀ a, HasDerivAt (u a) (u' a) t) :
    ∑ a, ∑ b, u a t * u b t * c' a b = 0 := by
  have d : ∀ a, ∑ b, (c' a b * u b t + c a b t * u' b) = 0 := fun a => by
    have h1 : HasDerivAt (fun s => ∑ b, c a b s * u b s) (∑ b, (c' a b * u b t + c a b t * u' b)) t :=
      HasDerivAt.fun_sum fun b _ => (dc a b).mul (du b)
    have h2 : HasDerivAt (fun s => ∑ b, c a b s * u b s) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (closed a)
    exact h1.unique h2
  have swap : ∑ a, ∑ b, u a t * (c a b t * u' b) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := (closed b).self_of_nhds
    calc ∑ a, u a t * (c a b t * u' b) = (∑ a, c b a t * u a t) * u' b := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by rw [sym a b]; ring
      _ = 0 := by rw [this, zero_mul]
  have all : ∑ a, u a t * ∑ b, (c' a b * u b t + c a b t * u' b) = 0 := by simp [d]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, swap, add_zero] at all
  rw [← all]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The table of squared lengths of a block with five corners, bordered by ones (Cayley–Menger). -/
noncomputable def table (s : Fin 5 → Fin 5 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j =>
  Fin.cases (Fin.cases 0 (fun _ => 1) j) (fun a => Fin.cases 1 (fun b => -s a b / 2) j) i

/-- How walls a and b of a block meet: a minor of the table. Wall a lies opposite corner a. -/
noncomputable def wall (s : Fin 5 → Fin 5 → ℝ) (a b : Fin 5) : ℝ := (table s).adjugate a.succ b.succ

theorem table_symm (s : Fin 5 → Fin 5 → ℝ) (h : ∀ a b, s a b = s b a) : (table s).transpose = table s := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp [table, h]

theorem wall_symm (s : Fin 5 → Fin 5 → ℝ) (h : ∀ a b, s a b = s b a) (a b : Fin 5) : wall s a b = wall s b a := by
  have := Matrix.adjugate_transpose (table s)
  rw [table_symm s h] at this
  exact (congrFun (congrFun this b.succ) a.succ)

/-- The walls of a block close up. -/
theorem walls_close (s : Fin 5 → Fin 5 → ℝ) (a : Fin 5) : ∑ b, wall s b a = 0 := by
  have := congrFun (congrFun (Matrix.mul_adjugate (table s)) 0) a.succ
  simpa [Matrix.mul_apply, Fin.sum_univ_succ (n := 5), table, wall, Matrix.one_apply, (Fin.succ_ne_zero a).symm] using this

/-- Sixteen times the squared area of a triangle, from its squared sides. -/
noncomputable def heron3 (x y z : ℝ) : ℝ := (x + y + z) ^ 2 - 2 * (x ^ 2 + y ^ 2 + z ^ 2)

open Matrix in
/-- Jacobi's rule for a 2×2 minor of the adjugate. -/
theorem jacobi_last (M : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ) (h : M.det ≠ 0) :
    M.adjugate.toBlocks₂₂.det = M.det * M.toBlocks₁₁.det := by
  have e : M * fromBlocks 1 M.adjugate.toBlocks₁₂ 0 M.adjugate.toBlocks₂₂
      = fromBlocks M.toBlocks₁₁ 0 M.toBlocks₂₁ (M.det • 1) := by
    have k : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ * fromBlocks M.adjugate.toBlocks₁₁
        M.adjugate.toBlocks₁₂ M.adjugate.toBlocks₂₁ M.adjugate.toBlocks₂₂ = M.det • 1 := by
      rw [fromBlocks_toBlocks, fromBlocks_toBlocks]; exact Matrix.mul_adjugate M
    have b : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := (fromBlocks_toBlocks M).symm
    refine (congrArg (· * fromBlocks 1 M.adjugate.toBlocks₁₂ 0 M.adjugate.toBlocks₂₂) b).trans ?_
    show fromBlocks _ _ _ _ * _ = _
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul] at k
    have k' := fromBlocks_inj.mp k
    rw [fromBlocks_multiply]
    refine fromBlocks_inj.mpr ⟨by simp, ?_, by simp, ?_⟩
    · simpa using k'.2.1
    · simpa using k'.2.2.2
  have d := congrArg Matrix.det e
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul, det_smul, det_one] at d
  simp at d
  have : M.det * M.adjugate.toBlocks₂₂.det = M.det * (M.det * M.toBlocks₁₁.det) := by rw [d]; ring
  exact mul_left_cancel₀ h this

/-- Four rows and two rows make six. -/
def split : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv

theorem split_inr : split (Sum.inr 0) = Fin.succ 3 ∧ split (Sum.inr 1) = Fin.succ 4 := ⟨rfl, rfl⟩

theorem corner_table (s : Fin 5 → Fin 5 → ℝ) (sym : ∀ a b, s a b = s b a) (diag : ∀ a, s a a = 0) :
    ((table s).submatrix split split).toBlocks₁₁ = !![0, 1, 1, 1; 1, 0, -s 0 1 / 2, -s 2 0 / 2;
      1, -s 0 1 / 2, 0, -s 1 2 / 2; 1, -s 2 0 / 2, -s 1 2 / 2, 0] := by
  ext p q
  rw [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply]
  fin_cases p <;> fin_cases q <;>
    first
    | rfl
    | exact congrArg (fun z => -z / 2) (sym _ _)
    | (show -s _ _ / 2 = (0 : ℝ); rw [diag]; norm_num)

theorem corner_det (x y z : ℝ) : Matrix.det !![0, 1, 1, 1; 1, 0, -x / 2, -z / 2;
      1, -x / 2, 0, -y / 2; 1, -z / 2, -y / 2, 0] = -heron3 x y z / 4 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, heron3]
  ring

theorem area_last (s : Fin 5 → Fin 5 → ℝ) (sym : ∀ a b, s a b = s b a) (diag : ∀ a, s a a = 0)
    (h : (table s).det ≠ 0) :
    4 * (wall s 3 3 * wall s 4 4 - wall s 3 4 ^ 2) = -(table s).det * heron3 (s 0 1) (s 1 2) (s 2 0) := by
  have hd : ((table s).submatrix split split).det = (table s).det := Matrix.det_submatrix_equiv_self split _
  have j := jacobi_last ((table s).submatrix split split) (by rw [hd]; exact h)
  rw [hd, Matrix.adjugate_submatrix_equiv_self, Matrix.det_fin_two, corner_table s sym diag, corner_det] at j
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, split_inr.1, split_inr.2] at j
  have w := wall_symm s sym 4 3
  simp only [wall] at w ⊢
  rw [w] at j
  linear_combination 4 * j

theorem wall_perm (s : Fin 5 → Fin 5 → ℝ) (ρ : Equiv.Perm (Fin 5)) :
    (table fun a b => s (ρ a) (ρ b)).det = (table s).det ∧
    ∀ a b, wall (fun a b => s (ρ a) (ρ b)) a b = wall s (ρ a) (ρ b) := by
  let σ : Fin 6 ≃ Fin 6 := (finSuccEquiv 5).trans ((Equiv.optionCongr ρ).trans (finSuccEquiv 5).symm)
  have s0 : σ 0 = 0 := by simp [σ]
  have s1 : ∀ a : Fin 5, σ a.succ = (ρ a).succ := fun a => by simp [σ]
  have e : (table fun a b => s (ρ a) (ρ b)) = (table s).submatrix σ σ := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [s0, s1, table]
  refine ⟨by rw [e, Matrix.det_submatrix_equiv_self], fun a b => ?_⟩
  rw [wall, e, Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply, s1, s1, wall]

/-- Sixteen times the squared area of a triangle t, summed over its corners. -/
noncomputable def area16 {W : Type*} (q : W → W → ℝ) (t : Finset W) : ℝ :=
  (∑ x ∈ t, ∑ y ∈ t, q x y / 2) ^ 2 - ∑ x ∈ t, ∑ y ∈ t, q x y ^ 2

/-- **The angle between two walls and the area of the triangle they share** are tied by the volume. -/
theorem hinge_area (s : Fin 5 → Fin 5 → ℝ) (sym : ∀ a b, s a b = s b a) (diag : ∀ a, s a a = 0)
    (h : (table s).det ≠ 0) (a b : Fin 5) (hab : a ≠ b) :
    4 * (wall s a a * wall s b b - wall s a b ^ 2) = -(table s).det * area16 s (Finset.univ \ {a, b}) := by
  obtain ⟨ρ, rfl, rfl⟩ : ∃ ρ : Equiv.Perm (Fin 5), ρ 3 = a ∧ ρ 4 = b := by
    revert a b; decide +kernel
  obtain ⟨hd, hw⟩ := wall_perm s ρ
  have := area_last (fun a b => s (ρ a) (ρ b)) (fun _ _ => sym _ _) (fun _ => diag _) (by rw [hd]; exact h)
  rw [hw, hw, hw, hd] at this
  rw [this]
  have t : (Finset.univ \ {ρ 3, ρ 4} : Finset (Fin 5)) = ({0, 1, 2} : Finset (Fin 5)).map ρ.toEmbedding := by
    ext x; obtain ⟨y, rfl⟩ := ρ.surjective x
    fin_cases y <;> simp
  have n : ∀ f : Fin 5 → ℝ, ∑ x ∈ (Finset.univ \ {ρ 3, ρ 4} : Finset (Fin 5)), f x = f (ρ 0) + f (ρ 1) + f (ρ 2) :=
    fun f => by rw [t, Finset.sum_map]; simp [Finset.sum_insert, add_assoc]
  simp only [area16, n, heron3, diag, sym (ρ 1) (ρ 0), sym (ρ 2) (ρ 1), sym (ρ 0) (ρ 2)]
  ring

/-- Determinants change smoothly. -/
theorem det_smooth {n : Type*} [Fintype n] [DecidableEq n] (M : ℝ → Matrix n n ℝ)
    (h : ∀ i j, Differentiable ℝ fun t => M t i j) : Differentiable ℝ fun t => (M t).det := by
  simp only [Matrix.det_apply]
  refine Differentiable.fun_sum fun σ _ => Differentiable.const_smul ?_ _
  exact Differentiable.fun_finsetProd fun i _ => h _ _

theorem table_smooth (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b) (i j : Fin 6) :
    Differentiable ℝ fun t => table (s t) i j := by
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_const _
  · exact ((h a b).neg).div_const 2

theorem wall_smooth (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b) (a b : Fin 5) :
    Differentiable ℝ fun t => wall (s t) a b := by
  simp only [wall, Matrix.adjugate_apply]
  refine det_smooth _ fun i j => ?_
  by_cases e : i = b.succ
  · subst e; simp [Matrix.updateRow_self]
  · simp only [Matrix.updateRow_ne e]; exact table_smooth s h i j

/-- The squared volume of a block, times 576. -/
noncomputable def room (s : Fin 5 → Fin 5 → ℝ) : ℝ := -(table s).det

theorem room_eq (s : Fin 5 → Fin 5 → ℝ) : room s = -(table s).det := rfl

attribute [irreducible] wall room

/-- `hinge_area`, in terms of the volume. -/
theorem room_area (s : Fin 5 → Fin 5 → ℝ) (sym : ∀ a b, s a b = s b a) (diag : ∀ a, s a a = 0)
    (h : 0 < room s) (a b : Fin 5) (hab : a ≠ b) :
    4 * (wall s a a * wall s b b - wall s a b ^ 2) = room s * area16 s (Finset.univ \ {a, b}) := by
  rw [room_eq] at h ⊢
  exact hinge_area s sym diag (fun e => by rw [e] at h; simp at h) a b hab

/-- Numbers that describe a real block: volume v, and walls w that meet at real angles. -/
structure SolidWith (v : ℝ) (w : Fin 5 → Fin 5 → ℝ) : Prop where
  volume : 0 < v
  walls : ∀ a, w a a < 0
  angles : ∀ a b, a ≠ b → w a b ^ 2 < w a a * w b b

/-- A real block: it has volume, and its walls meet at real angles. -/
abbrev Solid (s : Fin 5 → Fin 5 → ℝ) : Prop := SolidWith (room s) (wall s)

/-- The angle inside a block between two of its walls. -/
noncomputable def angle (s : Fin 5 → Fin 5 → ℝ) (a b : Fin 5) : ℝ :=
  arccos (wall s a b / √(wall s a a * wall s b b))

/-- Walls of a real block meet at a real angle, never 0 or π. -/
theorem angle_bounds (s : Fin 5 → Fin 5 → ℝ) (h : Solid s) (a b : Fin 5) (hab : a ≠ b) :
    -1 < wall s a b / √(wall s a a * wall s b b) ∧ wall s a b / √(wall s a a * wall s b b) < 1 := by
  have p : 0 < wall s a a * wall s b b := mul_pos_of_neg_of_neg (h.walls a) (h.walls b)
  have r := Real.sqrt_pos.mpr p
  have l : |wall s a b| < √(wall s a a * wall s b b) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (h.angles a b hab)
  rw [abs_lt] at l
  exact ⟨by rw [lt_div_iff₀ r]; linarith, by rw [div_lt_iff₀ r]; linarith⟩

/-- Angles change smoothly with the struts. -/
theorem angle_smooth (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b)
    (sol : Solid (s 0)) (a b : Fin 5) (hab : a ≠ b) : DifferentiableAt ℝ (fun t => angle (s t) a b) 0 := by
  have p : wall (s 0) a a * wall (s 0) b b ≠ 0 := (mul_pos_of_neg_of_neg (sol.walls a) (sol.walls b)).ne'
  have r : √(wall (s 0) a a * wall (s 0) b b) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (sol.walls a) (sol.walls b))).ne'
  have b' := angle_bounds _ sol a b hab
  have d : DifferentiableAt ℝ (fun t => wall (s t) a b / √(wall (s t) a a * wall (s t) b b)) 0 :=
    (wall_smooth s h a b 0).div (((wall_smooth s h a a 0).mul (wall_smooth s h b b 0)).sqrt p) r
  exact (Real.differentiableAt_arccos.mpr ⟨b'.1.ne', b'.2.ne⟩).comp (0 : ℝ) d

/-- **Schläfli's identity for one block**, in four dimensions. -/
theorem schlafli_block (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b)
    (sym : ∀ t a b, s t a b = s t b a) (sol : Solid (s 0)) :
    ∑ a, ∑ b, (if a = b then 0 else
      √(wall (s 0) a a * wall (s 0) b b - wall (s 0) a b ^ 2) * deriv (fun t => angle (s t) a b) 0) = 0 := by
  have dw := fun a b => wall_smooth s h a b
  let c : Fin 5 → Fin 5 → ℝ → ℝ := fun a b t => wall (s t) a b / √(wall (s t) a a * wall (s t) b b)
  let u : Fin 5 → ℝ → ℝ := fun a t => √(-wall (s t) a a)
  have neg : ∀ a, ∀ᶠ t in 𝓝 (0 : ℝ), wall (s t) a a < 0 := fun a =>
    (dw a a).continuous.continuousAt.eventually_lt continuousAt_const (sol.walls a)
  have pr : ∀ t a b, wall (s t) a a < 0 → wall (s t) b b < 0 →
      √(wall (s t) a a * wall (s t) b b) = u a t * u b t := fun t a b ha _ => by
    simp only [u]; rw [← Real.sqrt_mul (by linarith), neg_mul_neg]
  have dc : ∀ a b, DifferentiableAt ℝ (c a b) 0 := fun a b =>
    (dw a b 0).div (((dw a a 0).mul (dw b b 0)).sqrt (mul_pos_of_neg_of_neg (sol.walls a) (sol.walls b)).ne')
      (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (sol.walls a) (sol.walls b))).ne'
  have du : ∀ a, DifferentiableAt ℝ (u a) 0 := fun a =>
    (dw a a 0).neg.sqrt (neg_pos.mpr (sol.walls a)).ne'
  have key := closing_costs_nothing c u (fun a b => deriv (c a b) 0) (fun a => deriv (u a) 0) 0
    (fun a b => by simp only [c]; rw [wall_symm _ (sym 0) a b, mul_comm (wall (s 0) a a)])
    (fun a => by
      filter_upwards [eventually_all.mpr neg] with t ht
      have u0 : ∀ b, u b t ≠ 0 := fun b => (Real.sqrt_pos.mpr (neg_pos.mpr (ht b))).ne'
      have e : ∀ b, c a b t * u b t = (u a t)⁻¹ * wall (s t) b a := fun b => by
        simp only [c]; rw [pr t a b (ht a) (ht b), wall_symm _ (sym t) a b]
        have := u0 a; have := u0 b; field_simp
      simp only [e, ← Finset.mul_sum, walls_close, mul_zero])
    (fun a b => (dc a b).hasDerivAt) (fun a => (du a).hasDerivAt)
  rw [← neg_eq_zero]
  refine Eq.trans ?_ key
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases e : a = b
  · subst e
    have : c a a =ᶠ[𝓝 0] fun _ => -1 := by
      filter_upwards [neg a] with t ht
      simp only [c]
      rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_neg ht, div_neg, div_self ht.ne]
    simp [this.deriv_eq]
  · have bd := angle_bounds _ sol a b e
    have pa : 0 < u a 0 := Real.sqrt_pos.mpr (neg_pos.mpr (sol.walls a))
    have pb : 0 < u b 0 := Real.sqrt_pos.mpr (neg_pos.mpr (sol.walls b))
    have hd : deriv (fun t => angle (s t) a b) 0 = -(1 / √(1 - c a b 0 ^ 2)) * deriv (c a b) 0 :=
      ((Real.hasDerivAt_arccos bd.1.ne' bd.2.ne).comp (0 : ℝ) (dc a b).hasDerivAt).deriv
    have sq1 : 0 < 1 - c a b 0 ^ 2 := by nlinarith [bd.1, bd.2]
    have w : wall (s 0) a a * wall (s 0) b b - wall (s 0) a b ^ 2
        = (u a 0 * u b 0) ^ 2 * (1 - c a b 0 ^ 2) := by
      have q : (u a 0 * u b 0) ^ 2 = wall (s 0) a a * wall (s 0) b b := by
        rw [← pr 0 a b (sol.walls a) (sol.walls b),
          Real.sq_sqrt (mul_pos_of_neg_of_neg (sol.walls a) (sol.walls b)).le]
      have v : wall (s 0) a b = c a b 0 * (u a 0 * u b 0) := by
        simp only [c]; rw [pr 0 a b (sol.walls a) (sol.walls b)]; field_simp
      rw [v, ← q]; ring
    have r := (Real.sqrt_pos.mpr sq1).ne'
    rw [ite_eq_right e, hd, w, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos pa pb).le]
    field_simp

/-- Blocks with equal struts are solid. -/
theorem equal_struts_solid : Solid fun a b => if a = b then 0 else 1 := by
  set s : Fin 5 → Fin 5 → ℝ := fun a b => if a = b then 0 else 1 with hs
  let Q : Matrix (Fin 6) (Fin 6) ℚ := !![0, 1, 1, 1, 1, 1; 1, 0, -1/2, -1/2, -1/2, -1/2;
    1, -1/2, 0, -1/2, -1/2, -1/2; 1, -1/2, -1/2, 0, -1/2, -1/2; 1, -1/2, -1/2, -1/2, 0, -1/2;
    1, -1/2, -1/2, -1/2, -1/2, 0]
  let P : Matrix (Fin 6) (Fin 6) ℚ := !![-1/8, -1/16, -1/16, -1/16, -1/16, -1/16;
    -1/16, -1/2, 1/8, 1/8, 1/8, 1/8; -1/16, 1/8, -1/2, 1/8, 1/8, 1/8; -1/16, 1/8, 1/8, -1/2, 1/8, 1/8;
    -1/16, 1/8, 1/8, 1/8, -1/2, 1/8; -1/16, 1/8, 1/8, 1/8, 1/8, -1/2]
  have hQ : table s = Q.map (Rat.castHom ℝ) := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [table, Q]
    · show (1 : ℝ) = ((Q 0 b.succ : ℚ) : ℝ)
      fin_cases b <;> simp [Q]
    · show (1 : ℝ) = ((Q a.succ 0 : ℚ) : ℝ)
      fin_cases a <;> simp [Q]
    · show -s a b / 2 = ((Q a.succ b.succ : ℚ) : ℝ)
      fin_cases a <;> fin_cases b <;> simp [Q, hs]
  have dQ : Q.det = -5 / 16 := by decide +kernel
  have mQ : Q * P = (-5 / 16 : ℚ) • 1 := by decide +kernel
  have aQ : Q.adjugate = P := by
    have h1 : Q.adjugate * (Q * P) = (-5 / 16 : ℚ) • P := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, dQ, Matrix.smul_mul, one_mul]
    rw [mQ, Matrix.mul_smul, mul_one] at h1
    exact smul_right_injective _ (by norm_num : (-5 / 16 : ℚ) ≠ 0) h1
  have w : ∀ a b, wall s a b = ((P a.succ b.succ : ℚ) : ℝ) := fun a b => by
    rw [wall, hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, aQ]; rfl
  refine ⟨?_, fun a => ?_, fun a b hab => ?_⟩
  · rw [room_eq, hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, dQ]; simp; norm_num
  · rw [w]; fin_cases a <;> simp [P] <;> norm_num
  · rw [w, w, w]; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (simp [P]; norm_num)
end Block
/-! ### Full gravity on a truss -/
section Truss
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- Squared distance between two nodes of a block. -/
noncomputable def sq (ℓ : Sym2 V → ℝ) (x y : V) : ℝ := if x = y then 0 else ℓ s(x, y) ^ 2

theorem sq_symm (ℓ : Sym2 V → ℝ) (x y : V) : sq ℓ x y = sq ℓ y x := by
  simp only [sq, eq_comm (a := x), Sym2.eq_swap (a := x)]

/-- The triangle of a block that two of its walls share. -/
def tri (B : C → Fin 5 ↪ V) (c : C) (a b : Fin 5) : Finset V := (Finset.univ \ {a, b}).map (B c)

/-- The hinges of a truss: every triangle shared by two walls of a block. -/
abbrev Hinge (B : C → Fin 5 ↪ V) := {t : Finset V // ∃ c a b, a ≠ b ∧ tri B c a b = t}

/-- One block's table of squared lengths. -/
noncomputable def block (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (a b : Fin 5) : ℝ := sq ℓ (B c a) (B c b)

/-- Area of a triangle from its struts (Heron). -/
noncomputable def hingeArea (ℓ : Sym2 V → ℝ) (t : Finset V) : ℝ := √(area16 (sq ℓ) t) / 4

/-- What is missing from a full turn around a hinge. -/
noncomputable def missing (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (t : Finset V) : ℝ :=
  2 * π - (∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = t then angle (block B ℓ c) a b else 0) / 2

/-- Strut lengths that build real blocks. -/
def Real4 (B : C → Fin 5 ↪ V) : Set (Sym2 V → ℝ) := {ℓ | (∀ e, 0 < ℓ e) ∧ ∀ c, Solid (block B ℓ c)}

theorem block_symm (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (a b : Fin 5) :
    block B ℓ c a b = block B ℓ c b a := sq_symm _ _ _

theorem block_diag (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (a : Fin 5) : block B ℓ c a a = 0 := by
  simp [block, sq]

/-- Hinge areas are Heron's formula (§18). -/
theorem heron_agrees (ℓ : Sym2 V → ℝ) (x y z : V) (h1 : x ≠ y) (h2 : y ≠ z) (h3 : z ≠ x) :
    hingeArea ℓ {x, y, z} = heronArea ![ℓ s(x, y), ℓ s(y, z), ℓ s(z, x)] := by
  have n : ∀ f : V → ℝ, ∑ v ∈ ({x, y, z} : Finset V), f v = f x + f y + f z := fun f => by
    rw [Finset.sum_insert (by simp [h1, h3.symm]), Finset.sum_insert (by simp [h2]), Finset.sum_singleton,
      add_assoc]
  rw [hingeArea, heronArea]
  congr 2
  simp only [area16, n, sq_symm ℓ y x, sq_symm ℓ z y, sq_symm ℓ x z]
  simp [sq, h1, h2, h3, heronSq]
  ring

theorem tri_area (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (a b : Fin 5) :
    area16 (sq ℓ) (tri B c a b) = area16 (block B ℓ c) (Finset.univ \ {a, b}) := by
  simp only [area16, tri, Finset.sum_map, block]

/-- Every triangle of a real block has an area. -/
theorem tri_area_pos (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (h : Solid (block B ℓ c)) (a b : Fin 5)
    (hab : a ≠ b) : 0 < area16 (sq ℓ) (tri B c a b) := by
  have d0 := h.volume
  have e := room_area (block B ℓ c) (block_symm B ℓ c) (block_diag B ℓ c) d0 a b hab
  rw [tri_area]
  have p := h.angles a b hab
  by_contra q
  nlinarith [d0]

theorem tri_hingeArea (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (h : Solid (block B ℓ c)) (a b : Fin 5)
    (hab : a ≠ b) : hingeArea ℓ (tri B c a b) = (2 * √(room (block B ℓ c)))⁻¹ *
      √(wall (block B ℓ c) a a * wall (block B ℓ c) b b - wall (block B ℓ c) a b ^ 2) := by
  have d0 := h.volume
  have e := room_area (block B ℓ c) (block_symm B ℓ c) (block_diag B ℓ c) d0 a b hab
  have d := d0
  rw [← tri_area] at e
  have f : wall (block B ℓ c) a a * wall (block B ℓ c) b b - wall (block B ℓ c) a b ^ 2
      = room (block B ℓ c) * (area16 (sq ℓ) (tri B c a b) / 2 ^ 2) := by linarith
  rw [f, Real.sqrt_mul d.le, Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num), hingeArea]
  have := (Real.sqrt_pos.mpr d).ne'
  field_simp; norm_num

theorem sq_smooth (ℓ : Sym2 V → ℝ) (k : Sym2 V) (x y : V) :
    Differentiable ℝ fun t : ℝ => sq (Function.update ℓ k (ℓ k + t)) x y := by
  by_cases h : x = y
  · simp [sq, h]
  · simp only [sq, h, ite_false]
    by_cases e : s(x, y) = k
    · subst e; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne e]; fun_prop

/-- Small changes of the struts keep blocks real. -/
theorem real4_open (B : C → Fin 5 ↪ V) : IsOpen (Real4 B) := by
  have cs : ∀ c a b, Continuous fun ℓ : Sym2 V → ℝ => block B ℓ c a b := fun c a b => by
    by_cases h : B c a = B c b
    · simp only [block, sq, h, ite_true]; exact continuous_const
    · simp only [block, sq, h, ite_false]; fun_prop
  have ct : ∀ c, Continuous fun ℓ : Sym2 V → ℝ => table (block B ℓ c) := fun c => by
    refine continuous_matrix fun i j => ?_
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact (cs c a b).neg.div_const 2
  have cw : ∀ c a b, Continuous fun ℓ : Sym2 V → ℝ => wall (block B ℓ c) a b := fun c a b => by
    simp only [wall]; exact (ct c).matrix_adjugate.matrix_elem _ _
  have cr : ∀ c, Continuous fun ℓ : Sym2 V → ℝ => room (block B ℓ c) := fun c => by
    simp only [room_eq]; exact (ct c).matrix_det.neg
  have e : Real4 B = (⋂ e, {ℓ | 0 < ℓ e}) ∩ ⋂ c, ({ℓ | 0 < room (block B ℓ c)} ∩
      ((⋂ a, {ℓ | wall (block B ℓ c) a a < 0}) ∩ ⋂ a, ⋂ b, ⋂ _ : a ≠ b,
        {ℓ | wall (block B ℓ c) a b ^ 2 < wall (block B ℓ c) a a * wall (block B ℓ c) b b})) := by
    ext ℓ
    simp only [Real4, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact and_congr_right fun _ => forall_congr' fun c => ⟨fun h => ⟨h.volume, h.walls, h.angles⟩,
      fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  refine (isOpen_iInter_of_finite fun e => isOpen_lt continuous_const (continuous_apply e)).inter
    (isOpen_iInter_of_finite fun c => (isOpen_lt continuous_const (cr c)).inter
      ((isOpen_iInter_of_finite fun a => isOpen_lt (cw c a a) continuous_const).inter
        (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
          isOpen_lt ((cw c a b).pow 2) ((cw c a a).mul (cw c b b)))))

theorem hingeArea_smooth (B : C → Fin 5 ↪ V) (h : Hinge B) (k : Sym2 V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) :
    DifferentiableAt ℝ (fun t => hingeArea (Function.update ℓ k (ℓ k + t)) h.1) 0 := by
  obtain ⟨t, c, a, b, hab, rfl⟩ := h
  have p := tri_area_pos B ℓ c (hℓ.2 c) a b hab
  have d : Differentiable ℝ fun t : ℝ => area16 (sq (Function.update ℓ k (ℓ k + t))) (tri B c a b) := by
    simp only [area16]
    exact (((Differentiable.fun_sum fun x _ => Differentiable.fun_sum fun y _ =>
      (sq_smooth ℓ k x y).div_const 2)).pow 2).sub
      (Differentiable.fun_sum fun x _ => Differentiable.fun_sum fun y _ => (sq_smooth ℓ k x y).pow 2)
  simp only [hingeArea]
  refine ((d 0).sqrt ?_).div_const 4
  simpa using p.ne'

theorem angle_moves (B : C → Fin 5 ↪ V) (k : Sym2 V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) (c : C) (a b : Fin 5)
    (hab : a ≠ b) : DifferentiableAt ℝ (fun t => angle (block B (Function.update ℓ k (ℓ k + t)) c) a b) 0 :=
  angle_smooth (fun t => block B (Function.update ℓ k (ℓ k + t)) c) (fun _ _ => sq_smooth ℓ k _ _)
    (by simpa using hℓ.2 c) a b hab

/-- How the missing angle changes with a strut. -/
theorem missing_moves (B : C → Fin 5 ↪ V) (t : Finset V) (k : Sym2 V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) :
    HasDerivAt (fun r => missing B (Function.update ℓ k (ℓ k + r)) t)
      (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = t then
        deriv (fun r => angle (block B (Function.update ℓ k (ℓ k + r)) c) a b) 0 else 0) / 2) 0 := by
  rw [neg_div]
  refine HasDerivAt.const_sub _ (HasDerivAt.div_const ?_ 2)
  refine HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  by_cases e : a ≠ b ∧ tri B c a b = t
  · simp only [ite_eq_left e]; exact (angle_moves B k ℓ hℓ c a b e.1).hasDerivAt
  · simp only [ite_eq_right e]; exact hasDerivAt_const _ _

/-- **Schläfli's identity for a whole truss.** -/
theorem schlafli_truss (B : C → Fin 5 ↪ V) (k : Sym2 V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) :
    ∑ h : Hinge B, hingeArea ℓ h.1 * (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then
        deriv (fun r => angle (block B (Function.update ℓ k (ℓ k + r)) c) a b) 0 else 0) / 2) = 0 := by
  set D : C → Fin 5 → Fin 5 → ℝ := fun c a b =>
    deriv (fun r => angle (block B (Function.update ℓ k (ℓ k + r)) c) a b) 0 with hD
  have one : ∀ c, ∑ a, ∑ b, (if a ≠ b then hingeArea ℓ (tri B c a b) * D c a b else 0) = 0 := fun c => by
    have sol := hℓ.2 c
    have z := schlafli_block (fun t => block B (Function.update ℓ k (ℓ k + t)) c)
      (fun _ _ => sq_smooth ℓ k _ _) (fun _ _ _ => block_symm _ _ _ _ _) (by simpa using sol)
    simp only [add_zero, Function.update_eq_self] at z
    refine Eq.trans ?_ ((congrArg ((2 * √(room (block B ℓ c)))⁻¹ * ·) z).trans (mul_zero _))
    show _ = _ * _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases e : a = b
    · simp [e]
    · simp only [e, ne_eq, not_false_eq_true, ite_true, ite_false]
      rw [tri_hingeArea B ℓ c sol a b e, mul_assoc]
  have pick : ∀ c a b, ∑ h : Hinge B, hingeArea ℓ h.1 * (if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0)
      = if a ≠ b then hingeArea ℓ (tri B c a b) * D c a b else 0 := fun c a b => by
    by_cases e : a = b
    · simp [e]
    · rw [Finset.sum_eq_single ⟨tri B c a b, c, a, b, e, rfl⟩]
      · simp [e]
      · intro h _ hne
        have : tri B c a b ≠ h.1 := fun q => hne (Subtype.ext q.symm)
        simp [this]
      · simp
  have sw : ∑ h : Hinge B, hingeArea ℓ h.1 * (∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (one c)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => pick c a b
  have : ∀ h : Hinge B, hingeArea ℓ h.1 * (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) / 2)
      = -(1 / 2) * (hingeArea ℓ h.1 * ∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) :=
    fun h => by ring
  rw [Finset.sum_congr rfl fun h _ => this h, ← Finset.mul_sum, sw, mul_zero]

/-- **Gravity on any truss of four-dimensional blocks.** Every field of `Regge4` is proved here, Schläfli's
    identity included. -/
noncomputable def trussGravity (B : C → Fin 5 ↪ V) : Regge4 (Sym2 V) (Hinge B) where
  admissible := Real4 B
  admissible_open := real4_open B
  area h ℓ := hingeArea ℓ h.1
  dArea h k ℓ := deriv (fun t => hingeArea (Function.update ℓ k (ℓ k + t)) h.1) 0
  δ h ℓ := missing B ℓ h.1
  dδ h k ℓ := -(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then
    deriv (fun r => angle (block B (Function.update ℓ k (ℓ k + r)) c) a b) 0 else 0) / 2
  hasDerivArea h k ℓ hℓ := (hingeArea_smooth B h k ℓ hℓ).hasDerivAt
  hasDerivδ h k ℓ hℓ := missing_moves B h.1 k ℓ hℓ
  schlafli k ℓ hℓ := schlafli_truss B k ℓ hℓ

/-- Every truss can be built: equal struts always make real blocks. -/
theorem every_truss_exists (B : C → Fin 5 ↪ V) : (fun _ => 1) ∈ (trussGravity B).admissible := by
  refine ⟨fun _ => one_pos, fun c => ?_⟩
  have : block B (fun _ => 1) c = fun a b => if a = b then 0 else 1 := by
    funext a b; simp [block, sq]
  rw [this]; exact equal_struts_solid

/-- **The full law of gravity on a truss.** The total action is stationary exactly when, for every strut, the
    missing angles weighted by how the strut changes each area equal −8πG times the push of matter. This is Regge's
    form of Einstein's equations. It is nonlinear: areas and angles both depend on all the struts. -/
theorem full_gravity (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) (G : ℝ) (hG : 0 < G)
    (Sm : (Sym2 V → ℝ) → ℝ) (T : Sym2 V → ℝ)
    (hm : ∀ k, HasDerivAt (fun t => Sm (Function.update ℓ k (ℓ k + t))) (T k) 0) :
    (∀ k, HasDerivAt (fun t => (trussGravity B).action (Function.update ℓ k (ℓ k + t)) / (8 * π * G) +
      Sm (Function.update ℓ k (ℓ k + t))) 0 0) ↔
    ∀ k, ∑ h : Hinge B, deriv (fun t => hingeArea (Function.update ℓ k (ℓ k + t)) h.1) 0 * missing B ℓ h.1
      = -(8 * π * G) * T k :=
  forall_congr' fun k => regge_einstein (trussGravity B) ℓ hℓ k G (T k) hG Sm (hm k)

/-! ### Singularities with no horizon

All the curvature of a truss sits at the tips of cones, one on each triangle, with no horizon around them. Each is a
naked singularity, and each is finite. -/

/-- Angles of a real block lie between 0 and π. -/
theorem angle_range (s : Fin 5 → Fin 5 → ℝ) (h : Solid s) (a b : Fin 5) (hab : a ≠ b) :
    0 < angle s a b ∧ angle s a b < π :=
  ⟨Real.arccos_pos.mpr (angle_bounds s h a b hab).2, by
    rw [angle, ← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos le_rfl (angle_bounds s h a b hab).1 (angle_bounds s h a b hab).2.le⟩

/-- **Every tip is finite.** The missing angle stays below a full turn, and is bounded below by the number of
    blocks. -/
theorem tip_is_finite (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) (h : Hinge B) :
    -(10 * π * Fintype.card C) ≤ missing B ℓ h.1 ∧ missing B ℓ h.1 < 2 * π := by
  have n : ∀ c a b, 0 ≤ (if a ≠ b ∧ tri B c a b = h.1 then angle (block B ℓ c) a b else 0) ∧
      (if a ≠ b ∧ tri B c a b = h.1 then angle (block B ℓ c) a b else 0) ≤ if a ≠ b then π else 0 :=
    fun c a b => by
      by_cases e : a = b
      · simp [e]
      · have r := angle_range _ (hℓ.2 c) a b e
        by_cases f : tri B c a b = h.1 <;> simp [e, f, r.1.le, r.2.le, Real.pi_pos.le]
  constructor
  · have u : ∑ c : C, ∑ a, ∑ b, (if a ≠ b ∧ tri B c a b = h.1 then angle (block B ℓ c) a b else 0)
        ≤ ∑ _c : C, ∑ a : Fin 5, ∑ b : Fin 5, if a ≠ b then π else 0 :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => (n c a b).2
    have v : ∑ a : Fin 5, ∑ b : Fin 5, (if a ≠ b then π else 0) = 20 * π := by
      simp [Fin.sum_univ_five]; ring
    rw [Finset.sum_congr rfl fun _ _ => v, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at u
    rw [missing]; nlinarith [Real.pi_pos]
  · obtain ⟨t, c, a, b, hab, rfl⟩ := h
    have p : 0 < ∑ c', ∑ a', ∑ b', (if a' ≠ b' ∧ tri B c' a' b' = tri B c a b then
        angle (block B ℓ c') a' b' else 0) := by
      refine Finset.sum_pos' (fun c' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ =>
        (n c' a' b').1) ⟨c, Finset.mem_univ _, ?_⟩
      refine Finset.sum_pos' (fun a' _ => Finset.sum_nonneg fun b' _ => (n c a' b').1) ⟨a, Finset.mem_univ _, ?_⟩
      refine Finset.sum_pos' (fun b' _ => (n c a b').1) ⟨b, Finset.mem_univ _, ?_⟩
      simp [hab, (angle_range _ (hℓ.2 c) a b hab).1]
    show missing B ℓ (tri B c a b) < 2 * π
    rw [missing]; linarith
end Truss

/-- **When a charged mass has no horizon.** In Reissner and Nordström's formula, taken from general relativity, the
    singularity is naked exactly when the charge exceeds the mass. -/
theorem naked_iff (M Q : ℝ) (hM : 0 < M) : (∀ r, 0 < r → 0 < 1 - 2 * M / r + Q ^ 2 / r ^ 2) ↔ M < |Q| := by
  have e : ∀ r : ℝ, 0 < r → 1 - 2 * M / r + Q ^ 2 / r ^ 2 = ((r - M) ^ 2 + (Q ^ 2 - M ^ 2)) / r ^ 2 := fun r hr => by
    field_simp; ring
  have s : M < |Q| ↔ M ^ 2 < Q ^ 2 := by rw [← abs_of_pos hM, sq_lt_sq, abs_abs, abs_of_pos hM]
  rw [s]
  constructor
  · intro h
    have := h M hM
    rw [e M hM, sub_self] at this
    have := (div_pos_iff_of_pos_right (by positivity)).mp this
    linarith
  · intro h r hr
    rw [e r hr]
    have : 0 < (r - M) ^ 2 + (Q ^ 2 - M ^ 2) := by nlinarith [sq_nonneg (r - M)]
    positivity

end FullGravity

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

/-! ## §100 Gravity with a direction of time

§98 proved the full equations for blocks with ordinary angles. Here every block contains time.

* Around a triangle that contains time, walls turn by ordinary angles. Around a triangle in space they turn by boosts,
  which are changes of speed. One formula, `turn`, covers both, and both change at the same rate: `turn_moves`.
* In flat spacetime the boosts around a point add up to zero: `boosts_close`.
* So Schläfli's identity holds with time in it, and stationary action gives the full equations.

What is assumed. No wall or triangle lies exactly along light. A block has one direction of time: `room` < 0 alone would
also allow three, and `spatial` rules out every such block with an angle in it. Every triangle is compared with flat
spacetime, so the truss has no edge. Around a triangle in space, `missing` does not count how many light cones meet.
That angles around a triangle that contains time add up to a full turn in flat spacetime is the usual geometry of the
plane, used to define `whole` and not proved here. Stationary action and G are assumed as before. -/

namespace SpacetimeGravity
open FullGravity
section Turn

/-- How far one wall turns into the next. Where the plane between them holds no time this is an angle. Where it holds
    time it is a change of speed (a boost). Here w says how the walls meet, and p is the product of their sizes. -/
noncomputable def turn (p w : ℝ) : ℝ :=
  if p < 0 then arsinh (w / √|p|) else if w ^ 2 < p then π / 2 + arcsin (w / √|p|)
  else if 0 < w then arcosh (w / √|p|) else -arcosh (-(w / √|p|))

/-- **One rule for angles and boosts**: both change at the same rate. -/
theorem turn_moves (p w : ℝ → ℝ) (c' : ℝ) (hp : ContinuousAt p 0) (hw : ContinuousAt w 0) (p0 : p 0 ≠ 0)
    (pw : w 0 ^ 2 ≠ p 0) (dc : HasDerivAt (fun t => w t / √|p t|) c' 0) :
    HasDerivAt (fun t => turn (p t) (w t)) (√|p 0| / √|p 0 - w 0 ^ 2| * c') 0 := by
  have a0 : 0 < |p 0| := abs_pos.mpr p0
  have r0 : 0 < √|p 0| := Real.sqrt_pos.mpr a0
  have cs : (w 0 / √|p 0|) ^ 2 = w 0 ^ 2 / |p 0| := by rw [div_pow, Real.sq_sqrt a0.le]
  have inv : ∀ y, y = |p 0 - w 0 ^ 2| / |p 0| → (√y)⁻¹ = √|p 0| / √|p 0 - w 0 ^ 2| := fun y hy => by
    rw [hy, Real.sqrt_div (abs_nonneg _), inv_div]
  rcases lt_or_gt_of_ne p0 with neg | pos
  · have ev : (fun t => turn (p t) (w t)) =ᶠ[𝓝 0] fun t => arsinh (w t / √|p t|) := by
      filter_upwards [hp.eventually_lt continuousAt_const neg] with t ht
      simp [turn, ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ ev
    rw [← inv (1 + (w 0 / √|p 0|) ^ 2)]
    · exact (Real.hasDerivAt_arsinh _).comp (0 : ℝ) dc
    · rw [cs, abs_of_neg neg, abs_of_neg (by nlinarith [sq_nonneg (w 0)])]; field_simp; ring
  · have pa : |p 0| = p 0 := abs_of_pos pos
    have evp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < p t := continuousAt_const.eventually_lt hp pos
    rcases lt_or_gt_of_ne pw with lt | gt
    · have ev : (fun t => turn (p t) (w t)) =ᶠ[𝓝 0] fun t => π / 2 + arcsin (w t / √|p t|) := by
        filter_upwards [evp, (hw.pow 2).eventually_lt hp lt] with t h1 h2
        simp only [turn, not_lt.mpr h1.le, ite_false]; exact ite_eq_left h2
      refine HasDerivAt.congr_of_eventuallyEq ?_ ev
      have q : (w 0 / √|p 0|) ^ 2 < 1 := by rw [cs, pa, div_lt_one pos]; exact lt
      have b := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp q)
      rw [← inv (1 - (w 0 / √|p 0|) ^ 2), ← one_div]
      · exact ((Real.hasDerivAt_arcsin b.1.ne' b.2.ne).comp (0 : ℝ) dc).const_add _
      · rw [cs, pa, abs_of_pos (by linarith)]; field_simp
    · have big : 1 < (w 0 / √|p 0|) ^ 2 := by rw [cs, pa, one_lt_div pos]; exact gt
      have val : (w 0 / √|p 0|) ^ 2 - 1 = |p 0 - w 0 ^ 2| / |p 0| := by
        rw [cs, pa, abs_of_neg (by linarith)]; field_simp; ring
      have evw : ∀ᶠ t in 𝓝 (0 : ℝ), p t < w t ^ 2 := hp.eventually_lt (hw.pow 2) gt
      have w0 : w 0 ≠ 0 := fun h => by rw [h] at gt; simp at gt; linarith
      rcases lt_or_gt_of_ne w0 with wn | wp
      · have ev : (fun t => turn (p t) (w t)) =ᶠ[𝓝 0] fun t => -arcosh (-(w t / √|p t|)) := by
          filter_upwards [evp, evw, hw.eventually_lt continuousAt_const wn] with t h1 h2 h3
          simp only [turn, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le, ite_false]
        refine HasDerivAt.congr_of_eventuallyEq ?_ ev
        have q : 1 < -(w 0 / √|p 0|) := by
          have : w 0 / √|p 0| < 0 := div_neg_of_neg_of_pos wn r0
          nlinarith
        have d := (HasDerivAt.comp (h₂ := arcosh) (h := fun t => -(w t / √|p t|)) (0 : ℝ)
          (Real.hasDerivAt_arcosh q) dc.fun_neg).fun_neg
        have v : (-(w 0 / √|p 0|)) ^ 2 - 1 = |p 0 - w 0 ^ 2| / |p 0| := by rw [neg_sq]; exact val
        rw [← inv _ v]
        refine d.congr_deriv ?_
        ring
      · have ev : (fun t => turn (p t) (w t)) =ᶠ[𝓝 0] fun t => arcosh (w t / √|p t|) := by
          filter_upwards [evp, evw, continuousAt_const.eventually_lt hw wp] with t h1 h2 h3
          simp only [turn, not_lt.mpr h1.le, not_lt.mpr h2.le, h3, ite_false, ite_true]
        refine HasDerivAt.congr_of_eventuallyEq ?_ ev
        have q : 1 < w 0 / √|p 0| := by
          have : 0 < w 0 / √|p 0| := div_pos wp r0
          nlinarith
        rw [← inv _ val]
        exact HasDerivAt.comp (h₂ := arcosh) (h := fun t => w t / √|p t|) (0 : ℝ) (Real.hasDerivAt_arcosh q) dc

/-- **In flat spacetime a boost is a difference of speeds.** Two struts lie in a plane with one direction of time. In
    light coordinates u = x + t and v = x − t, each has the speed label ½ log |u/v|. Turning by less than half a
    circle from the first to the second costs exactly the difference of the labels. -/
theorem boost_is_difference (u₁ v₁ u₂ v₂ : ℝ) (h1 : u₁ ≠ 0) (h2 : v₁ ≠ 0) (h3 : u₂ ≠ 0) (h4 : v₂ ≠ 0)
    (wedge : u₁ * v₂ < u₂ * v₁) :
    turn ((u₁ * v₁) * (u₂ * v₂)) ((u₁ * v₂ + u₂ * v₁) / 2) = log |u₂ / v₂| / 2 - log |u₁ / v₁| / 2 := by
  set a := u₂ * v₁ with ha
  set b := u₁ * v₂ with hb
  have a0 : a ≠ 0 := mul_ne_zero h3 h2
  have b0 : b ≠ 0 := mul_ne_zero h1 h4
  have e : (u₁ * v₁) * (u₂ * v₂) = a * b := by rw [ha, hb]; ring
  have l : log |u₂ / v₂| / 2 - log |u₁ / v₁| / 2 = (log |a| - log |b|) / 2 := by
    simp only [Real.log_abs, ha, hb]
    rw [Real.log_div h3 h4, Real.log_div h1 h2, Real.log_mul h3 h2, Real.log_mul h1 h4]; ring
  rw [e, l]
  set x := (log |a| - log |b|) / 2 with hx
  have pa := abs_pos.mpr a0
  have pb := abs_pos.mpr b0
  have ex : exp x = √|a| / √|b| := by
    rw [hx, ← Real.log_div pa.ne' pb.ne', ← Real.log_sqrt (div_pos pa pb).le,
      Real.exp_log (Real.sqrt_pos.mpr (div_pos pa pb)), Real.sqrt_div pa.le]
  have sa := Real.sqrt_pos.mpr pa
  have sb := Real.sqrt_pos.mpr pb
  have qa := Real.sq_sqrt pa.le
  have qb := Real.sq_sqrt pb.le
  have sab : √|a * b| = √|a| * √|b| := by rw [abs_mul, Real.sqrt_mul pa.le]
  have ch : cosh x = (|a| + |b|) / 2 / √|a * b| := by
    rw [Real.cosh_eq, Real.exp_neg, ex, sab]; field_simp; rw [qa, qb]
  have sh : sinh x = (|a| - |b|) / 2 / √|a * b| := by
    rw [Real.sinh_eq, Real.exp_neg, ex, sab]; field_simp; rw [qa, qb]
  have sq : ¬ ((b + a) / 2) ^ 2 < a * b := by nlinarith [sq_nonneg (a - b)]
  rcases lt_or_gt_of_ne a0 with an | ap
  · have bn : b < 0 := lt_trans wedge an
    have p := mul_pos_of_neg_of_neg an bn
    have x0 : 0 ≤ -x := by
      rw [hx, abs_of_neg an, abs_of_neg bn]
      have := Real.log_le_log (by linarith : 0 < -a) (by linarith : -a ≤ -b); linarith
    have c : -((b + a) / 2 / √|a * b|) = cosh (-x) := by
      rw [Real.cosh_neg, ch, abs_of_neg an, abs_of_neg bn]; ring
    have n : ¬ (0 < (b + a) / 2) := by linarith
    rw [turn, ite_eq_right (not_lt.mpr p.le), ite_eq_right sq, ite_eq_right n, c, Real.arcosh_cosh x0, neg_neg]
  · rcases lt_or_gt_of_ne b0 with bn | bp
    · have p := mul_neg_of_pos_of_neg ap bn
      have c : (b + a) / 2 / √|a * b| = sinh x := by rw [sh, abs_of_pos ap, abs_of_neg bn]; ring
      rw [turn, ite_eq_left p, c, Real.arsinh_sinh]
    · have p := mul_pos ap bp
      have x0 : 0 ≤ x := by
        rw [hx, abs_of_pos ap, abs_of_pos bp]
        have := Real.log_le_log bp wedge.le; linarith
      have c : (b + a) / 2 / √|a * b| = cosh x := by rw [ch, abs_of_pos ap, abs_of_pos bp]; ring
      rw [turn, ite_eq_right (not_lt.mpr p.le), ite_eq_right sq, ite_eq_left (by linarith), c, Real.arcosh_cosh x0]

/-- **Flat spacetime has nothing missing around a point.** Once round, the boosts add up to zero, where ordinary
    angles add up to a full turn. -/
theorem boosts_close (n : ℕ) (u v : ZMod (n + 1) → ℝ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (wedge : ∀ i, u i * v (i + 1) < u (i + 1) * v i) :
    ∑ i, turn ((u i * v i) * (u (i + 1) * v (i + 1))) ((u i * v (i + 1) + u (i + 1) * v i) / 2) = 0 := by
  rw [Finset.sum_congr rfl fun i _ => boost_is_difference _ _ _ _ (hu i) (hv i) (hu _) (hv _) (wedge i),
    Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod (n + 1))) fun i => log |u i / v i| / 2
end Turn

section Block

/-- A block with nothing lying exactly along light: it has volume, and so do its walls and triangles. -/
structure SolidWith (v : ℝ) (w : Fin 5 → Fin 5 → ℝ) : Prop where
  volume : v < 0
  walls : ∀ a, w a a ≠ 0
  angles : ∀ a b, a ≠ b → w a b ^ 2 ≠ w a a * w b b
  /-- Where walls turn by an angle, the plane between them is space, not time. -/
  spatial : ∀ a b, a ≠ b → w a b ^ 2 < w a a * w b b → 0 < w a a

/-- A block of spacetime, from its signed squared lengths: plus along space, minus along time. Negative `room` and
    `spatial` leave one direction of time. -/
abbrev Solid (s : Fin 5 → Fin 5 → ℝ) : Prop := SolidWith (room s) (wall s)

/-- The turn inside a block between two of its walls. -/
noncomputable def angle (s : Fin 5 → Fin 5 → ℝ) (a b : Fin 5) : ℝ := turn (wall s a a * wall s b b) (wall s a b)

/-- How an angle or boost of a block changes. -/
theorem angle_moves (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b)
    (sol : Solid (s 0)) (a b : Fin 5) (hab : a ≠ b) :
    HasDerivAt (fun t => angle (s t) a b) (√|wall (s 0) a a * wall (s 0) b b| /
      √|wall (s 0) a a * wall (s 0) b b - wall (s 0) a b ^ 2| *
      deriv (fun t => wall (s t) a b / √|wall (s t) a a * wall (s t) b b|) 0) 0 := by
  have dw := fun a b => wall_smooth s h a b
  have p0 : wall (s 0) a a * wall (s 0) b b ≠ 0 := mul_ne_zero (sol.walls a) (sol.walls b)
  have dp := (dw a a 0).mul (dw b b 0)
  refine turn_moves (fun t => wall (s t) a a * wall (s t) b b) (fun t => wall (s t) a b) _ dp.continuousAt
    (dw a b 0).continuousAt p0 (sol.angles a b hab) (DifferentiableAt.hasDerivAt ?_)
  exact (dw a b 0).div ((dp.abs p0).sqrt (abs_pos.mpr p0).ne') (Real.sqrt_pos.mpr (abs_pos.mpr p0)).ne'

/-- **Schläfli's identity with time in it.** For one block of spacetime, the changes of all its angles and boosts,
    weighted by area, cancel. -/
theorem schlafli_block (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b)
    (sym : ∀ t a b, s t a b = s t b a) (sol : Solid (s 0)) :
    ∑ a, ∑ b, (if a = b then 0 else
      √|wall (s 0) a a * wall (s 0) b b - wall (s 0) a b ^ 2| * deriv (fun t => angle (s t) a b) 0) = 0 := by
  have dw := fun a b => wall_smooth s h a b
  let c : Fin 5 → Fin 5 → ℝ → ℝ := fun a b t => wall (s t) a b / √|wall (s t) a a * wall (s t) b b|
  let u : Fin 5 → ℝ → ℝ := fun a t => √|wall (s t) a a|
  have ne : ∀ a, ∀ᶠ t in 𝓝 (0 : ℝ), wall (s t) a a ≠ 0 := fun a =>
    (dw a a).continuous.continuousAt.eventually_ne (sol.walls a)
  have pr : ∀ t a b, √|wall (s t) a a * wall (s t) b b| = u a t * u b t := fun t a b => by
    simp only [u]; rw [abs_mul, Real.sqrt_mul (abs_nonneg _)]
  have p0 : ∀ a b, wall (s 0) a a * wall (s 0) b b ≠ 0 := fun a b => mul_ne_zero (sol.walls a) (sol.walls b)
  have dc : ∀ a b, DifferentiableAt ℝ (c a b) 0 := fun a b =>
    (dw a b 0).div ((((dw a a 0).mul (dw b b 0)).abs (p0 a b)).sqrt (abs_pos.mpr (p0 a b)).ne')
      (Real.sqrt_pos.mpr (abs_pos.mpr (p0 a b))).ne'
  have du : ∀ a, DifferentiableAt ℝ (u a) 0 := fun a =>
    ((dw a a 0).abs (sol.walls a)).sqrt (abs_pos.mpr (sol.walls a)).ne'
  have key := closing_costs_nothing c u (fun a b => deriv (c a b) 0) (fun a => deriv (u a) 0) 0
    (fun a b => by simp only [c]; rw [wall_symm _ (sym 0) a b, mul_comm (wall (s 0) a a)])
    (fun a => by
      filter_upwards [eventually_all.mpr ne] with t ht
      have u0 : ∀ b, u b t ≠ 0 := fun b => (Real.sqrt_pos.mpr (abs_pos.mpr (ht b))).ne'
      have e : ∀ b, c a b t * u b t = (u a t)⁻¹ * wall (s t) b a := fun b => by
        simp only [c]; rw [pr t a b, wall_symm _ (sym t) a b]
        have := u0 a; have := u0 b; field_simp
      simp only [e, ← Finset.mul_sum, walls_close, mul_zero])
    (fun a b => (dc a b).hasDerivAt) (fun a => (du a).hasDerivAt)
  refine Eq.trans ?_ key
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases e : a = b
  · subst e
    have con : ∀ᶠ t in 𝓝 (0 : ℝ), c a a t = SignType.sign (wall (s 0) a a) := by
      rcases lt_or_gt_of_ne (sol.walls a) with n | p
      · filter_upwards [(dw a a).continuous.continuousAt.eventually_lt continuousAt_const n] with t ht
        simp only [c]
        rw [abs_mul_self, Real.sqrt_mul_self_eq_abs, abs_of_neg ht, div_neg, div_self ht.ne, sign_neg n]; simp
      · filter_upwards [continuousAt_const.eventually_lt (dw a a).continuous.continuousAt p] with t ht
        simp only [c]
        rw [abs_mul_self, Real.sqrt_mul_self_eq_abs, abs_of_pos ht, div_self ht.ne', sign_pos p]; simp
    have con' : c a a =ᶠ[𝓝 0] fun _ => (SignType.sign (wall (s 0) a a) : ℝ) := con
    simp [con'.deriv_eq]
  · have r : √|wall (s 0) a a * wall (s 0) b b - wall (s 0) a b ^ 2| ≠ 0 :=
      (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (sol.angles a b e).symm))).ne'
    rw [ite_eq_right e, (angle_moves s h sol a b e).deriv, pr 0 a b]
    field_simp
    rfl
end Block

section Truss
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- Signed squared distance between two nodes. Each strut carries one number q: its squared length in space, or minus
    its squared duration in time. -/
def gap (q : Sym2 V → ℝ) (x y : V) : ℝ := if x = y then 0 else q s(x, y)

theorem gap_symm (q : Sym2 V → ℝ) (x y : V) : gap q x y = gap q y x := by
  simp only [gap, eq_comm (a := x), Sym2.eq_swap (a := x)]

/-- One block's table of signed squared lengths. -/
def block (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (a b : Fin 5) : ℝ := gap q (B c a) (B c b)

/-- Size of a triangle, whether it lies in space or contains time. -/
noncomputable def hingeArea (q : Sym2 V → ℝ) (t : Finset V) : ℝ := √|area16 (gap q) t| / 4

/-- What the turns around a triangle add up to in flat spacetime: a full turn around a triangle that contains time,
    and nothing around a triangle in space, where the turns are boosts (`boosts_close`). -/
noncomputable def whole (q : Sym2 V → ℝ) (t : Finset V) : ℝ := if area16 (gap q) t < 0 then 2 * π else 0

/-- What is missing around a triangle, compared with flat spacetime. -/
noncomputable def missing (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (t : Finset V) : ℝ :=
  whole q t - (∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = t then angle (block B q c) a b else 0) / 2

/-- Strut numbers that build real blocks of spacetime. -/
def Real31 (B : C → Fin 5 ↪ V) : Set (Sym2 V → ℝ) := {q | ∀ c, Solid (block B q c)}

theorem block_symm (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (a b : Fin 5) :
    block B q c a b = block B q c b a := gap_symm _ _ _

theorem block_diag (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (a : Fin 5) : block B q c a a = 0 := by
  simp [block, gap]

theorem tri_area (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (a b : Fin 5) :
    area16 (gap q) (tri B c a b) = area16 (block B q c) (Finset.univ \ {a, b}) := by
  simp only [area16, tri, Finset.sum_map, block]

/-- The turn between two walls is an angle exactly when the triangle they share contains time. -/
theorem tri_room (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (h : Solid (block B q c)) (a b : Fin 5)
    (hab : a ≠ b) : 4 * (wall (block B q c) a a * wall (block B q c) b b - wall (block B q c) a b ^ 2)
      = room (block B q c) * area16 (gap q) (tri B c a b) := by
  have v := h.volume
  rw [tri_area]
  rw [room_eq] at v ⊢
  exact hinge_area _ (block_symm B q c) (block_diag B q c) (fun e => by rw [e] at v; simp at v) a b hab

theorem tri_area_ne (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (h : Solid (block B q c)) (a b : Fin 5)
    (hab : a ≠ b) : area16 (gap q) (tri B c a b) ≠ 0 := fun z => by
  have e := tri_room B q c h a b hab
  rw [z, mul_zero] at e
  exact h.angles a b hab (by linarith)

theorem tri_hingeArea (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (c : C) (h : Solid (block B q c)) (a b : Fin 5)
    (hab : a ≠ b) : hingeArea q (tri B c a b) = (2 * √|room (block B q c)|)⁻¹ *
      √|wall (block B q c) a a * wall (block B q c) b b - wall (block B q c) a b ^ 2| := by
  have e := tri_room B q c h a b hab
  have f : |wall (block B q c) a a * wall (block B q c) b b - wall (block B q c) a b ^ 2|
      = |room (block B q c)| * (|area16 (gap q) (tri B c a b)| / 2 ^ 2) := by
    rw [← mul_div_assoc, ← abs_mul, ← e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
  rw [f, Real.sqrt_mul (abs_nonneg _), Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num), hingeArea]
  have := (Real.sqrt_pos.mpr (abs_pos.mpr h.volume.ne)).ne'
  field_simp; norm_num

theorem gap_smooth (q : Sym2 V → ℝ) (k : Sym2 V) (x y : V) :
    Differentiable ℝ fun t : ℝ => gap (Function.update q k (q k + t)) x y := by
  by_cases h : x = y
  · simp [gap, h]
  · simp only [gap, h, ite_false]
    by_cases e : s(x, y) = k
    · subst e; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne e]; fun_prop

theorem area_smooth (q : Sym2 V → ℝ) (k : Sym2 V) (t : Finset V) :
    Differentiable ℝ fun r : ℝ => area16 (gap (Function.update q k (q k + r))) t := by
  simp only [area16]
  exact (((Differentiable.fun_sum fun x _ => Differentiable.fun_sum fun y _ =>
    (gap_smooth q k x y).div_const 2)).pow 2).sub
    (Differentiable.fun_sum fun x _ => Differentiable.fun_sum fun y _ => (gap_smooth q k x y).pow 2)

/-- Small changes of the struts keep blocks real. -/
theorem real31_open (B : C → Fin 5 ↪ V) : IsOpen (Real31 B) := by
  have cs : ∀ c a b, Continuous fun q : Sym2 V → ℝ => block B q c a b := fun c a b => by
    by_cases h : B c a = B c b
    · simp only [block, gap, h, ite_true]; exact continuous_const
    · simp only [block, gap, h, ite_false]; fun_prop
  have ct : ∀ c, Continuous fun q : Sym2 V → ℝ => table (block B q c) := fun c => by
    refine continuous_matrix fun i j => ?_
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact (cs c a b).neg.div_const 2
  have cw : ∀ c a b, Continuous fun q : Sym2 V → ℝ => wall (block B q c) a b := fun c a b => by
    simp only [wall]; exact (ct c).matrix_adjugate.matrix_elem _ _
  have cr : ∀ c, Continuous fun q : Sym2 V → ℝ => room (block B q c) := fun c => by
    simp only [room_eq]; exact (ct c).matrix_det.neg
  have e : Real31 B = ⋂ c, ({q | room (block B q c) < 0} ∩
      ((⋂ a, {q | wall (block B q c) a a ≠ 0}) ∩ ⋂ a, ⋂ b, ⋂ _ : a ≠ b,
        ({q | wall (block B q c) a b ^ 2 ≠ wall (block B q c) a a * wall (block B q c) b b} ∩
          ({q | wall (block B q c) a a * wall (block B q c) b b < wall (block B q c) a b ^ 2} ∪
            {q | 0 < wall (block B q c) a a})))) := by
    ext q
    simp only [Real31, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
    exact forall_congr' fun c => ⟨fun h => ⟨h.volume, h.walls, fun a b n => ⟨h.angles a b n,
      (h.angles a b n).lt_or_gt.symm.imp_right (h.spatial a b n)⟩⟩, fun h => ⟨h.1, h.2.1, fun a b n => (h.2.2 a b n).1,
      fun a b n l => (h.2.2 a b n).2.resolve_left l.not_gt⟩⟩
  rw [e]
  exact isOpen_iInter_of_finite fun c => (isOpen_lt (cr c) continuous_const).inter
    ((isOpen_iInter_of_finite fun a => isOpen_ne_fun (cw c a a) continuous_const).inter
      (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
        (isOpen_ne_fun ((cw c a b).pow 2) ((cw c a a).mul (cw c b b))).inter
          ((isOpen_lt ((cw c a a).mul (cw c b b)) ((cw c a b).pow 2)).union (isOpen_lt continuous_const (cw c a a)))))

theorem hingeArea_smooth (B : C → Fin 5 ↪ V) (h : Hinge B) (k : Sym2 V) (q : Sym2 V → ℝ) (hq : q ∈ Real31 B) :
    DifferentiableAt ℝ (fun t => hingeArea (Function.update q k (q k + t)) h.1) 0 := by
  obtain ⟨t, c, a, b, hab, rfl⟩ := h
  have p : area16 (gap (Function.update q k (q k + 0))) (tri B c a b) ≠ 0 := by
    simpa using tri_area_ne B q c (hq c) a b hab
  exact (((area_smooth q k (tri B c a b) 0).abs p).sqrt (abs_pos.mpr p).ne').div_const 4

theorem turn_changes (B : C → Fin 5 ↪ V) (k : Sym2 V) (q : Sym2 V → ℝ) (hq : q ∈ Real31 B) (c : C) (a b : Fin 5)
    (hab : a ≠ b) : DifferentiableAt ℝ (fun t => angle (block B (Function.update q k (q k + t)) c) a b) 0 :=
  (angle_moves (fun t => block B (Function.update q k (q k + t)) c) (fun _ _ => gap_smooth q k _ _)
    (by simpa using hq c) a b hab).differentiableAt

/-- How what is missing changes with a strut. -/
theorem missing_moves (B : C → Fin 5 ↪ V) (h : Hinge B) (k : Sym2 V) (q : Sym2 V → ℝ) (hq : q ∈ Real31 B) :
    HasDerivAt (fun r => missing B (Function.update q k (q k + r)) h.1)
      (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then
        deriv (fun r => angle (block B (Function.update q k (q k + r)) c) a b) 0 else 0) / 2) 0 := by
  have p : area16 (gap (Function.update q k (q k + 0))) h.1 ≠ 0 := by
    obtain ⟨t, c, a, b, hab, rfl⟩ := h
    simpa using tri_area_ne B q c (hq c) a b hab
  have ca := (area_smooth q k h.1).continuous.continuousAt (x := 0)
  have w : (fun r => whole (Function.update q k (q k + r)) h.1) =ᶠ[𝓝 0]
      fun _ => whole (Function.update q k (q k + 0)) h.1 := by
    rcases lt_or_gt_of_ne p with n | n
    · filter_upwards [ca.eventually_lt continuousAt_const n] with r hr
      simp only [whole, hr, n, ite_true]
    · filter_upwards [continuousAt_const.eventually_lt ca n] with r hr
      simp only [whole, not_lt.mpr hr.le, not_lt.mpr n.le, ite_false]
  have w' := (hasDerivAt_const (0 : ℝ) (whole (Function.update q k (q k + 0)) h.1)).congr_of_eventuallyEq w
  rw [neg_div, ← zero_sub]
  refine w'.fun_sub (HasDerivAt.div_const ?_ 2)
  refine HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  by_cases e : a ≠ b ∧ tri B c a b = h.1
  · simp only [ite_eq_left e]; exact (turn_changes B k q hq c a b e.1).hasDerivAt
  · simp only [ite_eq_right e]; exact hasDerivAt_const _ _

/-- **Schläfli's identity for a whole truss of spacetime.** -/
theorem schlafli_truss (B : C → Fin 5 ↪ V) (k : Sym2 V) (q : Sym2 V → ℝ) (hq : q ∈ Real31 B) :
    ∑ h : Hinge B, hingeArea q h.1 * (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then
        deriv (fun r => angle (block B (Function.update q k (q k + r)) c) a b) 0 else 0) / 2) = 0 := by
  set D : C → Fin 5 → Fin 5 → ℝ := fun c a b =>
    deriv (fun r => angle (block B (Function.update q k (q k + r)) c) a b) 0 with hD
  have one : ∀ c, ∑ a, ∑ b, (if a ≠ b then hingeArea q (tri B c a b) * D c a b else 0) = 0 := fun c => by
    have sol := hq c
    have z := schlafli_block (fun t => block B (Function.update q k (q k + t)) c)
      (fun _ _ => gap_smooth q k _ _) (fun _ _ _ => block_symm _ _ _ _ _) (by simpa using sol)
    simp only [add_zero, Function.update_eq_self] at z
    refine Eq.trans ?_ ((congrArg ((2 * √|room (block B q c)|)⁻¹ * ·) z).trans (mul_zero _))
    show _ = _ * _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases e : a = b
    · simp [e]
    · simp only [e, ne_eq, not_false_eq_true, ite_true, ite_false]
      rw [tri_hingeArea B q c sol a b e, mul_assoc]
  have pick : ∀ c a b, ∑ h : Hinge B, hingeArea q h.1 * (if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0)
      = if a ≠ b then hingeArea q (tri B c a b) * D c a b else 0 := fun c a b => by
    by_cases e : a = b
    · simp [e]
    · rw [Finset.sum_eq_single ⟨tri B c a b, c, a, b, e, rfl⟩]
      · simp [e]
      · intro h _ hne
        have : tri B c a b ≠ h.1 := fun q => hne (Subtype.ext q.symm)
        simp [this]
      · simp
  have sw : ∑ h : Hinge B, hingeArea q h.1 * (∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (one c)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => pick c a b
  have : ∀ h : Hinge B, hingeArea q h.1 * (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) / 2)
      = -(1 / 2) * (hingeArea q h.1 * ∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) :=
    fun h => by ring
  rw [Finset.sum_congr rfl fun h _ => this h, ← Finset.mul_sum, sw, mul_zero]

/-- **Gravity on any truss of spacetime**, with a direction of time in every block. -/
noncomputable def trussSpacetime (B : C → Fin 5 ↪ V) : Regge4 (Sym2 V) (Hinge B) where
  admissible := Real31 B
  admissible_open := real31_open B
  area h q := hingeArea q h.1
  dArea h k q := deriv (fun t => hingeArea (Function.update q k (q k + t)) h.1) 0
  δ h q := missing B q h.1
  dδ h k q := -(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then
    deriv (fun r => angle (block B (Function.update q k (q k + r)) c) a b) 0 else 0) / 2
  hasDerivArea h k q hq := (hingeArea_smooth B h k q hq).hasDerivAt
  hasDerivδ h k q hq := missing_moves B h k q hq
  schlafli k q hq := schlafli_truss B k q hq

/-- **The full law of gravity with time in it.** The total action is stationary exactly when, for every strut, what is
    missing around each triangle, weighted by how the strut changes its area, adds up to −8πG times the push of
    matter. Struts may run through space or through time. -/
theorem full_gravity_in_time (B : C → Fin 5 ↪ V) (q : Sym2 V → ℝ) (hq : q ∈ Real31 B) (G : ℝ) (hG : 0 < G)
    (Sm : (Sym2 V → ℝ) → ℝ) (T : Sym2 V → ℝ)
    (hm : ∀ k, HasDerivAt (fun t => Sm (Function.update q k (q k + t))) (T k) 0) :
    (∀ k, HasDerivAt (fun t => (trussSpacetime B).action (Function.update q k (q k + t)) / (8 * π * G) +
      Sm (Function.update q k (q k + t))) 0 0) ↔
    ∀ k, ∑ h : Hinge B, deriv (fun t => hingeArea (Function.update q k (q k + t)) h.1) 0 * missing B q h.1
      = -(8 * π * G) * T k :=
  forall_congr' fun k => regge_einstein (trussSpacetime B) q hq k G (T k) hG Sm (hm k)
end Truss

section Exists

/-- The rational table of a block with corners on two slices of time: struts within a slice are +1, struts between
    slices are −1. -/
def twoSlices (f : Fin 5 → Bool) : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  Fin.cases (Fin.cases 0 (fun _ => 1) j) (fun a => Fin.cases 1 (fun b =>
    if a = b then 0 else if f a = f b then -1 / 2 else 1 / 2) j) i

/-- How many corners share a corner's slice. -/
def mates (f : Fin 5 → Bool) (a : Fin 5) : ℕ := (Finset.univ.filter fun b => f b = f a).card

/-- Its minors. -/
def twoWalls (f : Fin 5 → Bool) : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  let side (a : Fin 5) : ℚ := (9 - 2 * mates f a) / 16
  let own (a : Fin 5) : ℚ := if mates f a = 4 then 1 else if mates f a = 1 then -1 / 2 else
    if mates f a = 3 then 3 / 2 else 1
  let near (a : Fin 5) : ℚ := if mates f a = 4 then -3 / 8 else if mates f a = 3 then -7 / 8 else -11 / 8
  Fin.cases (Fin.cases (-1 / 8) (fun b => side b) j) (fun a => Fin.cases (side a) (fun b =>
    if a = b then own a else if f a = f b then near a else 1 / 8) j) i

/-- Which slice a corner is on, as a sign. -/
def side (f : Fin 5 → Bool) (a : Fin 5) : ℚ := if f a then 1 else -1

theorem side_sq (f : Fin 5 → Bool) (a : Fin 5) : side f a * side f a = 1 := by unfold side; split_ifs <;> norm_num

/-- The corners' part of the table: half of (one less the table of sides). -/
def corners (f : Fin 5 → Bool) : Matrix (Fin 5) (Fin 5) ℚ := (2⁻¹ : ℚ) • (1 - Matrix.vecMulVec (side f) (side f))

theorem corners_det (f : Fin 5 → Bool) : (corners f).det = -1 / 8 := by
  have : (1 - Matrix.vecMulVec (side f) (side f)).det = 1 - dotProduct (side f) (side f) := by
    rw [sub_eq_add_neg, ← Matrix.neg_vecMulVec, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [sub_eq_add_neg]
  rw [corners, Matrix.det_smul, this, dotProduct, Finset.sum_congr rfl fun a _ => side_sq f a]
  norm_num

/-- Taking a mix of the other columns from the first one clears it, all but its top. -/
def clear (f : Fin 5 → Bool) (i : Fin 6) : ℚ :=
  Fin.cases 1 (fun a => -2 * (1 - side f a * (∑ b, side f b) / 4)) i

theorem slices_corner (f : Fin 5 → Bool) (a b : Fin 5) : twoSlices f a.succ b.succ = corners f a b := by
  by_cases e : a = b
  · subst e; simp [twoSlices, corners, Matrix.vecMulVec_apply, side_sq]
  · cases h : f a <;> cases h' : f b <;> simp [twoSlices, corners, Matrix.vecMulVec_apply, side, e, h, h'] <;> norm_num

open scoped Matrix in
theorem clear_works (f : Fin 5 → Bool) :
    twoSlices f *ᵥ clear f = Pi.single 0 (-2 * (5 - (∑ b, side f b) ^ 2 / 4)) := by
  have sq1 : ∀ b, side f b ^ 2 = 1 := fun b => by rw [pow_two, side_sq]
  ext i
  refine Fin.cases ?_ (fun a => ?_) i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 5), Pi.single_eq_same]
    simp [twoSlices, clear, Fin.sum_univ_succ]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 5), slices_corner]
    have h0 : twoSlices f a.succ 0 = 1 := rfl
    have hc : ∀ b : Fin 5, clear f b.succ = -2 * (1 - side f b * (∑ b, side f b) / 4) := fun _ => rfl
    have c0 : clear f 0 = 1 := rfl
    rw [h0, c0, Finset.sum_congr rfl fun b _ => show corners f a b * clear f b.succ
      = -(if a = b then 1 - side f b * (∑ b, side f b) / 4 else 0)
        + (side f a * side f b - side f a * (∑ b, side f b) / 4) by
      rw [hc, corners, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
      split_ifs <;> simp only [smul_eq_mul] <;> linear_combination -side f a * (∑ b, side f b) / 4 * side_sq f b]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
    ring

open scoped Matrix in
/-- If M sends a column with top 1 to a column with only a top, c, then det M is c times M's first minor. -/
theorem det_of_clear {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (v : Fin (n + 1) → ℚ) (c : ℚ) (v0 : v 0 = 1)
    (h : M *ᵥ v = Pi.single 0 c) : M.det = c * (M.submatrix Fin.succ Fin.succ).det := by
  have h := congrFun (congrArg (M.adjugate *ᵥ ·) h) 0
  have minor : M.adjugate 0 0 = (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]; simp [Fin.succAbove_zero]
  simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, v0, minor, mul_comm] using h

/-- The size of a block between two slices, for every way of sharing out its corners. -/
theorem two_slices_det_eq (f : Fin 5 → Bool) : (twoSlices f).det = (5 - (∑ b, side f b) ^ 2 / 4) / 4 := by
  have minor : (twoSlices f).submatrix Fin.succ Fin.succ = corners f := Matrix.ext fun a b => slices_corner f a b
  rw [det_of_clear (twoSlices f) (clear f) _ rfl (clear_works f), minor, corners_det]
  ring

theorem two_slices_mul : ∀ f : Fin 5 → Bool, (∃ a b, f a ≠ f b) → 0 < (5 - (∑ b, side f b) ^ 2 / 4) / 4 ∧
    ∀ i j, (twoSlices f * twoWalls f) i j = if i = j then (5 - (∑ b, side f b) ^ 2 / 4) / 4 else 0 := by
  decide +kernel

theorem two_slices_det (f : Fin 5 → Bool) (hf : ∃ a b, f a ≠ f b) :
    0 < (twoSlices f).det ∧ twoSlices f * twoWalls f = (twoSlices f).det • 1 := by
  rw [two_slices_det_eq]
  refine ⟨(two_slices_mul f hf).1, Matrix.ext fun i j => ?_⟩
  rw [(two_slices_mul f hf).2 i j, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem two_walls_solid : ∀ f : Fin 5 → Bool, (∃ a b, f a ≠ f b) → (∀ a : Fin 5, twoWalls f a.succ a.succ ≠ 0) ∧
    ∀ a b : Fin 5, a ≠ b → twoWalls f a.succ b.succ ^ 2 ≠ twoWalls f a.succ a.succ * twoWalls f b.succ b.succ ∧
      (twoWalls f a.succ b.succ ^ 2 < twoWalls f a.succ a.succ * twoWalls f b.succ b.succ →
        0 < twoWalls f a.succ a.succ) := by
  decide +kernel

/-- Blocks between two slices of time are real. -/
theorem two_slices_real (f : Fin 5 → Bool) (hf : ∃ a b, f a ≠ f b) :
    Solid fun a b => if a = b then 0 else if f a = f b then 1 else -1 := by
  set s : Fin 5 → Fin 5 → ℝ := fun a b => if a = b then 0 else if f a = f b then 1 else -1 with hs
  obtain ⟨dQ, mQ⟩ := two_slices_det f hf
  obtain ⟨w1, w2⟩ := two_walls_solid f hf
  have hQ : table s = (twoSlices f).map (Rat.castHom ℝ) := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [table, twoSlices]
    · simp [table, twoSlices]
    · simp [table, twoSlices]
    · show -s a b / 2 = ((if a = b then 0 else if f a = f b then -1 / 2 else 1 / 2 : ℚ) : ℝ)
      simp only [hs]; split_ifs <;> norm_num
  have aQ : (twoSlices f).adjugate = twoWalls f := by
    have h1 : (twoSlices f).adjugate * (twoSlices f * twoWalls f) = (twoSlices f).det • twoWalls f := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
    rw [mQ, Matrix.mul_smul, mul_one] at h1
    exact smul_right_injective _ dQ.ne' h1
  have w : ∀ a b, wall s a b = ((twoWalls f a.succ b.succ : ℚ) : ℝ) := fun a b => by
    rw [wall, hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, aQ]; rfl
  refine ⟨?_, fun a => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · rw [room_eq, hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simpa using dQ
  · rw [w]; exact_mod_cast w1 a
  · rw [w, w, w]; exact_mod_cast (w2 a b hab).1
  · rw [w, w, w]; exact_mod_cast (w2 a b hab).2

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- **Spacetimes with time exist.** Put the nodes on slices of time so that every block has corners on exactly two
    slices. Struts of squared length +1 within a slice and −1 between slices then build real blocks everywhere. These
    are the blocks of causal dynamical triangulations. -/
theorem sliced_truss_exists (B : C → Fin 5 ↪ V) (slice : V → ℤ)
    (two : ∀ c, ∃ m n, m ≠ n ∧ (∀ a, slice (B c a) = m ∨ slice (B c a) = n) ∧
      (∃ a, slice (B c a) = m) ∧ ∃ a, slice (B c a) = n) :
    (Sym2.lift ⟨fun x y => if slice x = slice y then 1 else -1, fun x y => by simp only [eq_comm]⟩)
      ∈ (trussSpacetime B).admissible := by
  intro c
  obtain ⟨m, n, hmn, all, ⟨a, ha⟩, b, hb⟩ := two c
  have g := two_slices_real (fun a => decide (slice (B c a) = m)) ⟨a, b, by simp [ha, hb, hmn.symm]⟩
  convert g using 1
  funext x y
  simp only [block, gap, Sym2.lift_mk, EmbeddingLike.apply_eq_iff_eq]
  by_cases e : x = y
  · simp [e]
  · rcases all x with h | h <;> rcases all y with h' | h' <;> simp [e, h, h', hmn, hmn.symm]
end Exists
end SpacetimeGravity

/-! ## §101 The smooth limit

The truss rule for gravity (`bend`, §85) counts differences along struts. This section shrinks the struts.

* Differences settle on derivatives, so the rule becomes Einstein's linear rule on smooth spacetime: `bend_settles`.
* Gravity need not be weak. An observer who falls freely sees flat geometry with no slope at the place where they are, and
  there the nonlinear terms of Einstein's curvature vanish: `einstein_falling`. So a truss laid in that frame counts
  Einstein's full curvature, and its law becomes G = 8πG·T exactly: `truss_counts_einstein`, `full_einstein`.

What is not proved. That a falling frame exists at every point is a standard fact, taken as a hypothesis (`Falling`);
`tidal_curved` gives a curved example. The rule used here is the one of §85, checked point by point.
That Regge's nonlinear equations reduce to it on a fine truss is not proved, nor that whole solutions of Regge's nonlinear equations (§98, §100) close in on solutions of Einstein's is not proved. -/

namespace SmoothLimit

/-- Space and time with no grain: four real coordinates. -/
abbrev Smooth := Fin 4 → ℝ

/-- A node's place, when struts have length a and node 0 sits at x. -/
def place (x : Smooth) (a : ℝ) (n : Node) : Smooth := x + a • fun i => (n i : ℝ)

/-- A smooth field read off at the nodes. -/
def read (x : Smooth) (a : ℝ) (g : Smooth → ℝ) (n : Node) : ℝ := g (place x a n)

/-- Second derivative along directions i and j. -/
noncomputable def d2 (i j : Fin 4) (g : Smooth → ℝ) (x : Smooth) : ℝ :=
  fderiv ℝ (fderiv ℝ g) x (Pi.single i 1) (Pi.single j 1)

/-- Differences over a², at every node, close in on L as the struts shrink. -/
def Settles (f : ℝ → Node → ℝ) (L : ℝ) : Prop := ∀ m, Tendsto (fun a => f a m / a ^ 2) (𝓝[>] 0) (𝓝 L)

theorem Settles.add {f g : ℝ → Node → ℝ} {L M : ℝ} (hf : Settles f L) (hg : Settles g M) :
    Settles (fun a => f a + g a) (L + M) := fun m => by
  simpa only [Pi.add_apply, add_div] using (hf m).add (hg m)
theorem Settles.sub {f g : ℝ → Node → ℝ} {L M : ℝ} (hf : Settles f L) (hg : Settles g M) :
    Settles (fun a => f a - g a) (L - M) := fun m => by
  simpa only [Pi.sub_apply, sub_div] using (hf m).sub (hg m)
theorem Settles.smul {f : ℝ → Node → ℝ} {L : ℝ} (c : ℝ) (hf : Settles f L) :
    Settles (fun a => c • f a) (c * L) := fun m => by
  simpa only [Pi.smul_apply, smul_eq_mul, mul_div_assoc] using (hf m).const_mul c
theorem Settles.sum {ι : Type*} [Fintype ι] {f : ι → ℝ → Node → ℝ} {L : ι → ℝ} (h : ∀ k, Settles (f k) (L k)) :
    Settles (fun a => ∑ k, f k a) (∑ k, L k) := fun m => by
  simpa only [Finset.sum_apply, Finset.sum_div] using tendsto_finsetSum Finset.univ fun k _ => h k m
theorem Settles.onward {f : ℝ → Node → ℝ} {L : ℝ} (i : Fin 4) (h : Settles f L) :
    Settles (fun a => onward i (f a)) L := fun m => h (m + step i)
theorem Settles.backward {f : ℝ → Node → ℝ} {L : ℝ} (i : Fin 4) (h : Settles f L) :
    Settles (fun a => backward i (f a)) L := fun m => h (m - step i)

/-- **Differences along struts become derivatives.** -/
theorem differences_settle (g : Smooth → ℝ) (hg : ContDiff ℝ 2 g) (x : Smooth) (i j : Fin 4) :
    Settles (fun a => aheadL i (aheadL j (read x a g))) (d2 i j g x) := fun m => by
  have d1 : ∀ y, HasFDerivAt g (fderiv ℝ g y) y := fun y => (hg.differentiable (by norm_num) y).hasFDerivAt
  have d2' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have tay := fun v w => Convex.taylor_approx_two_segment (s := Set.univ) (f := g) (f' := fderiv ℝ g) (x := x)
    convex_univ (fun y _ => d1 y) (Set.mem_univ x) d2'.hasFDerivWithinAt (v := v) (w := w) (by simp) (by simp)
  let o : Smooth := fun k => (m k : ℝ)
  have t1 := (tay (o + Pi.single i 1) (Pi.single j 1)).sub (tay o (Pi.single j 1))
  have t2 := t1.tendsto_div_nhds_zero
  have t3 := t2.add_const (d2 i j g x)
  rw [zero_add] at t3
  refine t3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have a0 : a ≠ 0 := (show (0 : ℝ) < a from ha).ne'
  have p : ∀ n : Node, place x a (n + step j) = x + a • (fun k => (n k : ℝ)) + a • Pi.single j 1 := fun n => by
    funext k; simp [place, step, Pi.single_apply, mul_add, add_assoc]
  have p' : ∀ n : Node, place x a n = x + a • (fun k => (n k : ℝ)) := fun n => rfl
  have p'' : (fun k => ((m + step i) k : ℝ)) = o + Pi.single i 1 := by
    funext k; simp [step, o, Pi.single_apply]
  simp only [aheadL, LinearMap.coe_mk, AddHom.coe_mk, ahead, read]
  rw [show m + Pi.single i 1 + Pi.single j 1 = (m + step i) + step j from rfl, show m + Pi.single j 1 = m + step j from rfl,
    show m + Pi.single i 1 = m + step i from rfl, p, p, p', p', p'']
  simp only [d2, map_add, add_apply, smul_eq_mul, smul_add, add_assoc]
  field_simp
  ring

/-- Einstein's linear rule on smooth spacetime, for a small stretch H of the flat geometry. -/
noncomputable def smoothBend (w : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → Smooth → ℝ) (i j : Fin 4) (x : Smooth) : ℝ :=
  ∑ k, w k * d2 k k (H i j) x - ∑ k, w k * d2 i k (H k j) x - ∑ k, w k * d2 j k (H k i) x
    + ∑ k, w k * d2 i j (H k k) x
    + if i = j then (w i)⁻¹ * (∑ k, w k * ∑ l, w l * d2 k l (H l k) x - ∑ k, w k * ∑ l, w l * d2 k k (H l l) x)
      else 0

/-- **The truss rule becomes Einstein's smooth rule.** Read any smooth stretch of spacetime off at the nodes. As the
    struts shrink, the curvature counted along the struts closes in on the curvature of smooth spacetime. -/
theorem bend_settles (w : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → Smooth → ℝ) (hH : ∀ i j, ContDiff ℝ 2 (H i j))
    (x : Smooth) (i j : Fin 4) :
    Settles (fun a => bend w (fun i j => read x a (H i j)) i j) (smoothBend w H i j x) := by
  have D := fun i j k l => differences_settle (H i j) (hH i j) x k l
  -- each part of the rule, as a shifted double difference
  have flow : ∀ i j, Settles (fun a => aheadL i (netFlow w (fun i j => read x a (H i j)) j))
      (∑ k, w k * d2 i k (H k j) x) := fun i j => by
    have h := Settles.sum fun k => ((D k j i k).backward k).smul (w k)
    convert h using 2 with a
    simp only [netFlow, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← backL_aheadL, ← backward_aheadL, aheadL_comm]
  have tot : ∀ i j, Settles (fun a => aheadL i (aheadL j (total w (fun i j => read x a (H i j)))))
      (∑ k, w k * d2 i j (H k k) x) := fun i j => by
    have h := Settles.sum fun k => ((D k k i j).backward k).smul (w k)
    convert h using 2 with a
    simp only [total, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have c : ∀ (i k : Fin 4) (f : Node → ℝ), aheadL i (backward k f) = backward k (aheadL i f) := fun i k f => by
      funext y; simp only [aheadL, backward, LinearMap.coe_mk, AddHom.coe_mk, ahead, step]; congr 2; abel
    rw [c, c]
  have wav : Settles (fun a => wave w (read x a (H i j))) (∑ k, w k * d2 k k (H i j) x) := by
    have h := Settles.sum fun k => ((D i j k k).backward k).smul (w k)
    convert h using 2 with a
    rw [wave_eq]
    exact Finset.sum_congr rfl fun k _ => by rw [← backward_aheadL]
  have kn : Settles (fun a => knot w (fun i j => read x a (H i j)))
      (∑ k, w k * ∑ l, w l * d2 k l (H l k) x - ∑ k, w k * ∑ l, w l * d2 k k (H l l) x) := by
    have h1 := Settles.sum fun k => ((flow k k).backward k).smul (w k)
    have h2 := Settles.sum fun k => ((tot k k).backward k).smul (w k)
    convert h1.sub h2 using 2 with a
    rw [knot, wave_eq]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => by rw [← backward_aheadL]
  have main := ((wav.sub (flow i j)).sub (flow j i)).add (tot i j)
  by_cases e : i = j
  · have r := main.add ((kn.onward i).smul (w i)⁻¹)
    convert r using 2 with a
    · simp only [bend, e, ite_true]
    · simp only [smoothBend, e, ite_true]
  · convert main using 2 with a
    · simp only [bend, e, ite_false, add_zero]
    · simp only [smoothBend, e, ite_false, add_zero]

/-- **Einstein's smooth equations from the truss.** If a smooth stretch H obeys the truss law with source S, with
    an error that shrinks faster than a², then H obeys Einstein's equations on smooth spacetime exactly. This is for
    weak gravity. -/
theorem smooth_einstein (w : Fin 4 → ℝ) (κ : ℝ) (H S : Fin 4 → Fin 4 → Smooth → ℝ)
    (hH : ∀ i j, ContDiff ℝ 2 (H i j)) (x : Smooth) (i j : Fin 4)
    (law : Tendsto (fun a => (bend w (fun i j => read x a (H i j)) i j 0 - κ * a ^ 2 * S i j x) / a ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    smoothBend w H i j x = κ * S i j x := by
  have b := bend_settles w H hH x i j 0
  have c : Tendsto (fun a => bend w (fun i j => read x a (H i j)) i j 0 / a ^ 2) (𝓝[>] 0) (𝓝 (κ * S i j x)) := by
    have := law.add_const (κ * S i j x)
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have a0 : a ≠ 0 := (show (0 : ℝ) < a from ha).ne'
    field_simp; ring
  exact tendsto_nhds_unique b c

/-- The other way: a smooth solution obeys the truss law, up to an error that vanishes with the struts. -/
theorem einstein_on_truss (w : Fin 4 → ℝ) (κ : ℝ) (H S : Fin 4 → Fin 4 → Smooth → ℝ)
    (hH : ∀ i j, ContDiff ℝ 2 (H i j)) (x : Smooth) (i j : Fin 4) (law : smoothBend w H i j x = κ * S i j x) :
    Tendsto (fun a => bend w (fun i j => read x a (H i j)) i j 0 / a ^ 2) (𝓝[>] 0) (𝓝 (κ * S i j x)) :=
  law ▸ bend_settles w H hH x i j 0

/-! ### The full equations, in a falling frame -/

/-- Slope along direction i. -/
noncomputable def slope (i : Fin 4) (g : Smooth → ℝ) (x : Smooth) : ℝ := fderiv ℝ g x (Pi.single i 1)

/-- The metric's inverse at a point. -/
noncomputable def inverse (g : Fin 4 → Fin 4 → Smooth → ℝ) (k l : Fin 4) (x : Smooth) : ℝ :=
  (Matrix.of fun i j => g i j x)⁻¹ k l

/-- Christoffel's symbols: how straight lines bend in these coordinates. -/
noncomputable def christoffel (g : Fin 4 → Fin 4 → Smooth → ℝ) (k i j : Fin 4) (x : Smooth) : ℝ :=
  ∑ l, inverse g k l x * ((slope i (g l j) x + slope j (g l i) x - slope l (g i j) x) / 2)

/-- Ricci's curvature in full, with its nonlinear terms. -/
noncomputable def ricci (g : Fin 4 → Fin 4 → Smooth → ℝ) (i j : Fin 4) (x : Smooth) : ℝ :=
  ∑ k, (slope k (christoffel g k i j) x - slope j (christoffel g k i k) x)
    + ∑ k, ∑ l, (christoffel g k k l x * christoffel g l i j x - christoffel g k j l x * christoffel g l i k x)

/-- Einstein's curvature in full. -/
noncomputable def einstein (g : Fin 4 → Fin 4 → Smooth → ℝ) (i j : Fin 4) (x : Smooth) : ℝ :=
  ricci g i j x - g i j x / 2 * ∑ k, ∑ l, inverse g k l x * ricci g k l x

/-- Coordinates of an observer falling freely at x: there the geometry is flat and has no slope. Curvature is still
    there, in the second derivatives. -/
structure Falling (w : Fin 4 → ℝ) (g : Fin 4 → Fin 4 → Smooth → ℝ) (x : Smooth) : Prop where
  flat : ∀ i j, g i j x = FullGravity.flat w i j
  level : ∀ i j k, slope k (g i j) x = 0

/-- Order of differences does not matter. -/
theorem d2_symm (g : Smooth → ℝ) (hg : ContDiff ℝ 2 g) (x : Smooth) (i j : Fin 4) : d2 i j g x = d2 j i g x :=
  (hg.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- Where a factor vanishes, only its slope counts. -/
theorem slope_mul_zero (f h : Smooth → ℝ) (x : Smooth) (hf : ContinuousAt f x) (h0 : h x = 0)
    (hh : DifferentiableAt ℝ h x) : HasFDerivAt (fun y => f y * h y) (f x • fderiv ℝ h x) x := by
  rw [hasFDerivAt_iff_isLittleO]
  have a := (hasFDerivAt_iff_isLittleO.mp hh.hasFDerivAt)
  have b : (fun y => f y * (h y - h x - fderiv ℝ h x (y - x))) =o[𝓝 x] fun y => y - x := by
    simpa using (hf.isBigO_one ℝ).mul_isLittleO a.norm_right |>.norm_right
  have c : (fun y => (f y - f x) * fderiv ℝ h x (y - x)) =o[𝓝 x] fun y => y - x := by
    have s : (fun y => f y - f x) =o[𝓝 x] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]; simpa using hf.sub_const (f x)
    simpa using (s.mul_isBigO ((fderiv ℝ h x).isBigO_sub (𝓝 x) x).norm_right).norm_right
  refine (b.add c).congr_left fun y => ?_
  rw [h0, show (f x • fderiv ℝ h x) (y - x) = f x * fderiv ℝ h x (y - x) from rfl]; ring

/-- **In a falling frame the nonlinear terms vanish.** At that point, Einstein's full curvature is −½ of his linear
    rule. -/
theorem einstein_falling (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (g : Fin 4 → Fin 4 → Smooth → ℝ)
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) (x : Smooth) (fall : Falling w g x)
    (i j : Fin 4) : einstein g i j x = -(smoothBend w g i j x) / 2 := by
  have mat : (Matrix.of fun i j => g i j x) = Matrix.diagonal fun i => (w i)⁻¹ := by
    ext i j; simp [fall.flat, FullGravity.flat, Matrix.diagonal_apply]
  have det0 : (Matrix.of fun i j => g i j x).det ≠ 0 := by
    rw [mat, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hw i)
  have inv0 : ∀ k l, inverse g k l x = if k = l then w k else 0 := fun k l => by
    have : (Matrix.diagonal fun i => (w i)⁻¹)⁻¹ = Matrix.diagonal w := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg _ (funext fun i => inv_mul_cancel₀ (hw i))
    rw [inverse, mat, this, Matrix.diagonal_apply]
  have cont : ∀ k l, ContinuousAt (inverse g k l) x := fun k l => by
    have cm : Continuous fun y => Matrix.of fun i j => g i j y := continuous_matrix fun i j => (hg i j).continuous
    have e : inverse g k l = fun y => ((Matrix.of fun i j => g i j y).det)⁻¹ *
        (Matrix.of fun i j => g i j y).adjugate k l := by
      funext y; rw [inverse, Matrix.inv_def]; simp
    rw [e]
    exact (cm.matrix_det.continuousAt.inv₀ det0).mul (cm.matrix_adjugate.matrix_elem k l).continuousAt
  have gam0 : ∀ k i j, christoffel g k i j x = 0 := fun k i j => by simp [christoffel, fall.level]
  have sd : ∀ i j k, DifferentiableAt ℝ (slope k (g i j)) x := fun i j k =>
    (((hg i j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).clm_apply
      (differentiableAt_const _)
  have ss : ∀ i j k l, fderiv ℝ (slope k (g i j)) x (Pi.single l 1) = d2 l k (g i j) x := fun i j k l => by
    have := (((hg i j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single k (1 : ℝ) : Smooth) x)
    rw [show slope k (g i j) = fun y => fderiv ℝ (g i j) y (Pi.single k 1) from rfl, this.fderiv]
    simp [d2]
  have dgam : ∀ m k i j, slope m (christoffel g k i j) x
      = w k * ((d2 m i (g k j) x + d2 m j (g k i) x - d2 m k (g i j) x) / 2) := fun m k i j => by
    have dh : ∀ l, DifferentiableAt ℝ
        (fun y => (slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2) x := fun l => by
      have := (((sd l j i).fun_add (sd l i j)).fun_sub (sd i j l)).fun_mul (differentiableAt_const (2⁻¹ : ℝ))
      simpa only [div_eq_mul_inv] using this
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => slope_mul_zero (inverse g k l)
      (fun y => (slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2) x (cont k l)
      (by simp [fall.level]) (dh l)
    rw [slope, show christoffel g k i j = fun y => ∑ l, inverse g k l y *
      ((slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2) from rfl, h.fderiv]
    have inner : ∀ l, fderiv ℝ (fun y => (slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2) x
        (Pi.single m 1) = (d2 m i (g l j) x + d2 m j (g l i) x - d2 m l (g i j) x) / 2 := fun l => by
      have := ((((sd l j i).hasFDerivAt.fun_add (sd l i j).hasFDerivAt).fun_sub (sd i j l).hasFDerivAt).const_smul (1 / 2 : ℝ))
      rw [show (fun y => (slope i (g l j) y + slope j (g l i) y - slope l (g i j) y) / 2) =
        (1 / 2 : ℝ) • fun y => slope i (g l j) y + slope j (g l i) y - slope l (g i j) y from
        funext fun y => by simp only [Pi.smul_apply, smul_eq_mul]; ring,
        this.fderiv]
      simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, ss]; ring
    simp only [sum_apply, smul_apply, smul_eq_mul, inner, inv0]
    simp
  have ric : ∀ i j, ricci g i j x = ∑ k, w k * ((d2 i k (g k j) x + d2 j k (g k i) x - d2 k k (g i j) x
      - d2 i j (g k k) x) / 2) := fun i j => by
    simp only [ricci, gam0, dgam, mul_zero, sub_self, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [d2_symm _ (hg k j) x k i, d2_symm _ (hg k i) x k j, d2_symm _ (hg k k) x j i, sym i k]; ring
  have tr : ∑ k, ∑ l, inverse g k l x * ricci g k l x = ∑ k, w k * ricci g k k x := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [inv0]
  rw [einstein, tr, fall.flat]
  simp only [ric, smoothBend, FullGravity.flat]
  have s10 := sym 1 0; have s20 := sym 2 0; have s30 := sym 3 0
  have s21 := sym 2 1; have s31 := sym 3 1; have s32 := sym 3 2
  have y := fun i j k l => d2_symm _ (hg i j) x k l
  by_cases e : i = j
  · subst e
    simp only [ite_true, Fin.sum_univ_four, s10, s20, s30, s21, s31, s32]
    simp only [y _ _ 1 0, y _ _ 2 0, y _ _ 3 0, y _ _ 2 1, y _ _ 3 1, y _ _ 3 2]
    ring
  · simp only [e, ite_false, zero_div, zero_mul, sub_zero, add_zero]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **The truss counts Einstein's full curvature.** Lay a truss in the frame of a freely falling observer, in any
    smooth curved spacetime. As the struts shrink, the truss rule gives exactly −2 times Einstein's curvature at that
    point. All the nonlinear terms are included, and gravity need not be weak. -/
theorem truss_counts_einstein (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (g : Fin 4 → Fin 4 → Smooth → ℝ)
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) (x : Smooth) (fall : Falling w g x)
    (i j : Fin 4) :
    Settles (fun a => bend w (fun i j => read x a (g i j)) i j) (-2 * einstein g i j x) := by
  rw [einstein_falling w hw g hg sym x fall i j]
  convert bend_settles w g hg x i j using 1; ring

/-- **Einstein's full equations.** If the truss law holds in the falling frame at x, up to an error that shrinks faster
    than a², then the smooth spacetime obeys Einstein's equations there, G = 8πG·T, and the other way round. -/
theorem full_einstein (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) (G : ℝ) (g T : Fin 4 → Fin 4 → Smooth → ℝ)
    (hg : ∀ i j, ContDiff ℝ 2 (g i j)) (sym : ∀ i j, g i j = g j i) (x : Smooth) (fall : Falling w g x)
    (i j : Fin 4) :
    Tendsto (fun a => (bend w (fun i j => read x a (g i j)) i j 0 - -(16 * π * G) * a ^ 2 * T i j x) / a ^ 2)
      (𝓝[>] 0) (𝓝 0) ↔ einstein g i j x = 8 * π * G * T i j x := by
  have e := einstein_falling w hw g hg sym x fall i j
  constructor
  · intro law
    have := smooth_einstein w (-(16 * π * G)) g T hg x i j law
    rw [e, this]; ring
  · intro law
    have s : smoothBend w g i j x = -(16 * π * G) * T i j x := by linarith
    have := (einstein_on_truss w _ g T hg x i j s).sub_const (-(16 * π * G) * T i j x)
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have a0 : a ≠ 0 := (show (0 : ℝ) < a from ha).ne'
    field_simp

/-- A curved spacetime seen from a falling frame: clocks run slower away from the middle, by an amount that
    grows with the square of the distance along direction 1. -/
noncomputable def tidal (w : Fin 4 → ℝ) (i j : Fin 4) (y : Smooth) : ℝ :=
  FullGravity.flat w i j + if i = 0 ∧ j = 0 then y 1 ^ 2 else 0

/-- **Falling frames can hold real curvature.** So the two theorems above are not empty. -/
theorem tidal_curved (w : Fin 4 → ℝ) (hw : ∀ i, w i ≠ 0) :
    Falling w (tidal w) 0 ∧ einstein (tidal w) 3 3 0 = (w 3)⁻¹ * w 0 * w 1 := by
  have s : ∀ i j (y : Smooth), HasFDerivAt (tidal w i j)
      ((if i = 0 ∧ j = 0 then 2 * y 1 else 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) y :=
    fun i j y => by
      by_cases e : i = 0 ∧ j = 0
      · have p := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt (x := y)).pow 2
        have q := p.const_add (FullGravity.flat w i j)
        have f : tidal w i j = fun y => FullGravity.flat w i j + y 1 ^ 2 := by
          funext y; simp [tidal, e]
        rw [f, ite_eq_left e]
        refine q.congr_fderiv ?_
        ext v; simp
      · have f : tidal w i j = fun _ => FullGravity.flat w i j := by funext y; simp [tidal, e]
        rw [f, ite_eq_right e, zero_smul]; exact hasFDerivAt_const _ _
  have fall : Falling w (tidal w) 0 := ⟨fun i j => by simp [tidal], fun i j k => by rw [slope, (s i j 0).fderiv]; simp⟩
  refine ⟨fall, ?_⟩
  have c2 : ∀ i j, ContDiff ℝ 2 (tidal w i j) := fun i j => by
    unfold tidal; split_ifs <;> fun_prop
  have dd : ∀ k l i j, d2 k l (tidal w i j) 0 = if (i = 0 ∧ j = 0) ∧ k = 1 ∧ l = 1 then 2 else 0 := fun k l i j => by
    have f : fderiv ℝ (tidal w i j) = fun y => (if i = 0 ∧ j = 0 then 2 * y 1 else 0) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 := funext fun y => (s i j y).fderiv
    by_cases e : i = 0 ∧ j = 0
    · have p := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
        (x := (0 : Smooth))).const_mul 2).smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)
      have f' : fderiv ℝ (tidal w i j) = fun y => (2 * (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) y) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 := by rw [f]; simp [e]
      rw [d2, f', p.fderiv]
      fin_cases k <;> fin_cases l <;> simp [e]
    · rw [d2, f]; simp [e]
  rw [einstein_falling w hw _ c2 (fun i j => by funext y; simp only [tidal, FullGravity.flat, and_comm, eq_comm (a := i)]; by_cases e : j = i <;> simp [e]) 0 fall]
  simp only [smoothBend, dd, Fin.sum_univ_four]
  simp; ring
end SmoothLimit

/-! ## §102 Towards stationary action

Stationary action is assumed in §98 and §100. This section takes two steps towards it from a simpler rule, Feynman's:
every history counts, and each carries an arrow that turns with its action.

* Add up Regge's equation with matter over all lengths of one strut, each history with its arrow. The sum is exactly ħ
  times a sum over the slope of the weight φ: `gravity_over_histories`.
* Where the action is never stationary, the whole sum is at most ħ times a fixed number: `others_cancel`.

What is not proved. That only histories near a stationary action survive when ħ is small: this also needs them to add up
to more than order ħ, which is the standard conclusion. The sums are not divided by the total weight, so they are not yet
averages. That nature adds up histories is assumed, and G is not predicted. -/

namespace Histories
open MeasureTheory

/-- The weight of a history with action s: a turning arrow of length one. -/
noncomputable def arrow (ħ s : ℝ) : ℂ := Complex.exp ((s / ħ : ℝ) * Complex.I)

theorem arrow_norm (ħ s : ℝ) : ‖arrow ħ s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem arrow_moves (ħ : ℝ) (A : ℝ → ℝ) (A' t : ℝ) (h : HasDerivAt A A' t) :
    HasDerivAt (fun t => arrow ħ (A t)) (arrow ħ (A t) * ((A' / ħ : ℝ) * Complex.I)) t :=
  ((h.div_const ħ).ofReal_comp.mul_const Complex.I).cexp

/-- The sum over histories, when the slope of the action is known wherever the weight φ is not zero. -/
theorem histories_core (ħ : ℝ) (hħ : ħ ≠ 0) (A L φ φ' : ℝ → ℝ)
    (d : ∀ t, HasDerivAt (fun t => (φ t : ℂ) * arrow ħ (A t))
      ((φ' t : ℂ) * arrow ħ (A t) + (Complex.I / ħ) * (((φ t * L t : ℝ) : ℂ) * arrow ħ (A t))) t)
    (i0 : Integrable fun t => (φ t : ℂ) * arrow ħ (A t)) (i1 : Integrable fun t => (φ' t : ℂ) * arrow ħ (A t))
    (i2 : Integrable fun t => ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t)) :
    ∫ t, ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t) = Complex.I * ħ * ∫ t, (φ' t : ℂ) * arrow ħ (A t) := by
  have k := integral_eq_zero_of_hasDerivAt_of_integrable d (i1.add (i2.const_mul _)) i0
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at k
  have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have e : (Complex.I * ħ) * ((Complex.I / ħ) * ∫ t, ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t))
      = -∫ t, ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t) := by
    field_simp; rw [Complex.I_sq]; ring
  rw [eq_neg_of_add_eq_zero_right k] at e
  linear_combination e

theorem arrow_integrable (ħ : ℝ) (A φ : ℝ → ℝ) (hA : Continuous A) (hφ : Integrable φ) :
    Integrable fun t => (φ t : ℂ) * arrow ħ (A t) := by
  have c : Continuous fun t => arrow ħ (A t) := by unfold arrow; fun_prop
  refine hφ.norm.mono' (hφ.ofReal.aestronglyMeasurable.mul c.aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [norm_mul, arrow_norm, mul_one, Complex.norm_real]

/-- **Where no action is stationary, histories nearly cancel.** Where the slope L of the action is never zero, all the arrows
    together are no longer than ħ times a fixed number. So when ħ is small, they add up to little. -/
theorem others_cancel (ħ : ℝ) (hħ : 0 < ħ) (A L φ ψ' : ℝ → ℝ) (hA : ∀ t, HasDerivAt A (L t) t)
    (slope : ∀ t, L t ≠ 0) (hψ : ∀ t, HasDerivAt (fun t => φ t / L t) (ψ' t) t)
    (i0 : Integrable φ) (i1 : Integrable fun t => φ t / L t) (i2 : Integrable ψ') :
    ‖∫ t, (φ t : ℂ) * arrow ħ (A t)‖ ≤ ħ * ∫ t, |ψ' t| := by
  have cA : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have back : ∀ t, φ t / L t * L t = φ t := fun t => div_mul_cancel₀ _ (slope t)
  have k := histories_core ħ hħ.ne' A L (fun t => φ t / L t) ψ' (fun t => by
      refine ((hψ t).ofReal_comp.mul (arrow_moves ħ A _ t (hA t))).congr_deriv ?_
      push_cast; ring) (arrow_integrable ħ A _ cA i1) (arrow_integrable ħ A _ cA i2)
      (by simp only [back]; exact arrow_integrable ħ A φ cA i0)
  simp only [back] at k
  rw [k, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hħ.le]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) hħ.le
  exact integral_congr_ae (.of_forall fun t => by simp [arrow_norm])

/-- **The law of gravity, summed over histories.** On any truss, add up every length t of a strut k, each history
    with its arrow. Regge's equation with matter, summed like this, is then ħ times a sum over the slope
    of the weight φ. No stationary action is assumed. φ says which lengths are counted, all of them real geometries. -/
theorem gravity_over_histories {Ed H : Type*} [Fintype Ed] [Fintype H] [DecidableEq Ed] (R : Regge4 Ed H)
    (ℓ : Ed → ℝ) (k : Ed) (G ħ : ℝ) (hħ : ħ ≠ 0) (Sm : (Ed → ℝ) → ℝ) (T φ φ' : ℝ → ℝ)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (real : ∀ t ∈ tsupport φ, Function.update ℓ k t ∈ R.admissible)
    (push : ∀ t ∈ tsupport φ, HasDerivAt (fun t => Sm (Function.update ℓ k t)) (T t) t) :
    let A := fun t => R.action (Function.update ℓ k t) / (8 * π * G) + Sm (Function.update ℓ k t)
    let L := fun t => (∑ h, R.dArea h k (Function.update ℓ k t) * R.δ h (Function.update ℓ k t)) / (8 * π * G) + T t
    (Integrable fun t => (φ t : ℂ) * arrow ħ (A t)) → (Integrable fun t => (φ' t : ℂ) * arrow ħ (A t)) →
    (Integrable fun t => ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t)) →
    ∫ t, ((φ t * L t : ℝ) : ℂ) * arrow ħ (A t) = Complex.I * ħ * ∫ t, (φ' t : ℂ) * arrow ħ (A t) := by
  intro A L i0 i1 i2
  refine histories_core ħ hħ A L φ φ' (fun t => ?_) i0 i1 i2
  by_cases s : t ∈ tsupport φ
  · have e := regge_eom R (Function.update ℓ k t) (real t s) k
    simp only [Function.update_idem, Function.update_self] at e
    have e' : HasDerivAt (fun r => R.action (Function.update ℓ k r))
        (∑ h, R.dArea h k (Function.update ℓ k t) * R.δ h (Function.update ℓ k t)) t := by
      have q := HasDerivAt.comp_sub_const (x := t) (a := t) (by simpa using e)
      simpa using q
    have hA : HasDerivAt A (L t) t := (e'.div_const _).add (push t s)
    refine ((hφ t).ofReal_comp.mul (arrow_moves ħ A _ t hA)).congr_deriv ?_
    push_cast; ring
  · have z : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp s
    have z0 : φ t = 0 := z.self_of_nhds
    have z1 : φ' t = 0 := (hφ t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq z)
    have f0 : (fun t => (φ t : ℂ) * arrow ħ (A t)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [z] with r hr
      simp [show φ r = 0 from hr]
    simpa [z0, z1] using (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq f0

/-- **What dropping two things together measures.** If bodies 1 and 2 feel gravity with strengths 1 + ε₁ and 1 + ε₂,
    the difference in their fall gives the difference in their coupling, exactly. -/
theorem falling_measures_coupling (g ε₁ ε₂ : ℝ) (hg : g ≠ 0) (h1 : -1 < ε₁) (h2 : -1 < ε₂) :
    ε₁ - ε₂ = 2 * (g * (1 + ε₁) - g * (1 + ε₂)) / (g * (1 + ε₁) + g * (1 + ε₂)) * (1 + (ε₁ + ε₂) / 2) := by
  have s : 1 + ε₁ + (1 + ε₂) ≠ 0 := by linarith
  rw [← mul_add, ← mul_sub, mul_left_comm, mul_div_mul_left _ _ hg, div_mul_eq_mul_div, eq_div_iff s]
  ring
end Histories

/-! ## §103 Light, air and cosmic rays

Very energetic light hitting the air turns into pairs of matter. On a truss light lags, so that gets harder: `pair_cost`.
With Planck-length struts it starts near 2 × 10¹⁷ eV: `pair_energy`. Big showers from cosmic rays pass that, so they can test
it; `docs/cosmic-ray-test.md` does.

What is not proved. `fastEnergy` keeps only the leading part of the lag and assumes that all matter lags like light. How much
rarer pairs become, and what a telescope then sees, comes from published work, not from here. -/

namespace HeavyPairs

/-- Energy of a fast particle of mass m and momentum q on a truss, to leading order: the truss takes away χq³/(24E_P²),
    for matter and light alike (§66, §68). -/
noncomputable def fastEnergy (m EP χ q : ℝ) : ℝ := q + m ^ 2 / (2 * q) - χ * q ^ 3 / (24 * EP ^ 2)

/-- **Light finds it harder to make matter.** When light of momentum k makes a pair that shares it as z and 1 − z, the
    energy missing is that of ordinary physics with m² replaced by m² + χk⁴z²(1−z)²/(4E_P²). The air has to supply it. -/
theorem pair_cost (m EP χ k z : ℝ) (hk : 0 < k) (hP : 0 < EP) (h0 : 0 < z) (h1 : z < 1) :
    fastEnergy m EP χ (z * k) + fastEnergy m EP χ ((1 - z) * k) - fastEnergy 0 EP χ k
      = (m ^ 2 + χ * k ^ 4 * (z * (1 - z)) ^ 2 / (4 * EP ^ 2)) / (2 * k * (z * (1 - z))) := by
  have : 1 - z ≠ 0 := by linarith
  unfold fastEnergy
  field_simp
  ring

/-- Here matter lags as well as light, and that hides part of the cost: at most ¾ of light's own lag is left. So a limit
    found by letting light lag alone has to be weakened before it is used on a truss. -/
theorem matter_lag_helps (χ k z : ℝ) (hχ : 0 ≤ χ) (hk : 0 < k) :
    χ * k ^ 3 * (1 - z ^ 3 - (1 - z) ^ 3) / 24 ≤ 3 / 4 * (χ * k ^ 3 / 24) := by
  have : 1 - z ^ 3 - (1 - z) ^ 3 ≤ 3 / 4 := by nlinarith [sq_nonneg (2 * z - 1)]
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ χ * k ^ 3 by positivity)
  linarith

/-- The cost of an evenly shared pair doubles where χk⁴ = 64m²E_P². -/
theorem pair_cost_doubles (m EP χ k : ℝ) (hP : 0 < EP) :
    m ^ 2 + χ * k ^ 4 * (1 / 2 * (1 - 1 / 2)) ^ 2 / (4 * EP ^ 2) = 2 * m ^ 2 ↔ χ * k ^ 4 = 64 * m ^ 2 * EP ^ 2 := by
  constructor <;> intro h
  · field_simp at h; linarith
  · rw [h]; field_simp; ring

/-- **Where to look.** With struts a Planck length long and χ = 1, that happens for light of 2.2 × 10¹⁷ eV: less than a
    tenth of the energy at which pions change (§66). -/
theorem pair_energy (k : ℝ) (hk : 0 < k) (h : k ^ 4 = 64 * (5.10999e5) ^ 2 * (1.22089e28) ^ 2) :
    2.2e17 < k ∧ k < 2.3e17 := by
  constructor
  · refine lt_of_pow_lt_pow_left₀ 4 hk.le ?_
    rw [h]; norm_num
  · refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [h]; norm_num

/-- **What a limit says about strut length.** Write light's lag as E² = k² − k⁴/M². For struts of s Planck lengths,
    M² = 12E_P²/(χs²). If M is at least M₀, struts are no longer than √12·E_P/(M₀√χ) Planck lengths. -/
theorem limit_bounds_struts (EP χ s M M₀ : ℝ) (hP : 0 < EP) (hχ : 0 < χ) (hs : 0 < s) (h0 : 0 < M₀)
    (hM : M ^ 2 = 12 * EP ^ 2 / (χ * s ^ 2)) (limit : M₀ ≤ M) : s ≤ √12 * EP / (M₀ * √χ) := by
  have a : M₀ ^ 2 ≤ 12 * EP ^ 2 / (χ * s ^ 2) := hM ▸ pow_le_pow_left₀ h0.le limit 2
  rw [le_div_iff₀ (by positivity)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [le_div_iff₀ (by positivity)] at a
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hχ.le, Real.sq_sqrt (by norm_num)]
  linarith
end HeavyPairs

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
#print axioms HeavyPairs.pair_cost
#print axioms HeavyPairs.matter_lag_helps
#print axioms HeavyPairs.pair_cost_doubles
#print axioms HeavyPairs.pair_energy
#print axioms HeavyPairs.limit_bounds_struts

end QTS

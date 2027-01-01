# Quantum Truss Spacetime (QTS)

[![Lean](https://github.com/wwwourstudio/QuantumTrussSpacetime/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/wwwourstudio/QuantumTrussSpacetime/actions/workflows/lean.yml)

QTS explores one idea: space as a truss, a network of struts joined at nodes. This repository works out what follows from that idea in [Lean 4](https://lean-lang.org) with [Mathlib](https://github.com/leanprover-community/mathlib4), so every step of the mathematics is checked by computer.

**What the proofs show, and what they don't.** Lean checks that each conclusion follows from its stated assumptions. It does not check that the assumptions describe nature. Many sections are known physics, restated and proved; others apply the truss idea and reach conclusions that observation can test. QTS is not an established theory, and this work has not been peer reviewed.

## Where to start

| If you want | Go to |
|---|---|
| The testable predictions, in four pages | [`paper/truss-dispersion.pdf`](paper/truss-dispersion.pdf) |
| Everything in one Lean file | [`QTS.lean`](QTS.lean) |
| The same material as a library, one module per topic | [`QTSLib/`](QTSLib/README.md) |
| Every physical assumption in one place | [`Assumptions.lean`](QTSLib/QTS/Assumptions/Assumptions.lean) |

## Results on the truss

Names in code font are theorems in `QTS.lean`. Search for the name to find the exact statement.

**Cosmic rays (§59, §60; the subject of the paper)**
- If all particles, matter included, follow the truss wave rule, no single particle can radiate light or gravitational waves by outrunning them: `no_radiation`.
- Massless Wilson fermions match that rule along an axis exactly when r² = 1, and miss it off axis: `wilson_matches_iff`, `wilson_mismatch`.
- A proton modelled as three equal quarks keeps at least a third of its momentum in one piece, however it breaks up: `leading_fragment`, `proton_survives`.
- In the same model, with Planck-length struts, sharing momentum equally becomes unstable near 8.3 × 10¹⁸ eV: `proton_remodelling`. Above that energy, pion production on the microwave background is shut: `pion_production_shut`.

**Gravity and galaxies (§9b, §49, §56)**
- If gravity on the truss obeys the lattice form of Poisson's equation, the pull through any closed boundary is set by the mass inside: `gauss_law`. When that pull spreads evenly over a sphere, the inverse-square law follows: `inverse_square`.
- Struts with a linear response cannot give the observed link between a galaxy's mass and its rotation speed: `linear_truss_not_tully_fisher`.

**Programs that run (§61–§64)**

These definitions can be executed, and each is proved to do what it claims. `#guard` lines run them every time the file is checked.
- Under any rule where nodes respond only to their neighbours, news travels at most one strut per tick: `speed_limit`. The wave rule can be run backwards to recover its past: `history_recovered`.
- Heat leaking along struts raises entropy on any truss and never returns to an unequal state: `second_law`, `no_return`. The leak rule is assumed; it does not follow from the wave rule.
- If nodes leak flux, forces fall off exponentially with distance: `short_range`. The solver for such fields has a proved error bound: `relax_error`.
- A checker decides whether a network has time loops and dates its events: `loopFree_iff`, `age_lt`.

**Why three dimensions (§65)**
- If pull spreads evenly through d dimensions, stable orbits and escape are both possible only when d = 3: `only_three`.

**Other applications**
- The Casimir energy of a truss, summed exactly: `casimir_eq` (§57).
- A cut between two regions carries no entropy exactly when no strut crosses it: `cut_zero_iff` (§53).
- Quantum evolution of a truss conserves probability and energy: `probability_conserved`, `energy_conserved` (§44).

The sections also cover relativity, black holes, cosmology, lattice matter and gauge fields, stars, orbits, space debris, space travel and the search for life. The comment at the top of `QTS.lean` lists all of them.

## Open problems

These count against the idea as it stands, or are not yet settled.

- **Smooth time or ticks.** The cosmic-ray results assume time runs smoothly. If time advances in ticks, the lag of light changes size and depends on direction. In three dimensions it can vanish along the body diagonal (`diagonal_no_lag`) but never along a strut (`axis_lag`). The energies in §59, §60 and the paper have not been reworked for ticks.
- **Planck-length struts may already be excluded.** That is so if the drop in cosmic rays near 5 × 10¹⁹ eV comes from protons losing energy to the microwave background. If the particles are mostly heavier nuclei, the question stays open.
- **Low-energy effects.** A preferred frame at the Planck scale generally causes effects at everyday energies far larger than observed, unless parameters are finely tuned ([Collins et al. 2004](https://arxiv.org/abs/gr-qc/0403053)). QTS has no answer to this yet.
- **Dark matter.** QTS does not replace it. The extension tried in §56 gives the right galaxy law but adds a pull inside the solar system (`debye_solar_excess`) that conflicts with measurements there.
- **Matter on the truss.** The fermions that fit the wave rule in every direction (`half_step_dirac`) come with extra species that are not dealt with.

## Checking the proofs

**In a browser.** Paste the whole of `QTS.lean` into the [Lean web editor](https://live.lean-lang.org). If it hangs, delete the `#print axioms` lines at the end. `import QTS` does not work there, because the editor has no copy of this library.

**On your computer.** Install [elan](https://github.com/leanprover/elan), then:

```bash
cd QTSLib
lake exe cache get
lake build
```

To check the single file against the same Mathlib, run this from `QTSLib` afterwards:

```bash
lake env lean ../QTS.lean
```

The library is pinned to Lean 4.37.0-rc2 and a fixed Mathlib version. Sections up to §60 of `QTS.lean` have also been checked with Lean 4.38.0-rc2.

**Axioms.** There is no `sorry` and no added `axiom`. All 458 theorems in `QTS.lean` depend only on Lean's standard three: `propext`, `Classical.choice` and `Quot.sound`. The file prints this for 382 of them. GitHub rebuilds the library and checks the axioms of every theorem on each change. One classical result, Schläfli's identity in higher dimensions, is not yet in Mathlib, so it is an explicit assumption of `ReggeModel`; the two-dimensional case is proved (`schlafli_2d`).

## Feedback

Corrections, references and counterexamples are welcome. Please [open an issue](https://github.com/wwwourstudio/QuantumTrussSpacetime/issues) and name the theorem or section.

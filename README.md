# Quantum Truss Spacetime (QTS)

[![Lean](https://github.com/wwwourstudio/QuantumTrussSpacetime/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/wwwourstudio/QuantumTrussSpacetime/actions/workflows/lean.yml)

QTS explores one idea: space as a truss, a network of struts joined at nodes. This repository works out what follows from that idea in [Lean 4](https://lean-lang.org) with [Mathlib](https://github.com/leanprover-community/mathlib4), so every step of the mathematics is checked by computer.

**What the proofs show, and what they don't.** Lean checks that each conclusion follows from its stated assumptions. It does not check that the assumptions describe nature. Many sections are known physics, restated and proved; others apply the truss idea and reach conclusions that observation can test. QTS is not an established theory, and this work has not been peer reviewed.

## Where to start

| If you want | Go to |
|---|---|
| The testable predictions and what measurements say, in six pages | [`paper/truss-dispersion.pdf`](paper/truss-dispersion.pdf) |
| Everything in one Lean file | [`QTS.lean`](QTS.lean) |
| The same material as a library, one module per topic | [`QTSLib/`](QTSLib/README.md) |
| What the hardest questions rest on, as dependency graphs | [`docs/dependency-graphs.md`](docs/dependency-graphs.md) |
| Every physical assumption in one place | [`Assumptions.lean`](QTSLib/QTS/Assumptions/Assumptions.lean) |

## Results on the truss

Names in code font are theorems in `QTS.lean`. Search for the name to find the exact statement.

**Cosmic rays (§59, §60, §66; the subject of the paper)**
- If all particles, matter included, follow the truss wave rule, no single particle can radiate light or gravitational waves by outrunning them. This holds whether time runs smoothly or in ticks, in every direction: `no_radiation`, `no_radiation_ticks`.
- Massless Wilson fermions match that rule along an axis exactly when r² = 1, and miss it off axis: `wilson_matches_iff`, `wilson_mismatch`.
- A proton modelled as three equal quarks keeps at least a third of its momentum in one piece, however it breaks up: `leading_fragment`, `leading_fragment_ticks`, `proton_survives`.
- In the same model, with Planck-length struts, sharing momentum equally becomes unstable near 8.3 × 10¹⁸ eV: `proton_remodelling`. Above that energy, pion production on the microwave background is shut: `pion_production_shut`.
- Ticks raise that energy a little, to about 1.2 × 10¹⁹ eV on average over the sky, and leave pion production shut except within a few degrees of eight directions, the body diagonals of the lattice: `remodelling_ticks`, `pion_shut_ticks`, `near_diagonal`.
- A nucleus of A nucleons is remodelled only at A times the proton's energy, so heavy cosmic rays behave normally: `remodelling_nucleus`.
- Above 2.6 × 10¹⁸ eV or a little more, a neutral pion can no longer split into two equal photons: `pion_no_equal_split`. Air showers could test this.

**One principle behind the field rules (§67)**
- Give each strut a quadratic energy. Least energy is then Poisson's law, `poisson_from_energy`, so Gauss's law needs no separate assumption: `gauss_from_energy`. Stationary action over ticks is the wave rule: `stationary_iff_tick`.

**The hardest questions (§69–§71; see the [dependency graphs](docs/dependency-graphs.md))**
- *Does general relativity follow?* In weak fields, yes, under four assumptions: small changes of strut lengths form a tensor field, relabelling nodes changes nothing, the rule comes from an energy, and space and time directions share one speed. Then the rule must be Einstein's linear equation, up to one strength: `einstein_forced`. Newton's law solves it, `newton_from_einstein`, and light feels twice the pull, `light_feels_double`. The full theory is still open.
- *Can QTS predict the strength of gravity, particle masses or dark energy?* No. The present rules fit other values equally well: `no_formula_for_gravity`, `any_mass_ratio`, `vacuum_energy_unfelt`. Predicting them takes a new rule.
- *Is space really a truss?* No proof can say. Observation can rule out any given strut length, `lag_bounds_spacing`, but short enough struts pass any test, `short_struts_pass`.

**Supporting results (§68, §72–§76)**
- How much light lags, with a proved error bound: `energy_lag`. Another pattern of struts lags equally in every direction, `even_lag_iff`, but still lags: `even_still_lags`.
- A truss of definite states with local rules cannot reproduce the entanglement seen in experiments: `classical_truss_bell`.
- Matter built axis by axis on a cubic truss comes in at least eight species: `eight_species`.
- One uneven node reflects little of a long wave, `reflected_small`, and momentum is conserved exactly when all struts are equal, `momentum_iff_even`.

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

## What measurements say

No proof can show that space is a truss. The list in [`Assumptions.lean`](QTSLib/QTS/Assumptions/Assumptions.lean) separates what has been derived from what only observation can settle. Published measurements so far neither confirm nor exclude QTS with Planck-length struts.

| Measurement | Result | What it means for QTS |
|---|---|---|
| [Cosmic-ray composition, Pierre Auger 2025](https://arxiv.org/abs/2406.06315) | Mostly heavy nuclei from 50 to 100 EeV; protons losing energy to the microwave background do not cause the drop in flux | Compatible. Removes the proton test that would have excluded Planck-length struts |
| [Cosmogenic neutrinos, IceCube 2025](https://arxiv.org/abs/2502.01963) | At most about 70% protons above 30 EeV, if sources evolve like star formation | Compatible |
| [Cosmic-ray spectrum read as all protons, Maccione et al. 2009](https://arxiv.org/abs/0902.1756) | Lag coefficient below about 10⁻³ | Would exclude Planck-length struts, if the particles were protons |
| [Muons in air showers, Pierre Auger 2026](https://arxiv.org/abs/2602.14720) | No first-order slowing of pions | QTS predicts a second-order effect, which this analysis leaves to future work |
| [Photon arrival times, LHAASO 2024](https://arxiv.org/abs/2402.06009) | No energy-dependent delay | Compatible; the energy scale reached is about 6 × 10⁷ times too low to see the effect |
| [Speed of light in different directions, Nagel et al. 2015](https://arxiv.org/abs/1412.6954) | Same to about 10⁻¹⁸ | Compatible; QTS predicts about 10⁻⁵⁷ for visible light |
| [Gravitational waves against light, GW170817](https://arxiv.org/abs/1710.05834) | Same speed to about 10⁻¹⁵ | Compatible |

## Open problems

These count against the idea as it stands, or are not yet settled.

- **Planck-length struts are not yet tested.** See the measurements below. The test needs protons above 5 × 10¹⁹ eV, and most cosmic rays there are heavier nuclei.
- **Full general relativity.** Only the weak-field equations are derived (§69). Gravity acting as its own source on a truss, and a smooth limit, are open.
- **Off-axis protons.** The lag of light is proved in every direction (`energy_lag`), but the proton energies off the axis still use its leading term. The proton model itself is rough.
- **Low-energy effects.** A preferred frame at the Planck scale generally causes effects at everyday energies far larger than observed, unless parameters are finely tuned ([Collins et al. 2004](https://arxiv.org/abs/gr-qc/0403053)). §76 shows why in a simple model: zero-point jitter does not shrink with the struts (`jitter_any_spacing`), so matter and light would need closely matched couplings (`tuning`). QTS has no reason for that yet.
- **Dark matter.** QTS does not replace it. The extension tried in §56 gives the right galaxy law but adds a pull inside the solar system (`debye_solar_excess`) that conflicts with measurements there.
- **Matter on the truss.** The fermions that fit the wave rule in every direction (`half_step_dirac`) come with extra species that are not dealt with. For rules built axis by axis, extra species are unavoidable (`eight_species`).

## Checking the proofs

**In a browser.** Paste the whole of `QTS.lean` into the [Lean web editor](https://live.lean-lang.org). Use the file in this folder, not one from `QTSLib/`, and allow several minutes. If it hangs, delete the `#print axioms` lines at the end. `import QTS` does not work there, because the editor has no copy of this library (the error is `unknown module prefix 'QTS'`).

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

The library is pinned to Lean 4.37.0-rc2 and a fixed Mathlib version. `QTS.lean` has also been checked with Lean 4.38.0-rc2, the version the web editor uses.

**Axioms.** There is no `sorry` and no added `axiom`. All 530 theorems in `QTS.lean` depend only on Lean's standard three: `propext`, `Classical.choice` and `Quot.sound`. The file prints this for 454 of them. GitHub rebuilds the library and checks the axioms of every theorem on each change. One classical result, Schläfli's identity in higher dimensions, is not yet in Mathlib, so it is an explicit assumption of `ReggeModel`; the two-dimensional case is proved (`schlafli_2d`).

## Feedback

Corrections, references and counterexamples are welcome. Please [open an issue](https://github.com/wwwourstudio/QuantumTrussSpacetime/issues) and name the theorem or section.

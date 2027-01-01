# Quantum Truss Spacetime (QTS)

[![Lean](https://github.com/wwwourstudio/QuantumTrussSpacetime/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/wwwourstudio/QuantumTrussSpacetime/actions/workflows/lean.yml)

**The idea.** Space is a truss: nodes joined by struts, braced by diagonals into triangles, like a crystal. Time moves in ticks. A member that covers as much time as distance stands at 45° and carries light.

This repository works out what follows, in [Lean 4](https://lean-lang.org) with [Mathlib](https://github.com/leanprover-community/mathlib4), so a computer checks every step of the mathematics.

**What the proofs show, and what they don't.** Lean checks that each conclusion follows from its stated assumptions. It cannot check that the assumptions describe nature. QTS is not an established theory, and this work has not been peer reviewed.

## Where to start

| If you want | Go to |
|---|---|
| The best findings, and what was known before | [`docs/nuggets.md`](docs/nuggets.md) |
| What is known about negative energy, and what we added | [`docs/negative-energy.md`](docs/negative-energy.md) |
| What time is on a truss, taken apart and proved | [`docs/time.md`](docs/time.md) |
| Time travel, and what minds and memory must obey | [`docs/time-travel.md`](docs/time-travel.md) |
| Everything about stars, audited | [`docs/stars.md`](docs/stars.md) |
| The argument as pictures, from the bottom up | [`docs/dependency-graphs.md`](docs/dependency-graphs.md) |
| The testable predictions and what measurements say | [`paper/truss-dispersion.pdf`](paper/truss-dispersion.pdf) |
| Everything in one Lean file | [`QTS.lean`](QTS.lean) |
| The same as a library, one module per topic | [`QTSLib/`](QTSLib/README.md) |
| The website, with the findings in simple English | [`site/`](site/README.md) |
| Every physical assumption in one place | [`Assumptions.lean`](QTSLib/QTS/Assumptions/Assumptions.lean) |

## From struts to gravity

Each step is a theorem. Names in code font can be searched in `QTS.lean`.

| Step | Put in | What follows | Theorem |
|---|---|---|---|
| 1 | Diagonals split every cell into triangles, and each cell is flat inside | Strut lengths and a symmetric tensor are the same information. Without diagonals this fails. | `lengths_fix_tensor`, `unbraced_shears` (§77) |
| 2 | Energy is stored only where members do not fit | Moving the nodes changes nothing physical | `blind_iff_misfit` (§78) |
| 3 | A slow closed cycle gives no free work | There is an energy | `no_free_work_iff`, `energy_exists` (§79) |
| 4 | Steps 1–3, for long waves, with every direction left free | Gravity has one geometry, shared by everything it does | `one_geometry` (§80) |
| 5 | Gravity and light share the same 45° members | That geometry is light's. Gravity obeys Einstein's linear equations and moves at the speed of light. | `light_fixes_gravity` (§82) |
| 6 | The measured strength of gravity | Newton's law, and light bent twice as much as Newton's gravity alone would bend it | `newton_from_einstein`, `light_feels_double` (§69) |

Step 5 makes a prediction: gravity and light travel equally fast. The neutron-star merger [GW170817](https://arxiv.org/abs/1710.05834) confirms it to about 10⁻¹⁵. General relativity predicts the same, so this supports QTS without singling it out.

These are the equations of weak gravity. The full, nonlinear equations follow on the truss too, in the form Regge gave them ([§98](#full-gravity-98)). That these become Einstein's when the struts are short is not proved here. Others have recovered its graviton from a lattice cut into triangles in the same way ([review](https://arxiv.org/abs/0901.0964)), and conclude that triangulated space converges to Einstein's theory ([Brewin and Gentle 2001](https://arxiv.org/abs/gr-qc/0006017)).

## Light and the 45° members

- Handing a pattern on unchanged along 45° members is the same as the massless wave rule: `light_from_diagonals`. The pattern keeps its shape for ever, `light_keeps_shape`, and a mass spoils it, `mass_breaks_light`.
- Light is made where a source pushes on the struts. It then runs out along the 45° members, and contributions add up: `light_made_by_source`, `light_is_sum_of_sources`. These results are for one line of struts (§82).
- In three dimensions, light on a cubic truss lags very slightly, by an amount proved with an error bound: `energy_lag` (§68).
- With the right diagonals the lag is the same in every direction, but it does not vanish: `even_lag_iff`, `even_still_lags` (§73).

**Related research.** Nothing we found shows that a 45° angle by itself creates light. 45° is the slope of light when time and distance are measured in matching units. Published work does support the picture around it:

- General relativity has been built from triangles joined entirely by light-like struts ([null-strut calculus, 1990](https://www.osti.gov/biblio/6734384)).
- A lattice with light-like faces carries massless particles of spin ½ without extra species ([Foster and Jacobson 2016](https://arxiv.org/abs/1610.01142)).
- Maxwell's equations can emerge from a discrete rule at long wavelengths, with a slight lag in empty space ([Bisio, D'Ariano and Perinotti 2014](https://arxiv.org/abs/1407.6928)).
- Light can emerge from a lattice of quantum spins ([Levin and Wen 2004](https://arxiv.org/abs/cond-mat/0407140)).

**Matter makes gravity (§85).** Any wave on the truss, with or without mass, carries energy and momentum that are conserved exactly, ticks and struts included: `matter_conserved`. Gravity on the truss can only answer to a source like that: `only_conserved_sources`. For matter at rest, the energy is what pulls, and Newton's law follows: `energy_attracts`. This is weak gravity: the strength is not predicted, and the stresses inside matter are not solved for.

**Matter falls (§86).** Matter that runs its wave rule on stretched struts is pushed by the slope of gravity, exactly, node by node: `gravity_pushes`. A wide packet at rest then falls: `rest_matter_falls`. Its mass drops out, except for a correction of λM/4, where M is the squared mass in truss units. So QTS says heavier elementary waves fall very slightly faster: by less than 1 part in 10³⁸ for a proton's mass, if the struts are a Planck length long. That is far too small to measure. Light crossing the slope falls twice as much: `light_falls_double`. That packets follow the ray rule is assumed.

**Coupled sources (§97).** When matter is pushed by something besides its free wave rule, its energy and momentum no longer balance alone. Any correction to the source must cancel the difference exactly: `residual_identity`, `correction_required`. Whether such a correction exists is open.

### Full gravity (§98)

Gravity far from weak, on a truss built from four-dimensional blocks.

- **The missing brick.** Schläfli's identity says that when struts change, the changes in angle cancel. QTS used to assume it in four dimensions. It is now proved for every truss: `schlafli_truss`.
- **The full law.** With it, stationary action gives the nonlinear equations of gravity, in Regge's form, for any truss and any matter: `full_gravity`. Such trusses always exist: `every_truss_exists`.
- **Light decides.** Check gravity's weak law along nine struts of light, and all of it follows, except one constant, the same everywhere: `nine_light_struts`, `einstein_from_light`. Eight struts are never enough: `eight_are_not_enough`. [Jacobson 1995](https://arxiv.org/abs/gr-qc/9504004) took a similar step in smooth spacetime.
- **Naked singularities, kept finite.** All the curvature of a truss sits at the tips of cones, one on each triangle, with no horizon around them. Every tip is finite: `tip_is_finite`.

**What this does not show.** The blocks have ordinary angles, without the minus sign of time. Regge's equations are the truss version of Einstein's. Their curvature is known to match smooth curvature when struts are short ([Cheeger, Müller and Schrader 1984](https://projecteuclid.org/euclid.cmp/1103940867)), but that step is not in Lean. G and Λ are not predicted. Only measurement can show that nature obeys these equations.

**The hidden symmetry (§91).** The most serious objection to QTS is that a lattice should pick out a frame of rest, and nature shows none. This locates the problem:

- The nodes, one tick per strut length of light travel, look exactly the same to a family of moving observers, at speeds as near to light as you like: `boost_bijective`, `boost_interval`, `no_fastest_boost`.
- A pattern with finitely many struts at each node cannot, if any strut has an extent in time: `struts_pick_a_frame`. Nor can any rule with finitely many terms: `finite_rule_picks_a_frame`.
- Infinitely many struts do not help if they fade with distance. Whenever the weights can be added up, the struts pick a frame too: `fading_rule_picks_a_frame`, `symmetric_rule_diverges` (§92).

So the preferred frame comes from the struts, not the nodes, and no linear rule with fixed weights that can be added up escapes it. An answer needs a different kind of rule, or a reason why the frame does not show. Whole-number boosts go back to [Schild 1949](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/discrete-spacetime-and-integral-lorentztransformations/27EE727F21012449B8A3B095B900CC72).

**Time (§94).** Time does several jobs, and each is proved on its own. [Read more](docs/time.md).

- A clock counts changes of direction. Build a path from 45° steps, and the time a clock shows comes only from pairs of steps that point different ways: `time_is_turning`. Light never turns, so it does not age: `no_turn_no_time`.
- Moving clocks run slow, the straight path is the longest in time, and a traveller comes back younger: `moving_clock_slow`, `twins`, `traveller_younger`.
- All observers agree that one event comes before another exactly when light steps lead from one to the other. "Now" is not shared: `before_iff_light_steps`, `same_time_for_someone`.
- A finite truss with no loops in time has a first moment: `first_moment`.
- Time can have a lasting direction on a finite truss only if something is forgotten: `returns_iff_remembers`, `arrow_needs_forgetting`.

**Time travel (§95).** Travel to the future is open. Travel to the past runs into trouble. [Read more](docs/time-travel.md).

- Any signal faster than light *for every observer* lets an answer arrive before its question: `any_faster_than_light_breaks_time`. If all observers share one count of ticks, it can't: `one_tick_count_no_loop`.
- A loop in time and a real choice don't go together: `free_choice_needs_no_loop`. Counted over all rules, a loop has exactly one history on average: `one_history_on_average`.
- Memory forbids loops, and two kinds of matter at rest whose beats don't match can't share one: `memory_breaks_loops`, `two_clocks_close_the_door`.
- A truss predicts that heavy clocks run slightly fast: `heavy_clock_gains`. For atoms the effect is far too small to see.

**Minds and memory (§96).** This doesn't explain consciousness. It proves what any mind made of parts must obey.

- A moment has width, because news from both ends must meet: `moment_has_width`.
- Whatever can always remember must also forget, and so lives in a time that runs one way: `remembering_forgets`, `memory_makes_an_arrow`.
- No mind holds a full picture of itself, and a forecast of your choice can be broken once you hear it: `no_complete_self_portrait`, `forecast_can_be_broken`.

**The price of negative energy (§93).** Negative energy exists on a truss (§57). This is what it costs:

- On a truss it has a floor. A gap holds at worst −πħ√s/16, however narrow: `gap_floor`. No node sinks below its vacuum by more than the vacuum's own share: `node_floor`.
- Someone pays. What one region lacks, the rest has in surplus: `debt_is_covered`.
- Energy can be drawn from one node only with news about the rest, and only so much: `kick_floor`, `news_price`, `no_news_no_gain`.
- A new strut never releases energy, but it gets cheaper as its two ends move together: `new_strut_costs`, `free_strut_iff`.
- A wormhole would need at least one node at the Planck floor for every Planck length of radius: `wormhole_bill`.

It stays far from cheap. The [negative energy audit](docs/negative-energy.md) covers what is known and how it connects.

**Gravity is a chance (§87–§89).** Let a walker hop at random along the struts. The pull of a mass, on a truss of any shape, follows the walker:

- The potential at a place is that at the mass times the chance that a walker from there finds the mass: `well_exists`.
- Depth of the well × strut weight at the mass × chance of never coming back = 4πGM: `well_depth`.
- A mass can be escaped exactly when a walker can get lost: `escape_iff_lost`.
- One corner of three-dimensional space is enough to let you escape, whatever else is attached: `corner_frees`. In flat space you never can: `flat_traps`.
- Masses at rest pull each other equally: `action_reaction`. Adding entanglement never deepens a well: `more_struts_shallower`.

The mathematics is classical for electrical networks (Pólya, Nash-Williams, Rayleigh, Foster). We found no earlier source that reads it as gravity; the [list of nuggets](docs/nuggets.md) says what was searched.

**Electric and magnetic fields (§84).** If each strut carries one number, the fields on the faces obey Maxwell's equations: `no_monopoles`, `gauge_invisible`, `charge_conserved`. In empty space each part of the field follows the wave rule of light: `light_is_maxwell`. This is standard lattice gauge theory, checked in Lean. Photons are not derived yet.

## Predictions for cosmic rays

This is the subject of the [paper](paper/truss-dispersion.pdf) (§59, §60, §66). It assumes that all particles follow the truss wave rule, and its energies are for Planck-length struts.

- No single particle can radiate light or gravitational waves by outrunning them: `no_radiation_ticks`.
- Protons rearrange inside near 10¹⁹ eV, in a simple three-quark model, and then stop losing energy to the microwave background: `remodelling_ticks`, `pion_shut_ticks`.
- Heavy nuclei behave normally up to much higher energies: `remodelling_nucleus`.
- Above about 2.6 × 10¹⁸ eV a neutral pion can no longer split into two equal photons: `pion_no_equal_split`. Air showers could test this.

## More results

- **One strut energy** gives both Poisson's law and the wave rule: `poisson_from_energy`, `stationary_iff_tick` (§67).
- **Entanglement.** A truss of definite states with local rules cannot reproduce what experiments see, so the truss must be quantum or have links that reach across: `classical_truss_bell`, `bell_escape` (§72).
- **Matter.** Built axis by axis on a cubic truss, it comes in at least eight species: `eight_species` (§74).
- **Momentum** on a ring of struts is conserved exactly when all struts are equal: `momentum_iff_even` (§75).
- **Three dimensions.** If pull spreads evenly, stable orbits and escape are both possible only in three: `only_three` (§65). Escape needs no even spreading: `corner_frees` (§89).
- **Stars.** The Sun is not a crystal, but the cores of old white dwarfs are: `sun_is_not_crystal`, `old_dwarf_is_crystal`. At the same density a perfect crystal fuses slowest: `crystal_fuses_least` (§90). This is ordinary physics and does not test QTS. See the [star audit](docs/stars.md).
- **Time.** News travels at most one strut per tick, `speed_limit`, and leaking heat never returns to an unequal state, `no_return` (§61, §62).
- **Galaxies.** Struts with a linear response cannot explain galaxy rotation: `linear_truss_not_tully_fisher` (§49).

The comment at the top of `QTS.lean` lists every section, including black holes, cosmology, quantum states, stars, space travel and the search for life.

## What measurements say

Published measurements so far neither confirm nor exclude QTS with Planck-length struts.

| Measurement | Result | What it means for QTS |
|---|---|---|
| [Gravitational waves against light, GW170817](https://arxiv.org/abs/1710.05834) | Same speed to about 10⁻¹⁵ | Agrees with step 5 above |
| [Cosmic-ray composition, Pierre Auger 2025](https://arxiv.org/abs/2406.06315) | Mostly heavy nuclei from 50 to 100 EeV; protons losing energy to the microwave background do not cause the drop in flux | Compatible. Removes the proton test that would have excluded Planck-length struts |
| [Cosmogenic neutrinos, IceCube 2025](https://arxiv.org/abs/2502.01963) | At most about 70% protons above 30 EeV, if sources evolve like star formation | Compatible |
| [Cosmic-ray spectrum read as all protons, Maccione et al. 2009](https://arxiv.org/abs/0902.1756) | Lag coefficient below about 10⁻³ | Would exclude Planck-length struts, if the particles were protons |
| [Muons in air showers, Pierre Auger 2026](https://arxiv.org/abs/2602.14720) | No first-order slowing of pions | QTS predicts a second-order effect, which this analysis leaves to future work |
| [Photon arrival times, LHAASO 2024](https://arxiv.org/abs/2402.06009) | No energy-dependent delay | Compatible; the energy scale reached is about 6 × 10⁷ times too low to see the effect |
| [Speed of light in different directions, Nagel et al. 2015](https://arxiv.org/abs/1412.6954) | Same to about 10⁻¹⁸ | Compatible; QTS predicts about 10⁻⁵⁸ for visible light |

## What is still open

The [audit](docs/audit.md) lists the missing mathematics, ordered by how much depends on it.

- **Is space a truss?** No proof can say. Observation can rule out any given strut length, `lag_bounds_spacing`, but short enough struts pass any test, `short_struts_pass` (§71).
- **Gravity's strength, particle masses, dark energy.** The present rules fit other values equally well, so they cannot predict them: `no_formula_for_gravity`, `any_mass_ratio`, `vacuum_energy_unfelt` (§70). That takes a new rule.
- **Full general relativity.** Only the weak-field equations are proved.
- **Everyday effects.** A preferred frame at the Planck scale generally causes effects far larger than observed, unless parameters are finely tuned ([Collins et al. 2004](https://arxiv.org/abs/gr-qc/0403053)). Shorter struts do not help in the simple model of §76: `jitter_any_spacing`. QTS has no answer yet.
- **Dark matter.** QTS does not replace it. The extension tried in §56 adds a pull inside the solar system that conflicts with measurements: `debye_solar_excess`.
- **Extra species of matter** on the truss are not dealt with (§74).
- **Off-axis protons.** Their energies use only the leading term of the lag, and the proton model is rough.

## Checking the proofs

**In a browser.** [Open `QTS.lean` in the Lean web editor](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/wwwourstudio/QuantumTrussSpacetime/main/QTS.lean). Nothing needs copying; allow several minutes. To paste it instead, copy the whole file, starting with its first line, `import Mathlib`. `unknown tactic` means that line is missing or the text was changed by accident. If it hangs, delete the `#print axioms` lines at the end. Files from `QTSLib/` do not work there: the editor has no copy of this library and reports `unknown module prefix 'QTS'`.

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

The library is pinned to Lean 4.37.0-rc2 and a fixed Mathlib version. `QTS.lean` has also been checked with Lean 4.38.0-rc2 and the Mathlib of 1 January 2027, without errors or warnings.

**Axioms.** There is no `sorry` and no added `axiom`. All 832 theorems in `QTS.lean` depend only on Lean's standard three: `propext`, `Classical.choice` and `Quot.sound`. The file prints this for 703 results. GitHub rebuilds the library, checks the axioms of every theorem and checks that the dependency graphs match the proofs on each change. One classical result, Schläfli's identity in higher dimensions, is not yet in Mathlib, so it is an explicit assumption of `Regge4`; the two-dimensional case is proved (`schlafli_2d`).

## Feedback

Corrections, references and counterexamples are welcome. Please [open an issue](https://github.com/wwwourstudio/QuantumTrussSpacetime/issues) and name the theorem or section.

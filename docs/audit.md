# What is missing from QTS: an audit

Carried out on 1 January 2027 over §1–§96. It has three parts: a mechanical check in Lean, gaps now filled, and gaps that remain.

## What was checked mechanically

- **Axioms.** Every theorem depends only on Lean's three standard axioms.
- **Examples.** A theorem about a structure is empty if nothing satisfies the structure. Lean listed every structure that carries assumptions, with the declarations that build one.
- **Names.** The README's theorem names and the graphs' theorem names all exist.

Lean cannot check whether an assumption is true of nature, or whether a definition deserves its name.

## Gaps filled in this audit

| Gap | Now |
|---|---|
| Blocks had no direction of time | Schläfli's identity and the full equations hold with time in every block, and such trusses exist: `full_gravity_in_time`, `sliced_truss_exists` (§100) |
| Nothing led from short struts to smooth spacetime | The truss rule becomes Einstein's full equations in a falling frame: `bend_settles`, `full_einstein` (§101) |
| Nothing led to stationary action | Still assumed. Steps towards it from Feynman's rule are proved: `gravity_over_histories`, `others_cancel` (§102), `many_average_law` (§108) |
| A falling frame at every point was a hypothesis | Proved: `falling_frame_exists`, `full_einstein_everywhere` (§104) |
| That flat spacetime has nothing missing round a triangle was taken from geometry | Proved: `flat_truss_has_no_curvature` (§105) |
| Friedmann's equations, the horizon and the orbit potentials were borrowed | They follow from Einstein's equations: `friedmann_iff_einstein`, `black_hole`, `orbitV_derived` (§107) |
| The doubling theorem covered only rules built axis by axis | Any smooth two-band rule in three dimensions: `two_band_no_go` (§109) |
| The general gravity rule (`TrussRule`, §80) had no example, so its theorems might have been empty | Every 4×4 geometry has a rule, and the geometry is unique: `every_geometry`, `geometry_unique` (§83) |
| Nothing showed that the 45° condition of §82 can be met | Einstein's rule meets it: `einstein_has_light_struts` (§83) |
| Throats and the collapse model had no example | `throat_exists`, `collapse_cap_reached` (§83) |
| The Regge–Newton bridge (§28, §43) was listed as an assumption about nature | It holds on every truss by choice of curvature, so it is a definition, not a result: `bridge_exists` (§83) |
| Escape (§48, §65) needed round shells | It holds for any shape with a corner of 3D space, and fails in flat space: `corner_frees`, `flat_traps` (§89) |
| Action and reaction were not proved | Proved for masses at rest, on any shape: `action_reaction` (§88) |
| Time was spread over six sections, with no account of what a clock counts or what "before" means | `time_is_turning`, `before_iff_light_steps`, `first_moment`, `returns_iff_remembers` (§94) |
| The text of `star_heats_as_it_radiates` (§54) was too broad | It now says that white dwarfs cool; see the [star audit](stars.md) |
| Matter did not feel gravity | On stretched struts it is pushed by the slope and falls, and light twice as much: `gravity_pushes`, `rest_matter_falls`, `light_falls_double` (§86) |
| Gravity and matter were separate rules | The energy and momentum of any wave on the truss are conserved exactly and serve as the source: `matter_conserved`, `only_conserved_sources`, `energy_attracts` (§85) |
| Light was a wave of one number, with no electric or magnetic field | Maxwell's equations on the truss, charge conservation, and the wave rule for each part of the field: `no_monopoles`, `charge_conserved`, `light_is_maxwell` (§84) |

## Mathematics still missing

Ordered by how much depends on it.

| Missing | Why it matters | Kind of problem |
|---|---|---|
| **Convergence of whole solutions.** §98 and §100 prove Regge's nonlinear equations, with and without time. §101 gets Einstein's full equations from the rule of §85, point by point, in a falling frame. Still missing: that Regge's equations reduce to the rule of §85 when a truss is nearly flat (§106 leaves long waves, five extra strut modes and ten numbers), and that whole solutions close in on Einstein's | Black holes, cosmology and orbits follow from Einstein's equations (§107), so until this is done they are not derived from the truss itself. Light deflection still uses a borrowed formula | The first: may fail strut by strut, and need averaging ([Brewin and Gentle 2001](https://arxiv.org/abs/gr-qc/0006017)). The second: hard; published studies support it |
| **An answer to the everyday-effects problem (§76).** A lattice with a preferred frame normally shows up strongly at low energy once forces are included | The most serious known objection to QTS | Open in physics. §91 narrows it: the nodes share the symmetry, and struts cannot, whether few or fading with distance (§92). An answer needs a rule that is not linear with fixed, summable weights, or a reason the frame stays hidden |
| **One energy for both directions.** Masses at rest pull each other equally (§88). For moving matter, §85 (matter makes gravity) and §86 (gravity moves matter) are not derived from one shared energy | Action and reaction between moving bodies need it | Within reach for weak gravity |
| **The ray rule for packets (§86)** | Falling is derived from it; it is assumed, not proved from the wave rule | Known mathematics, not yet in Lean |
| **Photons.** A quantum version of §84 in three dimensions, with its energy levels | Light is quantum | Within reach for a free field |
| **Matter without extra species (§74), and left- and right-handed matter** | The weak force treats the two differently | Hard; a known problem for every lattice |
| **The particles and forces actually seen** | QTS allows many gauge groups and explains none | Needs a new rule |
| **Values of G, the masses and dark energy** | The present rules cannot fix them (§70) | Needs a new rule |
| **Entropy from counting.** The horizon area law is assumed in §53, not counted | The link between entanglement and gravity rests on it | Hard |
| **Schläfli's identity in three dimensions.** Proved in two (§30) and in four (§98) | `Regge4` models with edges as hinges still assume it | Within reach: the proof of §98 carries over |
| **Errors in the proton energies (§60, §66).** The exact lag is known (§68) but not carried through | The sharpest predictions use a leading term and a rough proton model | Within reach |

## What to do next

1. Carry the lag's error bound through the proton energies, since these are the predictions nearest to a test.
2. Derive §85 and §86 from one energy, so that action equals reaction for moving matter too.
3. Look for a wave rule of another kind that keeps the symmetry of §91. §92 rules out fixed weights that can be added up. A rule whose struts depend on the field or on measured distances is not ruled out. If there is none, QTS with a preferred frame is in serious trouble.

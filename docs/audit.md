# What is missing from QTS: an audit

Carried out on 1 January 2027 over §1–§85. It has three parts: a mechanical check in Lean, gaps now filled, and gaps that remain.

## What was checked mechanically

- **Axioms.** Every theorem depends only on Lean's three standard axioms.
- **Examples.** A theorem about a structure is empty if nothing satisfies the structure. Lean listed every structure that carries assumptions, with the declarations that build one.
- **Names.** The README's theorem names and the graphs' theorem names all exist.

Lean cannot check whether an assumption is true of nature, or whether a definition deserves its name.

## Gaps filled in this audit

| Gap | Now |
|---|---|
| The general gravity rule (`TrussRule`, §80) had no example, so its theorems might have been empty | Every 4×4 geometry has a rule, and the geometry is unique: `every_geometry`, `geometry_unique` (§83) |
| Nothing showed that the 45° condition of §82 can be met | Einstein's rule meets it: `einstein_has_light_struts` (§83) |
| Throats and the collapse model had no example | `throat_exists`, `collapse_cap_reached` (§83) |
| The Regge–Newton bridge (§28, §43) was listed as an assumption about nature | It holds on every truss by choice of curvature, so it is a definition, not a result: `bridge_exists` (§83) |
| Gravity and matter were separate rules | The energy and momentum of any wave on the truss are conserved exactly and serve as the source: `matter_conserved`, `only_conserved_sources`, `energy_attracts` (§85) |
| Light was a wave of one number, with no electric or magnetic field | Maxwell's equations on the truss, charge conservation, and the wave rule for each part of the field: `no_monopoles`, `charge_conserved`, `light_is_maxwell` (§84) |

## Mathematics still missing

Ordered by how much depends on it.

| Missing | Why it matters | Kind of problem |
|---|---|---|
| **The smooth limit.** No theorem shows that a fine truss approaches a curved spacetime | Without it, full general relativity is not derived | Hard; published studies of triangulated space support it |
| **The nonlinear equations.** Gravity's own energy as a source | Black holes, cosmology and light deflection in QTS still use formulas taken from general relativity | Hard |
| **An answer to the everyday-effects problem (§76).** A lattice with a preferred frame normally shows up strongly at low energy once forces are included | The most serious known objection to QTS | Open in physics; needs a new idea, such as a symmetry that forbids the effects |
| **Gravity acting back on matter.** §85 makes matter the source of gravity, but the wave rule does not yet feel it | Without it, falling is not derived from the same rule | Within reach for weak gravity |
| **Photons.** A quantum version of §84 in three dimensions, with its energy levels | Light is quantum | Within reach for a free field |
| **Matter without extra species (§74), and left- and right-handed matter** | The weak force treats the two differently | Hard; a known problem for every lattice |
| **The particles and forces actually seen** | QTS allows many gauge groups and explains none | Needs a new rule |
| **Values of G, the masses and dark energy** | The present rules cannot fix them (§70) | Needs a new rule |
| **Entropy from counting.** The horizon area law is assumed in §53, not counted | The link between entanglement and gravity rests on it | Hard |
| **Schläfli's identity in three and four dimensions** | An assumption of `Regge4`; known mathematics, not yet in Mathlib | Long but standard |
| **Errors in the proton energies (§60, §66).** The exact lag is known (§68) but not carried through | The sharpest predictions use a leading term and a rough proton model | Within reach |

## What to do next

1. Carry the lag's error bound through the proton energies, since these are the predictions nearest to a test.
2. Let gravity act back on the wave rule, so that falling follows from the same rule.
3. Look for a symmetry that answers §76. If there is none, QTS with a preferred frame is in serious trouble.

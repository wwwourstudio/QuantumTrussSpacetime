# Stars: an audit

Carried out on 1 January 2027 over every section of `QTS.lean` that speaks about stars: §24, §54 and the new §90. "Proved" means that Lean checked it from its stated hypotheses.

## Are stars lattices?

**Some are.** What decides it is the grip Γ: the repulsion of neighbouring nuclei divided by the heat. Simulations put freezing near Γ = 175.

| Star | Lattice? | Why |
|---|---|---|
| The Sun and stars like it | No | Γ in the Sun's core is below ½: `sun_is_not_crystal` |
| Old white dwarfs | Yes, in the core | A dense carbon core cooled to 1.9 million kelvin has Γ above 175: `old_dwarf_is_crystal`. Gaia's star survey shows the pile-up that freezing predicts ([Tremblay and others 2019](https://arxiv.org/abs/1908.00370)) |
| Neutron stars | Yes, in the crust | Standard theory ([review](https://arxiv.org/abs/1807.01150)); not in Lean |

A crystal star is a lattice of nuclei **in** space. It is not evidence that space itself is a lattice.

## Is fusion best in a lattice?

**No, not at the same density.** Repulsion and tunnelling both fall with distance along a convex curve, and for such a curve the evenly spaced arrangement always has the least total: `even_is_least`, `only_even_is_least`.

- Repulsion is least, so cold nuclei settle into a crystal: `repulsion_makes_crystals`.
- Tunnelling is least too, so the perfect crystal fuses slowest: `crystal_fuses_least`. Jostling raises the rate: `jostling_helps`.

The proof is for nuclei on a ring, at a fixed tunnelling length. In three dimensions, one review also expects more close encounters, and so more fusion, in disordered matter than in a regular lattice ([2018](https://arxiv.org/abs/1807.01150)).

Stars like the Sun use heat. Hot fusion has one best energy, and more heat makes it easier: `gamow_peak`, `hotter_fuses_faster`.

**Where a lattice does help.** Packed fuel is dense, and electrons in a metal weaken the repulsion between nuclei. NASA reported fusion in deuterium-loaded metal under gamma rays ([2020](https://ntrs.nasa.gov/citations/20205001617)). We found no report of it giving out more energy than it took in. The theorems above do not include electrons.

## What the older sections prove

| Result | Theorem | Verdict |
|---|---|---|
| Pressure inside a star of even density | `uniform_star`, `central_pressure` | Sound. Real stars are denser at the centre |
| A least central pressure for any star | `central_pressure_floor`, `sun_pressure_floor` | Sound, and the strongest result here: it needs no model of the star |
| Losing energy heats a star | `star_heats_as_it_radiates` | The mathematics is right, but the **text was too broad**. What rises is the energy of motion. That is heat only in a star of ordinary gas; a white dwarf cools. Text corrected |
| The Sun's light and lifetime | `sun_luminosity`, `sun_lifetime` | Arithmetic from measured values. The tenth of the fuel burnt is an input |
| The brightest a star can be | `eddington_limit` | Sound |
| Light grows as mass cubed | `mass_luminosity`, `lifetime_ratio` | Holds only for constant opacity and heat carried by light. Real stars follow about the power 3.5, and small stars differ |
| Size of a white dwarf | `dwarf_radius`, `dwarf_mass_radius` | Sound for slow electrons; the constants are inputs |
| Greatest mass of a white dwarf | `chandrasekhar`, `chandraScale_solar` | The limit and its scale are proved. The factor 0.77 that gives 1.4 Suns is quoted, not proved |
| Most compact star | `uniform_star_compactness` | Sound for even density, from Schwarzschild's 1916 solution, which is an input |

## What is missing

- **No star result tests QTS.** §24, §54 and §90 are ordinary physics in Lean. None of them uses the truss of space, so none supports it or counts against it.
- **Gravity that holds the star together** is Newton's law from the truss (§9). §54 does not yet take it from there.
- **Heat transport, nuclear reaction rates and the burning of heavier elements** are not modelled.
- **Neutron stars** need nonlinear gravity. QTS now has it on a truss (§98), but has not solved it for a star ([audit](audit.md)).
- **Crystals in three dimensions.** That a particular pattern is best there is much harder than on a ring.

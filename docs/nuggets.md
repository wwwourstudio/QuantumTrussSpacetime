# The best nuggets

An audit on 1 January 2027 for results in QTS that had gone unnoticed, followed by a search of the literature for each.

"No earlier source found" means only that a few web searches found none. It is not proof that a result is new. An expert in the field should check before anyone claims so.

## New in Lean

| Nugget | Theorem | Known before? |
|---|---|---|
| **Light decides gravity.** On the truss, gravity's weak law along nine struts of light gives all of it, up to one constant. Eight are never enough | `nine_light_struts`, `eight_are_not_enough`, `einstein_from_light` (§98) | The smooth version is the last step of [Jacobson 1995](https://arxiv.org/abs/gr-qc/9504004). No search was made for the count on a lattice |
| **Full gravity on any truss, checked by computer.** Schläfli's identity in four dimensions, and Regge's nonlinear equations from it | `schlafli_truss`, `full_gravity` (§98) | The mathematics is Schläfli 1858 and Regge 1961. Mathlib does not have it |
| **Einstein's full equations from a truss, checked by computer.** In a falling frame the nonlinear terms vanish, so a linear rule on struts counts the full curvature | `einstein_falling`, `full_einstein` (§101) | The idea is the equivalence principle, Einstein's own. We did not search for earlier computer-checked proofs |
| **One rule for angles and changes of speed.** It gives Schläfli's identity for blocks with time | `turn_moves`, `full_gravity_in_time` (§100) | Regge gravity with time is known physics; the computer-checked proof is ours |
| **Friedmann's equations, black holes and orbits from Einstein's equations, checked by computer.** Also that no other round empty solution exists | `friedmann_iff_einstein`, `birkhoff`, `orbitV_derived` (§107) | The mathematics is Friedmann 1922, Schwarzschild 1916 and Birkhoff 1923. We did not search for earlier computer-checked proofs |
| **Lattice particles come in pairs of opposite hand**, for any smooth two-band rule in three dimensions | `two_band_no_go` (§109) | Nielsen and Ninomiya 1981. We did not search for earlier computer-checked proofs |
| **The nodes have no frame of rest; the struts make one.** Whole-number nodes look the same to observers at speeds as near to light as you like, and no finite pattern of struts with an extent in time does | `no_fastest_boost`, `struts_pick_a_frame` (§91) | Whole-number boosts: Schild 1949. That links must then be without limit is a known theme of causal set theory |
| **Fading struts cannot hide the frame.** No linear rule with fixed weights that can be added up keeps the symmetry, if any strut has an extent in time | `fading_rule_picks_a_frame`, `symmetric_rule_diverges` (§92) | The tension between few neighbours and the symmetry is well known in causal set theory. No earlier source found for this statement on whole-number nodes |
| **Time is light changing direction.** For a path of 45° steps, the square of the time a clock shows is half the sum over pairs of steps of their lengths times the gap between their directions squared. Light never turns, so it does not age | `time_is_turning`, `no_turn_no_time` (§94) | The same algebra gives the mass of a group of photons, which is textbook. No search was made for the reading as time on a truss |
| **A loop in time has one history on average.** Over all rules on n states, the consistent histories number exactly nⁿ, as many as the rules | `one_history_on_average` (§95) | The count is a standard fact about random maps. We found no earlier source that applies it to time travel |
| **Two clocks close the door.** Two kinds of matter at rest whose beats have an irrational ratio can't share a loop in time | `two_clocks_close_the_door` (§95) | [Gavassino 2024](https://arxiv.org/abs/2405.18640) showed that energy levels become discrete on a loop. We found no earlier source for this version |
| **Heavy clocks gain.** On a truss, one particle of mass a + b beats faster than a and b added together | `heavy_clock_gains` (§95) | The beat 2·arcsin(M/2) is standard for waves in ticks. We found no earlier source for the comparison |
| **Whatever can always remember lives in one-way time** | `memory_makes_an_arrow` (§96) | Landauer (1961) and Bennett, joined to the finite arrow of §94 |
| **"Before" is a fact about struts.** Every observer agrees on the order of two events exactly when light steps join them | `before_iff_light_steps` (§94) | Standard relativity, and the starting point of causal set theory |
| **A lasting arrow needs forgetting** | `returns_iff_remembers`, `arrow_needs_forgetting` (§94) | Standard: the finite form of Poincaré's recurrence |
| **Negative energy has a floor on a truss**, in every gap and at every node, which smooth space lacks | `gap_floor`, `node_floor` (§93) | Simple consequences of a smallest length. No earlier source found for the gap bound |
| **Entanglement makes a strut cheap.** It is free exactly when its two ends always agree | `strut_cost_eq`, `free_strut_iff` (§93) | No earlier source found for the reading |
| **Gravity is the chance of finding the mass.** The potential at a place is that at the mass times the chance that a random walker from there reaches the mass before it is lost | `well_exists` (§88) | The mathematics is classical for electrical networks. No earlier source found for the reading as gravity |
| **The well and the wanderer.** Depth × strut weight at the mass × chance of never returning = 4πGM, on a truss of any shape | `well_depth` (§87) | As above |
| **A mass can be escaped exactly when a random walker can get lost** | `escape_iff_lost` (§87) | As above |
| **One corner of 3D space sets you free**, whatever else is attached. The bound comes from 1 + 1/3 + 1/6 + 1/10 + … = 2 | `corner_frees` (§89) | Pólya 1921, in the language of gravity |
| **Flatland is a trap** | `flat_traps` (§89) | Nash-Williams 1959, likewise |
| **More entanglement never deepens a well** | `more_struts_shallower`, `struts_never_trap` (§88) | Rayleigh's monotonicity law. No earlier source found for the reading |
| **Merging counts nodes.** The energy of merging neighbours, added over all struts, gives the number of nodes, whatever the shape | `merging_counts_nodes` (§88) | Foster's theorem, 1949. No earlier source found for the reading |
| **Action equals reaction** for masses at rest | `action_reaction` (§88) | Reciprocity of networks |
| **Mass spoils perfect light.** If anything has mass, light along a body diagonal must lag a little | `mass_spoils_perfect_light` (§87) | No earlier source found. A mass ceiling from discrete time is known ([Norton and Jaroszkiewicz 1997](https://arxiv.org/abs/hep-th/9703080)) |
| **Crystals form for the reason they fuse least** | `even_is_least` (§90) | Standard physics |

## Already in QTS

| Nugget | Theorem | Known before? |
|---|---|---|
| **Heavier things fall very slightly faster on a truss**, by 1/cos² of half their phase per tick | `rest_matter_falls` (§86), `fall_by_tone` (§88) | No earlier source found for this formula. It is about 1 part in 10³⁸ for a proton, far too small to measure |
| **Energy and momentum conserved exactly**, with ticks and struts both discrete | `matter_conserved` (§85) | Related results are common in numerical mathematics. This form was not searched for in depth |

## The biggest claim within reach

Of the large unsolved claims, the one that gave way was **why gravity lets go in three dimensions**. §65 assumed round shells. §87 and §89 need no particular shape.

The biggest one still open is the **everyday-effects problem** (§76): a lattice with a preferred frame should normally show up strongly once forces are included. It remains the most serious objection to QTS.

**This is the result that would change everything.** §91 shows where to look. The nodes already have the symmetry that nature shows; finitely many struts lose it. §92 then closes the simplest way out: struts that fade with distance lose it too. What remains is a rule whose struts are not fixed in advance, or a reason the frame does not show. Nobody has shown either for QTS. §91 covers one tick per strut length of light travel, while the present cubic rule needs shorter ticks.

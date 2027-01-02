# Dependency graphs

What the hardest questions about QTS rest on, and how far the proofs go. Green boxes are proved, with the theorem name in italics. Yellow are assumed, blue are measured and red are open. Arrows run upwards and show the line of argument; dotted ones are looser links. The subgraphs show exactly what each proof uses.

[Subgraphs](subgraphs.md) follow each result down to its base: Mathlib facts and Lean's three axioms.

| Question | Answer so far |
|---|---|
| Does general relativity follow from the truss? | Its linear, weak-field equations do, and the four assumptions behind them are now [traced to simpler ones](#the-four-assumptions-behind-weak-gravity). The full, nonlinear equations are proved on the truss, in Regge's form (§98). With time in every block they hold too (§100). With short struts, the rule of §85 gives Einstein's full equations at every point (§101, §104). Black holes, the expanding universe and orbits follow from those (§107). That whole solutions close in on his is not proved here. |
| Can QTS predict particle masses, the strength of gravity and dark energy? | No. It is proved that the present rules fit other values equally well. One measured number links strut length and G. |
| Is space really a truss? | No proof can say. Any given strut length can be refuted by observation; no measurement so far reaches the Planck length. |

## Level 1: the whole theory in one picture

```mermaid
flowchart BT
  n0(["Space is a truss:<br/>nodes, struts and diagonals"]):::assumed
  n1(["Time moves in ticks"]):::assumed
  n2(["Energy sits only in misfit;<br/>closed cycles give no free work"]):::assumed
  n3(["Struts store energy quadratically"]):::assumed
  n4(["Gravity and light share<br/>the same 45° members"]):::assumed
  n5["Lengths are a tensor<br/><i>lengths_fix_tensor</i>"]:::proved
  n6["Gravity has one geometry<br/><i>one_geometry</i>"]:::proved
  n7["The wave rule<br/><i>stationary_iff_tick</i>"]:::proved
  n8["On one line of struts, light<br/>runs along 45° members<br/><i>light_keeps_shape</i>"]:::proved
  n9["Sources make light<br/><i>light_is_sum_of_sources</i>"]:::proved
  n10["Einstein's linear equations,<br/>at the speed of light<br/><i>light_fixes_gravity</i>"]:::proved
  n11["Newton's gravity<br/><i>newton_from_einstein</i>"]:::proved
  n12["Light bends twice as much<br/><i>light_feels_double</i>"]:::proved
  n13["Light lags in three dimensions<br/><i>energy_lag</i>"]:::proved
  n14["Cosmic-ray predictions<br/><i>remodelling_ticks</i>"]:::proved
  n15[/"Gravity and light equally fast:<br/>GW170817"/]:::measured
  n16["Full gravity on a truss<br/>(Regge's equations)<br/><i>FullGravity.full_gravity</i>"]:::proved
  n17["Full gravity on blocks<br/>with time<br/><i>SpacetimeGravity.full_gravity_in_time</i>"]:::proved
  n18["Einstein's full equations,<br/>point by point<br/><i>SmoothLimit.full_einstein</i>"]:::proved
  n19(["Every history counts<br/>(Feynman's rule)"]):::assumed
  n20["Regge's equation, summed<br/>over histories<br/><i>Histories.gravity_over_histories</i>"]:::proved
  n21{{"Whole solutions close in<br/>on Einstein's"}}:::open
  n22["Electric and magnetic fields<br/><i>light_is_maxwell</i>"]:::proved
  n23{{"Photons"}}:::open
  n24{{"Strength of gravity,<br/>masses, dark energy"}}:::open
  n0 --> n5
  n5 --> n6
  n2 --> n6
  n6 --> n10
  n4 --> n10
  n3 --> n7
  n1 --> n7
  n7 --> n8
  n7 --> n13
  n8 --> n9
  n13 --> n14
  n10 --> n15
  n10 --> n11
  n11 --> n12
  n0 --> n16
  n16 --> n17
  n17 -.-> n21
  n10 --> n18
  n18 -.-> n21
  n19 --> n20
  n20 -.-> n17
  n7 -.-> n22
  n22 -.-> n23
  n11 -.-> n24
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`lengths_fix_tensor`](subgraphs.md#lengths_fix_tensor) · [`one_geometry`](subgraphs.md#one_geometry) · [`light_keeps_shape`](subgraphs.md#light_keeps_shape) · [`light_is_sum_of_sources`](subgraphs.md#light_is_sum_of_sources) · [`light_fixes_gravity`](subgraphs.md#light_fixes_gravity) · [`newton_from_einstein`](subgraphs.md#newton_from_einstein) · [`energy_lag`](subgraphs.md#energy_lag) · [`FullGravity.full_gravity`](subgraphs.md#fullgravityfull_gravity) · [`SpacetimeGravity.full_gravity_in_time`](subgraphs.md#spacetimegravityfull_gravity_in_time) · [`SmoothLimit.full_einstein`](subgraphs.md#smoothlimitfull_einstein) · [`Histories.gravity_over_histories`](subgraphs.md#historiesgravity_over_histories) · [`light_is_maxwell`](subgraphs.md#light_is_maxwell)

**Level 2** is the rest of this page: one graph per question. **Level 3** is the [subgraphs](subgraphs.md): each theorem down to Mathlib and Lean's axioms.

## General relativity from the truss (§69)

```mermaid
flowchart BT
  n0(["The truss is braced into triangles;<br/>each cell is flat inside"]):::assumed
  n1(["Energy is stored only where<br/>members do not fit"]):::assumed
  n2(["A closed cycle<br/>gives no free work"]):::assumed
  n3(["Gravity and light share<br/>the same 45° members"]):::assumed
  n4(["Struts store energy quadratically;<br/>mass loads them with strength 4πG"]):::assumed
  n5["1. Strut lengths are a tensor<br/><i>lengths_fix_tensor</i>"]:::proved
  n6["2. Relabelling changes nothing<br/><i>blind_iff_misfit</i>"]:::proved
  n7["3. There is an energy<br/><i>no_free_work_iff</i><br/><i>energy_exists</i>"]:::proved
  n8["Gravity has one geometry<br/><i>one_geometry</i>"]:::proved
  n9["4. One speed, that of light:<br/>Einstein's linear equations<br/><i>light_fixes_gravity</i>"]:::proved
  n10["Matter must be conserved<br/><i>source_conserved</i>"]:::proved
  n11["Poisson's law on the truss<br/><i>poisson_from_energy</i>"]:::proved
  n12["Newton's gravity solves them<br/><i>newton_from_einstein</i>"]:::proved
  n13["Light feels twice the pull<br/><i>light_feels_double</i>"]:::proved
  n14[/"Strength of gravity G"/]:::measured
  n15{{"Full general relativity:<br/>published studies of triangulated space<br/>find it, not yet proved here"}}:::open
  n0 --> n5
  n1 --> n6
  n2 --> n7
  n5 --> n8
  n6 --> n8
  n7 --> n8
  n8 --> n9
  n3 --> n9
  n9 --> n10
  n9 --> n12
  n4 --> n11
  n11 -.-> n12
  n12 --> n13
  n14 --> n12
  n10 --> n15
  n13 -.-> n15
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`lengths_fix_tensor`](subgraphs.md#lengths_fix_tensor) · [`blind_iff_misfit`](subgraphs.md#blind_iff_misfit) · [`energy_exists`](subgraphs.md#energy_exists) · [`one_geometry`](subgraphs.md#one_geometry) · [`light_fixes_gravity`](subgraphs.md#light_fixes_gravity) · [`source_conserved`](subgraphs.md#source_conserved) · [`poisson_from_energy`](subgraphs.md#poisson_from_energy) · [`newton_from_einstein`](subgraphs.md#newton_from_einstein)

**Still needed.** Convergence of whole solutions. The nonlinear equations are proved on a truss in Regge's form ([`full_gravity`](subgraphs.md#fullgravityfull_gravity), §98), and with time in every block ([`full_gravity_in_time`](subgraphs.md#spacetimegravityfull_gravity_in_time), §100). With short struts, the rule of §85 gives Einstein's full equations at every point ([`full_einstein`](subgraphs.md#smoothlimitfull_einstein), §101; [`full_einstein_everywhere`](subgraphs.md#smoothlimitfallingframesfull_einstein_everywhere), §104). That Regge's equations reduce to the rule of §85 near a flat truss is proved only in part (§106). Others have cut a lattice into simplices with diagonals and recovered the graviton of general relativity ([review, section on the lattice weak-field expansion](https://arxiv.org/abs/0901.0964)), and studies of triangulated space conclude that it converges to Einstein's theory ([Brewin and Gentle 2001](https://arxiv.org/abs/gr-qc/0006017)). That is not yet proved in Lean.

## The four assumptions behind weak gravity

### 1. Small changes of strut lengths form a tensor field (§77)

**Solved** for a truss with diagonals. It fails without them.

```mermaid
flowchart BT
  n0(["Diagonals split every cell<br/>into triangles"]):::assumed
  n1(["Each cell is flat inside"]):::assumed
  n2["Axis struts give the diagonal entries<br/><i>stretch_axis</i>"]:::proved
  n3["Diagonals give the rest<br/><i>stretch_brace</i>"]:::proved
  n4["Lengths and tensor are<br/>the same information<br/><i>lengths_fix_tensor</i>"]:::proved
  n5["Without diagonals a cell shears<br/>and no strut notices<br/><i>unbraced_shears</i>"]:::proved
  n1 --> n2
  n1 --> n3
  n0 --> n3
  n2 --> n4
  n3 --> n4
  n2 --> n5
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`lengths_fix_tensor`](subgraphs.md#lengths_fix_tensor)

### 2. Relabelling nodes changes nothing physical (§78)

**Traced to either of two statements:** energy sits only in misfit, or matter is conserved.

```mermaid
flowchart BT
  n0(["Energy is stored only where<br/>members do not fit"]):::assumed
  n1[/"Energy and momentum<br/>of matter are conserved"/]:::measured
  n2["Moving nodes changes lengths<br/>in the relabelling pattern<br/><i>moving_nodes</i>"]:::proved
  n3["and leaves no misfit<br/><i>moving_nodes_no_misfit</i>"]:::proved
  n4["No misfit means nodes<br/>were only moved<br/><i>no_misfit_is_moving</i>"]:::proved
  n5["Ignoring relabelling is the same as<br/>responding to misfit alone<br/><i>blind_iff_misfit</i>"]:::proved
  n6["For a rule from an energy, it is also<br/>the same as conserving matter<br/><i>blind_iff_conserved</i>"]:::proved
  n7["Gravity's range has no limit<br/><i>gravity_unlimited_range</i>"]:::proved
  n2 -.-> n3
  n3 --> n5
  n4 --> n5
  n0 --> n5
  n1 --> n6
  n5 -.-> n7
  n6 -.-> n7
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`blind_iff_misfit`](subgraphs.md#blind_iff_misfit) · [`blind_iff_conserved`](subgraphs.md#blind_iff_conserved)

### 3. The rule comes from an energy (§79)

**Solved** from the absence of perpetual motion.

```mermaid
flowchart BT
  n0(["Response is proportional<br/>to small changes"]):::assumed
  n1(["A slow closed cycle<br/>gives no free work"]):::assumed
  n2["Work along a straight path<br/><i>work_eq</i>"]:::proved
  n3["Work round a triangle<br/><i>work_triangle</i>"]:::proved
  n4["No free work is the same as<br/>a symmetric response<br/><i>no_free_work_iff</i>"]:::proved
  n5["An energy exists<br/><i>energy_exists</i>"]:::proved
  n6["Einstein's linear equations<br/><i>einstein_no_free_work</i>"]:::proved
  n0 --> n2
  n2 --> n3
  n2 --> n4
  n3 --> n4
  n1 --> n4
  n4 --> n5
  n3 --> n6
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`energy_exists`](subgraphs.md#energy_exists) · [`einstein_no_free_work`](subgraphs.md#einstein_no_free_work)

### 4. Space and time directions share one speed (§80–§82)

**Solved** if gravity and light share the same 45° members. Their equal speed is then a prediction, and it agrees with observation.

```mermaid
flowchart BT
  n0(["Any rule with two differences,<br/>every direction free"]):::assumed
  n1(["Gravity and light share<br/>the same 45° members"]):::assumed
  n2["Relabelling, spelled out<br/><i>TrussRule.blind3</i>"]:::proved
  n3["The rule sees only volumes<br/><i>TrussRule.push_eq_alt</i>"]:::proved
  n4["Four volumes are enough<br/><i>volumes_suffice</i>"]:::proved
  n5["One geometry<br/><i>one_geometry</i>"]:::proved
  n6["Within space all directions are equal,<br/>however the diagonals run<br/><i>space_is_even</i>"]:::proved
  n7["Cube symmetry leaves one speed<br/><i>cube_geometry</i>"]:::proved
  n8["Time-space diagonals are<br/>45° members<br/><i>diagonal_is_light</i>"]:::proved
  n9["45° members make it light's geometry<br/><i>light_fixes_geometry</i>"]:::proved
  n10["Gravity moves at the speed of light<br/><i>light_fixes_gravity</i>"]:::proved
  n11["Gravity waves follow light's wave rule<br/><i>gravity_wave_rule</i>"]:::proved
  n12[/"GW170817: speeds agree<br/>to about 10⁻¹⁵"/]:::measured
  n13["Distance measures speeds<br/>but does not equalise them<br/><i>speed_from_arrival</i><br/><i>size_shows_difference</i>"]:::proved
  n0 --> n2
  n2 --> n3
  n3 --> n5
  n4 --> n5
  n5 --> n6
  n5 --> n7
  n5 --> n10
  n1 --> n10
  n8 -.-> n9
  n9 -.-> n10
  n10 -.-> n11
  n13 --> n12
  n11 -.-> n12
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`one_geometry`](subgraphs.md#one_geometry) · [`light_fixes_gravity`](subgraphs.md#light_fixes_gravity) · [`gravity_wave_rule`](subgraphs.md#gravity_wave_rule)

### Why three dimensions let you escape (§87–§89)

**Proved** for a truss of any shape, in weak gravity. The mathematics is classical; the reading as gravity is ours.

```mermaid
flowchart BT
  n0(["Weak gravity, one mass at rest,<br/>potential zero at the edge"]):::assumed
  n1["The truss answers alike<br/>in both directions<br/><i>lap_selfadjoint</i>"]:::proved
  n2["A walker's chance of finding the mass<br/>is an average over neighbours<br/><i>homing_hop</i>"]:::proved
  n3["Gravity is that chance<br/><i>well_exists</i>"]:::proved
  n4["Depth × struts × chance of<br/>getting lost = 4πGM<br/><i>well_depth</i>"]:::proved
  n5["Action equals reaction<br/>for masses at rest<br/><i>action_reaction</i>"]:::proved
  n6["You can escape exactly when<br/>a walker can get lost<br/><i>escape_iff_lost</i>"]:::proved
  n7["Water on a corner of 3D space<br/>spreads evenly over each level<br/><i>level_step</i>"]:::proved
  n8["Its cost is at most<br/>1 + 1/3 + 1/6 + … = 2<br/><i>water_cost</i><br/><i>triangular_sum</i>"]:::proved
  n9["One corner of 3D space<br/>sets you free<br/><i>corner_frees</i>"]:::proved
  n10["Layers deepen a well<br/><i>layers_deepen</i>"]:::proved
  n11["Flat space is a trap<br/><i>flat_traps</i>"]:::proved
  n0 --> n3
  n2 --> n3
  n0 --> n4
  n1 --> n4
  n2 --> n4
  n1 --> n5
  n0 --> n5
  n4 --> n6
  n7 --> n9
  n8 --> n9
  n1 --> n10
  n10 --> n11
  n9 -.-> n6
  n11 -.-> n6
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`well_depth`](subgraphs.md#well_depth) · [`action_reaction`](subgraphs.md#action_reaction) · [`corner_frees`](subgraphs.md#corner_frees) · [`flat_traps`](subgraphs.md#flat_traps)

### The hidden symmetry (§91, §92)

**Proved** where the preferred frame comes from. Why nature shows none is still open.

```mermaid
flowchart BT
  n0(["Nodes at whole-number points,<br/>one tick per strut length"]):::assumed
  n1["A boost keeps every interval<br/><i>boost_interval</i>"]:::proved
  n2["It carries nodes to nodes<br/><i>boost_bijective</i>"]:::proved
  n3["Repeated, it nears<br/>the speed of light<br/><i>no_fastest_boost</i>"]:::proved
  n4["Finitely many struts<br/>pick a frame<br/><i>struts_pick_a_frame</i>"]:::proved
  n5["So does every rule with<br/>finitely many terms<br/><i>finite_rule_picks_a_frame</i>"]:::proved
  n6["So do infinitely many struts<br/>that fade with distance<br/><i>fading_rule_picks_a_frame</i>"]:::proved
  n7{{"Answer to §76: another kind of rule,<br/>or a frame that stays hidden"}}:::open
  n0 --> n1
  n0 --> n2
  n1 --> n3
  n2 --> n4
  n4 --> n5
  n4 --> n6
  n6 -.-> n7
  n3 -.-> n7
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`no_fastest_boost`](subgraphs.md#no_fastest_boost) · [`finite_rule_picks_a_frame`](subgraphs.md#finite_rule_picks_a_frame)

### The price of negative energy (§93)

**Proved** what negative energy costs on a truss. Nothing here makes it cheap.

```mermaid
flowchart BT
  n0(["Every vibration holds ½ħω<br/>even at rest"]):::assumed
  n1(["Mean values are averages<br/>over positions"]):::assumed
  n2(["A wormhole wants<br/>c⁴r/G of it (§6)"]):::assumed
  n3["A gap between walls<br/>has negative energy<br/><i>casimir_negative</i>"]:::proved
  n4["But never below a floor,<br/>however narrow<br/><i>gap_floor</i>"]:::proved
  n5["Each node has a floor too<br/><i>node_floor</i>"]:::proved
  n6["The rest of the truss pays<br/><i>debt_is_covered</i>"]:::proved
  n7["One node gives up at most<br/>force² ÷ twice its stiffness<br/><i>kick_floor</i>"]:::proved
  n8["The gain is set by how good<br/>the news is<br/><i>news_price</i><br/><i>no_news_no_gain</i>"]:::proved
  n9["A strut is free exactly when<br/>its ends always agree<br/><i>free_strut_iff</i>"]:::proved
  n10["One Planck node for each<br/>Planck length of radius<br/><i>wormhole_bill</i>"]:::proved
  n11{{"A way to bring nodes<br/>to the floor, and keep them there"}}:::open
  n0 --> n3
  n3 --> n4
  n1 --> n7
  n7 --> n8
  n1 --> n9
  n2 --> n10
  n5 -.-> n10
  n10 -.-> n11
  n9 -.-> n11
  n6 -.-> n11
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`gap_floor`](subgraphs.md#gap_floor) · [`news_price`](subgraphs.md#news_price) · [`free_strut_iff`](subgraphs.md#free_strut_iff) · [`wormhole_bill`](subgraphs.md#wormhole_bill)

### Time (§94)

**Proved** what each part of time follows from. That there are ticks at all is put in.

```mermaid
flowchart BT
  n0(["The interval t² − x²"]):::assumed
  n1(["Observers slower<br/>than light"]):::assumed
  n2(["Time moves in ticks"]):::assumed
  n3(["No loops in time"]):::assumed
  n4["Time is light<br/>changing direction<br/><i>time_is_turning</i>"]:::proved
  n5["No turn, no time<br/><i>no_turn_no_time</i>"]:::proved
  n6["Moving clocks run slow<br/><i>moving_clock_slow</i>"]:::proved
  n7["The straight path is<br/>the longest in time<br/><i>twins</i><br/><i>traveller_younger</i>"]:::proved
  n8["Matter is a clock<br/><i>matter_counts_time</i>"]:::proved
  n9["No beat is faster<br/>than two ticks<br/><i>fastest_beat</i>"]:::proved
  n10["Lower clocks run slow<br/><i>lower_clock_slow</i>"]:::proved
  n11["Before means<br/>light can get there<br/><i>before_iff_light_steps</i>"]:::proved
  n12["Now is not shared<br/><i>same_time_for_someone</i>"]:::proved
  n13["A finite truss<br/>has a first moment<br/><i>first_moment</i>"]:::proved
  n14["Finite time comes round again<br/>exactly when nothing is forgotten<br/><i>returns_iff_remembers</i>"]:::proved
  n15["A lasting arrow<br/>needs forgetting<br/><i>arrow_needs_forgetting</i>"]:::proved
  n16{{"Why there is time at all,<br/>and why it began so orderly"}}:::open
  n0 --> n4
  n4 --> n5
  n0 --> n6
  n0 --> n7
  n0 --> n8
  n2 --> n9
  n2 -.-> n10
  n1 --> n11
  n0 -.-> n11
  n1 --> n12
  n3 --> n13
  n2 -.-> n14
  n14 --> n15
  n15 -.-> n16
  n13 -.-> n16
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### Time travel (§95)

**Proved** what a loop in time would demand. Nothing here shows that one exists.

```mermaid
flowchart BT
  n0(["Special relativity"]):::assumed
  n1(["Finitely many states,<br/>one rule round the loop"]):::assumed
  n2(["The rule of matter"]):::assumed
  n3["The future is open<br/><i>future_is_open</i>"]:::proved
  n4["Faster than light for all:<br/>the answer comes first<br/><i>any_faster_than_light_breaks_time</i>"]:::proved
  n5["One count of ticks:<br/>no time machine<br/><i>one_tick_count_no_loop</i>"]:::proved
  n6["A loop leaves no choice<br/><i>free_choice_needs_no_loop</i>"]:::proved
  n7["One history<br/>on average<br/><i>one_history_on_average</i>"]:::proved
  n8["About 37% of loops<br/>are paradoxes<br/><i>count_paradoxes</i><br/><i>share_of_paradoxes</i>"]:::proved
  n9["Chance heals every loop<br/><i>chance_heals_loops</i>"]:::proved
  n10["Memory breaks loops<br/><i>memory_breaks_loops</i>"]:::proved
  n11["A loop keeps<br/>whole beats<br/><i>loop_keeps_whole_beats</i>"]:::proved
  n12["Two clocks<br/>close the door<br/><i>two_clocks_close_the_door</i>"]:::proved
  n13["Heavy clocks gain<br/><i>heavy_clock_gains</i>"]:::proved
  n14{{"Does any loop in time exist?"}}:::open
  n0 --> n3
  n0 --> n4
  n1 --> n6
  n1 --> n7
  n1 --> n8
  n1 --> n9
  n2 --> n11
  n11 --> n12
  n2 --> n13
  n10 -.-> n14
  n12 -.-> n14
  n5 -.-> n14
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### Minds and memory (§96)

**Proved** what any mind made of parts must obey. Consciousness itself stays open.

```mermaid
flowchart BT
  n0(["Signals have a top speed"]):::assumed
  n1(["A mind has finitely many<br/>states and a rule"]):::assumed
  n2["A moment has width<br/><i>moment_has_width</i><br/><i>meeting_point</i>"]:::proved
  n3["Remembering costs forgetting<br/><i>remembering_forgets</i>"]:::proved
  n4["Memory makes an arrow<br/><i>memory_makes_an_arrow</i>"]:::proved
  n5["No mind holds itself<br/><i>no_complete_self_portrait</i>"]:::proved
  n6["A forecast can be broken<br/><i>forecast_can_be_broken</i><br/><i>forecast_is_a_loop</i>"]:::proved
  n7{{"Why does it feel like<br/>something to be someone?"}}:::open
  n0 --> n2
  n1 --> n3
  n3 --> n4
  n2 -.-> n7
  n4 -.-> n7
  n5 -.-> n7
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### Crystal stars (§90)

**Proved**, as ordinary physics. It does not test QTS.

```mermaid
flowchart BT
  n0(["Nuclei on a ring,<br/>at a given density"]):::assumed
  n1(["Tunnelling at a<br/>fixed decay length"]):::assumed
  n2[/"Densities, temperatures,<br/>freezing near Γ = 175"/]:::measured
  n3["For a convex law only even<br/>spacing has the least total<br/><i>only_even_is_least</i>"]:::proved
  n4["Cold nuclei form a crystal<br/><i>repulsion_makes_crystals</i>"]:::proved
  n5["The perfect crystal<br/>fuses least<br/><i>crystal_fuses_least</i>"]:::proved
  n6["The Sun is not a crystal<br/><i>sun_is_not_crystal</i>"]:::proved
  n7["Old white dwarfs are<br/><i>old_dwarf_is_crystal</i>"]:::proved
  n8["Hot gas has one best energy,<br/>and more heat helps<br/><i>gamow_peak</i><br/><i>hotter_fuses_faster</i>"]:::proved
  n0 --> n3
  n3 --> n4
  n3 --> n5
  n1 --> n5
  n2 --> n6
  n2 --> n7
  n4 -.-> n7
  n8 -.-> n6
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### Matter falls (§86)

**Proved** for weak gravity at rest, from the two assumptions at the bottom.

```mermaid
flowchart BT
  n0(["Matter runs its wave rule<br/>on stretched struts"]):::assumed
  n1(["Wide packets follow<br/>the ray rule"]):::assumed
  n2["Around a mass at rest only the<br/>tick struts and cells change<br/><i>newton_stretch</i>"]:::proved
  n3["The push is the slope<br/>of the potential, exactly<br/><i>gravity_pushes</i>"]:::proved
  n4["The tone of a wave<br/>in a potential<br/><i>tone_solves</i>"]:::proved
  n5["Falling packets exist<br/><i>packet_exists</i>"]:::proved
  n6["One law of falling<br/><i>fall_law</i>"]:::proved
  n7["Matter at rest falls,<br/>mass nearly drops out<br/><i>rest_matter_falls</i><br/><i>nearly_alike</i>"]:::proved
  n8["Light falls twice as much<br/><i>light_falls_double</i>"]:::proved
  n9{{"One energy for both directions,<br/>for moving matter too"}}:::open
  n0 --> n2
  n2 --> n3
  n2 --> n4
  n4 -.-> n6
  n1 --> n6
  n1 --> n5
  n5 -.-> n6
  n6 --> n7
  n6 --> n8
  n3 -.-> n9
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`gravity_pushes`](subgraphs.md#gravity_pushes) · [`fall_law`](subgraphs.md#fall_law)

### Matter makes gravity (§85)

**Proved** on a cubic truss in three dimensions, for weak gravity. Only the time part is compared with Newton's law.

```mermaid
flowchart BT
  n0(["Matter follows the wave rule"]):::assumed
  n1(["Gravity couples to energy<br/>and momentum, and nothing else"]):::assumed
  n2["Energy and momentum are<br/>conserved exactly<br/><i>matter_conserved</i>"]:::proved
  n3["A plane wave has no negative energy,<br/>and momentum along its motion<br/><i>matter_plane_wave</i><br/><i>plane_wave_energy</i>"]:::proved
  n4["Moving nodes changes<br/>no curvature<br/><i>relabelling_invisible</i>"]:::proved
  n5["Gravity's rule is conserved<br/>whatever the lengths do<br/><i>bend_conserved</i>"]:::proved
  n6["Only conserved sources<br/>are possible<br/><i>only_conserved_sources</i>"]:::proved
  n7["Newton's law on the struts<br/><i>newton_on_truss</i>"]:::proved
  n8["The energy of matter<br/>at rest is what pulls<br/><i>energy_attracts</i>"]:::proved
  n9["Gravity acts back:<br/>matter falls (§86)<br/><i>rest_matter_falls</i>"]:::proved
  n10{{"Gravity's own energy"}}:::open
  n0 --> n2
  n2 -.-> n3
  n5 --> n6
  n2 -.-> n8
  n6 -.-> n8
  n7 --> n8
  n1 --> n8
  n4 -.-> n5
  n8 -.-> n9
  n8 -.-> n10
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`matter_conserved`](subgraphs.md#matter_conserved) · [`only_conserved_sources`](subgraphs.md#only_conserved_sources) · [`energy_attracts`](subgraphs.md#energy_attracts)

### Electric and magnetic fields (§84)

**Proved** on a cubic truss in three dimensions. This is standard lattice gauge theory, checked in Lean.

```mermaid
flowchart BT
  n0(["Each strut carries one number"]):::assumed
  n1(["The flow of the field out of a node<br/>is the current there"]):::assumed
  n2["Differences in two directions<br/>can be taken in either order<br/><i>ahead_comm</i>"]:::proved
  n3["Faraday's law,<br/>no magnetic charge<br/><i>no_monopoles</i>"]:::proved
  n4["Some changes of the strut numbers<br/>change no field<br/><i>gauge_invisible</i>"]:::proved
  n5["Charge is conserved<br/><i>charge_conserved</i>"]:::proved
  n6["In empty space each part follows<br/>the wave rule of light<br/><i>light_is_maxwell</i>"]:::proved
  n7{{"Photons: the quantum version"}}:::open
  n8{{"Strength of electric charge"}}:::open
  n0 --> n3
  n2 --> n3
  n2 --> n4
  n0 --> n4
  n1 --> n5
  n0 --> n5
  n1 --> n6
  n4 -.-> n6
  n6 -.-> n7
  n5 -.-> n8
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`no_monopoles`](subgraphs.md#no_monopoles) · [`gauge_invisible`](subgraphs.md#gauge_invisible) · [`charge_conserved`](subgraphs.md#charge_conserved) · [`light_is_maxwell`](subgraphs.md#light_is_maxwell)

### 45° members and light (§82)

**Proved on one line of struts.** In three dimensions light on the cubic pattern lags slightly (§68).

```mermaid
flowchart BT
  n0(["Differences are handed on unchanged<br/>along 45° members, on one line"]):::assumed
  n1["That is the massless wave rule<br/><i>light_from_diagonals</i>"]:::proved
  n2["The pattern keeps its shape,<br/>one strut per tick<br/><i>light_keeps_shape</i>"]:::proved
  n3["A source makes light, which runs out<br/>along the 45° lines<br/><i>light_made_by_source</i><br/><i>light_is_sum_of_sources</i>"]:::proved
  n4["A mass spoils it<br/><i>mass_breaks_light</i>"]:::proved
  n5{{"The same in three dimensions,<br/>where the cubic pattern lags"}}:::open
  n0 --> n1
  n1 --> n2
  n1 --> n3
  n1 -.-> n4
  n2 -.-> n5
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Drill down:** [`light_from_diagonals`](subgraphs.md#light_from_diagonals) · [`light_keeps_shape`](subgraphs.md#light_keeps_shape) · [`light_is_sum_of_sources`](subgraphs.md#light_is_sum_of_sources) · [`mass_breaks_light`](subgraphs.md#mass_breaks_light)

## Masses, the strength of gravity, dark energy (§70)

```mermaid
flowchart BT
  n0(["The rules of QTS:<br/>strut energy, wave rule, 4πG loading"]):::assumed
  n1(["Horizon area comes in units of a²,<br/>and the unit is the Planck area"]):::assumed
  n2["Same struts and field fit any G<br/><i>same_truss_any_gravity</i>"]:::proved
  n3["No formula in struts and field gives G<br/><i>no_formula_for_gravity</i>"]:::proved
  n4["Every mass ratio is allowed<br/><i>any_mass_ratio</i>"]:::proved
  n5["Constant vacuum energy is never felt<br/>by the field<br/><i>vacuum_energy_unfelt</i><br/><i>vacuum_energy_unfelt_motion</i>"]:::proved
  n6["Strut length fixes G, and G fixes it<br/><i>gravity_from_strut</i>"]:::proved
  n7[/"Strut length, or G"/]:::measured
  n8[/"Particle masses"/]:::measured
  n9[/"Dark energy"/]:::measured
  n10{{"A further rule that picks the values"}}:::open
  n11{{"Masses, G and dark energy<br/>predicted rather than measured"}}:::open
  n0 --> n2
  n2 --> n3
  n0 --> n4
  n0 --> n5
  n1 --> n6
  n7 --> n6
  n3 --> n7
  n4 --> n8
  n5 --> n9
  n6 --> n10
  n8 --> n10
  n9 --> n10
  n10 --> n11
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Still needed.** A new rule. No further proof from the present ones can supply these numbers.

## Is space a truss? (§68, §71, §73)

```mermaid
flowchart BT
  n0(["Space is a cubic truss;<br/>light follows the wave rule with ticks"]):::assumed
  n1["Cosine lies between two Taylor sums<br/><i>cos_between</i>"]:::proved
  n2["Lag of light with an error bound<br/><i>strut_lag</i><br/><i>energy_lag</i>"]:::proved
  n3["For a given strut length<br/>the lag must show<br/><i>lag_is_visible</i>"]:::proved
  n4["Light on time bounds the strut length<br/><i>lag_bounds_spacing</i>"]:::proved
  n5["Short enough struts pass any test<br/><i>short_struts_pass</i>"]:::proved
  n6["The pattern of struts sets<br/>how lag varies over the sky<br/><i>even_lag_iff</i>"]:::proved
  n7(["Struts have the Planck length"]):::assumed
  n8[/"Measurements so far:<br/>no lag seen, none reach Planck struts"/]:::measured
  n9{{"A test that reaches Planck struts:<br/>protons above 5 × 10¹⁹ eV,<br/>or neutral pions in air showers"}}:::open
  n10{{"Is space a truss?"}}:::open
  n1 --> n2
  n0 --> n2
  n2 --> n3
  n3 --> n4
  n2 --> n5
  n2 --> n6
  n4 --> n8
  n7 --> n9
  n3 --> n9
  n6 --> n9
  n8 --> n10
  n9 --> n10
  n5 --> n10
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Still needed.** An observation. A lag with the predicted pattern over the sky would be evidence for a truss; its absence in a test that reaches Planck struts would rule them out.

## Seven supporting results (§68, §72–§76)

### 1. Can a classical truss explain entanglement?

```mermaid
flowchart BT
  n0(["Nodes hold definite states<br/>and change by a local rule"]):::assumed
  n1(["Switch settings are independent<br/>of the starting state"]):::assumed
  n2["News travels one strut per tick<br/><i>speed_limit</i>"]:::proved
  n3["Shared plans give at most 2<br/><i>chsh_classical</i>"]:::proved
  n4["Such a truss gives at most 2<br/><i>classical_truss_bell</i>"]:::proved
  n5[/"Experiments exceed 2"/]:::measured
  n6["So a switch is in reach, or states<br/>are not definite<br/><i>bell_escape</i>"]:::proved
  n7["Quantum theory reaches 2√2<br/><i>chsh_quantum</i>"]:::proved
  n0 --> n2
  n2 --> n4
  n1 --> n3
  n3 --> n4
  n4 --> n6
  n5 --> n6
  n7 -.-> n6
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### 2. The lag of light

```mermaid
flowchart BT
  n0(["Wave rule with ticks"]):::assumed
  n1["Cosine between Taylor sums<br/><i>cos_between</i>"]:::proved
  n2["Any strut pattern: χ = Σwp⁴ − λ<br/><i>strut_lag</i>"]:::proved
  n3["Cubic truss: χ = Σn⁴ − λ,<br/>error at most λκ⁶/30<br/><i>cubic_lag</i>"]:::proved
  n4["E² = k²(1 − χ(ka)²/12)<br/>within k²(ka)⁴/30<br/><i>energy_lag</i>"]:::proved
  n0 --> n2
  n1 --> n2
  n2 --> n3
  n3 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### 3. Strut patterns that slow light equally in every direction

```mermaid
flowchart BT
  n0(["Axis struts plus face-diagonal struts"]):::assumed
  n1["Equal lag exactly when axis struts<br/>weigh twice the diagonals<br/><i>even_lag_iff</i>"]:::proved
  n2["The cubic truss never does<br/><i>cubic_uneven</i>"]:::proved
  n3["Then χ = 1 − λ everywhere<br/><i>even_lag</i>"]:::proved
  n4["Stability keeps χ at least 1/4<br/><i>even_still_lags</i>"]:::proved
  n0 --> n1
  n1 --> n2
  n1 --> n3
  n3 -.-> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### 4. Extra particle species

```mermaid
flowchart BT
  n0(["Matter rule built axis by axis,<br/>real, continuous, repeating every 2π"]):::assumed
  n1["A second species on each axis<br/><i>second_species</i>"]:::proved
  n2["At least eight in three dimensions<br/><i>eight_species</i>"]:::proved
  n3["None matches the wave rule exactly<br/><i>no_exact_match</i>"]:::proved
  n4{{"Rules that mix directions<br/>(Nielsen and Ninomiya's theorem)"}}:::open
  n0 --> n1
  n1 --> n2
  n1 --> n3
  n2 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### 5. Waves through a rough truss

```mermaid
flowchart BT
  n0(["A chain with one heavier node"]):::assumed
  n1["Exact wave<br/><i>defect_wave</i>"]:::proved
  n2["Share reflected<br/><i>reflected_share</i>"]:::proved
  n3["At most ε²tan²(κ/2)<br/><i>reflected_small</i>"]:::proved
  n4["Nothing is lost<br/><i>shares_add_up</i>"]:::proved
  n5{{"Many uneven nodes<br/>in three dimensions"}}:::open
  n0 --> n1
  n1 -.-> n2
  n2 --> n3
  n2 --> n4
  n3 --> n5
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### 6. Momentum

```mermaid
flowchart BT
  n0(["A ring of struts,<br/>smooth time"]):::assumed
  n1["Uneven struts change momentum<br/><i>momentum_rate</i>"]:::proved
  n2["Conserved exactly when<br/>all struts are equal<br/><i>momentum_iff_even</i>"]:::proved
  n0 --> n1
  n1 -.-> n2
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### 7. Everyday effects of a preferred frame

```mermaid
flowchart BT
  n0(["Mean-field rule<br/>for a stiffened strut"]):::assumed
  n1["Zero-point jitter is 2/π<br/>at any strut length<br/><i>jitter_any_spacing</i>"]:::proved
  n2["Equal speeds need<br/>equal couplings<br/><i>tuning</i>"]:::proved
  n3{{"A reason why all matter and light<br/>share one coupling"}}:::open
  n1 --> n2
  n0 --> n2
  n2 --> n3
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

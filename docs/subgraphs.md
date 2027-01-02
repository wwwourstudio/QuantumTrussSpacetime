# Subgraphs

Each graph shows everything one theorem rests on. They are generated from the Lean proofs by [`make_graphs.py`](make_graphs.py), so every arrow is a real dependency; arrows already implied by a longer path are left out.

Green boxes are theorems of QTS and grey are its definitions. Purple are the base: facts of analysis from Mathlib, or plain algebra and logic (bookkeeping facts are left out), all resting on Lean's three axioms. Physical assumptions do not appear as boxes, because in Lean they are hypotheses inside each theorem's statement. The [overviews](dependency-graphs.md) show them.

## General relativity

### `einstein_forced`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Rule"):::definition
  n3("relabel"):::definition
  n4("sgn"):::definition
  n5("einstein"):::definition
  n6("eta"):::definition
  n7("mdiv"):::definition
  n8("mdot"):::definition
  n9("mtrace"):::definition
  n10("pair"):::definition
  n11("Rule.op"):::definition
  n12["energy_symmetric"]:::proved
  n13["relabelling_forces"]:::proved
  n14["einstein_forced"]:::proved
  n0 --> n12
  n0 --> n13
  n1 --> n0
  n2 --> n5
  n4 --> n6
  n4 --> n7
  n4 --> n8
  n4 --> n9
  n4 --> n10
  n2 --> n11
  n6 --> n11
  n7 --> n11
  n8 --> n11
  n9 --> n11
  n11 --> n12
  n10 --> n12
  n11 --> n13
  n3 --> n13
  n5 --> n14
  n12 --> n14
  n13 --> n14
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `source_conserved`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Rule"):::definition
  n3("sgn"):::definition
  n4("einstein"):::definition
  n5("eta"):::definition
  n6("mdiv"):::definition
  n7("mdot"):::definition
  n8("mtrace"):::definition
  n9("Rule.op"):::definition
  n10["source_conserved"]:::proved
  n0 --> n10
  n1 --> n0
  n2 --> n4
  n3 --> n5
  n3 --> n6
  n3 --> n7
  n3 --> n8
  n2 --> n9
  n5 --> n9
  n6 --> n9
  n7 --> n9
  n8 --> n9
  n9 --> n10
  n4 --> n10
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `newton_from_einstein`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Rule"):::definition
  n3("sgn"):::definition
  n4("einstein"):::definition
  n5("eta"):::definition
  n6("mdiv"):::definition
  n7("mdot"):::definition
  n8("mtrace"):::definition
  n9("restField"):::definition
  n10("Rule.op"):::definition
  n11["newton_from_einstein"]:::proved
  n0 --> n11
  n1 --> n0
  n2 --> n4
  n3 --> n5
  n3 --> n6
  n3 --> n7
  n3 --> n8
  n4 --> n9
  n2 --> n10
  n5 --> n10
  n6 --> n10
  n7 --> n10
  n8 --> n10
  n10 --> n11
  n9 --> n11
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `poisson_from_energy`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("lap"):::definition
  n3("strutEnergy"):::definition
  n4["vanishes_of_pushes"]:::proved
  n5("fieldEnergy"):::definition
  n6["lap_add_smul"]:::proved
  n7["lap_selfadjoint"]:::proved
  n8["strutEnergy_nonneg"]:::proved
  n9["sum_mul_lap"]:::proved
  n10["fieldEnergy_shift"]:::proved
  n11["least_energy_iff"]:::proved
  n12["poisson_from_energy"]:::proved
  n0 --> n4
  n0 --> n6
  n0 --> n7
  n0 --> n8
  n0 --> n9
  n1 --> n0
  n3 --> n5
  n2 --> n6
  n2 --> n7
  n3 --> n8
  n2 --> n9
  n3 --> n9
  n5 --> n10
  n6 --> n10
  n7 --> n10
  n9 --> n10
  n10 --> n11
  n8 --> n11
  n4 --> n11
  n11 --> n12
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `matter_conserved`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Node"):::definition
  n3("ahead"):::definition
  n4("back"):::definition
  n5("step"):::definition
  n6("aheadL"):::definition
  n7("backL"):::definition
  n8("matter"):::definition
  n9("wave"):::definition
  n10["wave_eq"]:::proved
  n11["matter_conserved"]:::proved
  n0 --> n10
  n1 --> n0
  n2 --> n3
  n2 --> n4
  n2 --> n5
  n3 --> n6
  n4 --> n7
  n5 --> n8
  n6 --> n9
  n7 --> n9
  n9 --> n10
  n8 --> n11
  n10 --> n11
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `only_conserved_sources`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Node"):::definition
  n3("ahead"):::definition
  n4("back"):::definition
  n5("step"):::definition
  n6("aheadL"):::definition
  n7["ahead_comm"]:::proved
  n8("backL"):::definition
  n9["back_comm"]:::proved
  n10("backward"):::definition
  n11("onward"):::definition
  n12["back_ahead"]:::proved
  n13("netFlow"):::definition
  n14("total"):::definition
  n15["aheadL_comm"]:::proved
  n16["backL_comm"]:::proved
  n17("wave"):::definition
  n18["backL_aheadL"]:::proved
  n19["wave_eq"]:::proved
  n20["backL_onward"]:::proved
  n21("knot"):::definition
  n22["wave_aheadL"]:::proved
  n23["wave_backL"]:::proved
  n24("bend"):::definition
  n25["bend_conserved"]:::proved
  n26["only_conserved_sources"]:::proved
  n0 --> n7
  n0 --> n9
  n0 --> n12
  n0 --> n19
  n0 --> n20
  n1 --> n0
  n2 --> n3
  n2 --> n4
  n2 --> n5
  n3 --> n6
  n3 --> n7
  n4 --> n8
  n4 --> n9
  n5 --> n10
  n5 --> n11
  n3 --> n12
  n4 --> n12
  n8 --> n13
  n10 --> n14
  n6 --> n15
  n7 --> n15
  n8 --> n16
  n9 --> n16
  n6 --> n17
  n8 --> n17
  n6 --> n18
  n8 --> n18
  n12 --> n18
  n17 --> n19
  n6 --> n20
  n8 --> n20
  n11 --> n20
  n13 --> n21
  n14 --> n21
  n17 --> n21
  n15 --> n22
  n18 --> n22
  n19 --> n22
  n18 --> n23
  n16 --> n23
  n19 --> n23
  n21 --> n24
  n11 --> n24
  n20 --> n25
  n24 --> n25
  n22 --> n25
  n23 --> n25
  n25 --> n26
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `energy_attracts`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Real.cos_add<br/>Real.sin_add<br/>Real.sin_sq_add_cos_sq")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("Node"):::definition
  n4("lightWeights"):::definition
  n5("ahead"):::definition
  n6("back"):::definition
  n7("step"):::definition
  n8("aheadL"):::definition
  n9["ahead_comm"]:::proved
  n10("backL"):::definition
  n11("backward"):::definition
  n12("matter"):::definition
  n13("onward"):::definition
  n14["back_ahead"]:::proved
  n15["matter_at_rest"]:::proved
  n16("netFlow"):::definition
  n17("newtonStruts"):::definition
  n18("total"):::definition
  n19["aheadL_comm"]:::proved
  n20["backward_onward"]:::proved
  n21("wave"):::definition
  n22["backL_aheadL"]:::proved
  n23["wave_eq"]:::proved
  n24["backL_onward"]:::proved
  n25("knot"):::definition
  n26["wave_aheadL"]:::proved
  n27("bend"):::definition
  n28["newton_on_truss"]:::proved
  n29["energy_attracts"]:::proved
  n0 --> n9
  n0 --> n14
  n2 --> n1
  n1 --> n15
  n0 --> n20
  n0 --> n23
  n0 --> n24
  n2 --> n0
  n3 --> n5
  n3 --> n6
  n3 --> n7
  n5 --> n8
  n5 --> n9
  n6 --> n10
  n7 --> n11
  n7 --> n12
  n7 --> n13
  n5 --> n14
  n6 --> n14
  n12 --> n15
  n10 --> n16
  n13 --> n17
  n11 --> n18
  n8 --> n19
  n9 --> n19
  n11 --> n20
  n13 --> n20
  n8 --> n21
  n10 --> n21
  n8 --> n22
  n10 --> n22
  n14 --> n22
  n21 --> n23
  n8 --> n24
  n10 --> n24
  n13 --> n24
  n16 --> n25
  n18 --> n25
  n21 --> n25
  n19 --> n26
  n22 --> n26
  n23 --> n26
  n25 --> n27
  n13 --> n27
  n24 --> n28
  n20 --> n28
  n27 --> n28
  n4 --> n28
  n17 --> n28
  n26 --> n28
  n15 --> n29
  n28 --> n29
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `gravity_pushes`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Real.cos_add<br/>Real.cos_sub")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("Node"):::definition
  n4("lightWeights"):::definition
  n5("ahead"):::definition
  n6("back"):::definition
  n7("step"):::definition
  n8("aheadL"):::definition
  n9("backL"):::definition
  n10("backward"):::definition
  n11("matter"):::definition
  n12("onward"):::definition
  n13("newtonStruts"):::definition
  n14("total"):::definition
  n15["backward_onward"]:::proved
  n16("stiffness"):::definition
  n17("cell"):::definition
  n18("wave"):::definition
  n19["wave_eq"]:::proved
  n20("Feels"):::definition
  n21["newton_total"]:::proved
  n22["push_law"]:::proved
  n23["newton_stretch"]:::proved
  n24["felt_rule"]:::proved
  n25["gravity_pushes"]:::proved
  n0 --> n15
  n0 --> n19
  n2 --> n1
  n1 --> n25
  n2 --> n0
  n3 --> n5
  n3 --> n6
  n3 --> n7
  n5 --> n8
  n6 --> n9
  n7 --> n10
  n7 --> n11
  n7 --> n12
  n12 --> n13
  n10 --> n14
  n10 --> n15
  n12 --> n15
  n14 --> n16
  n16 --> n17
  n8 --> n18
  n9 --> n18
  n18 --> n19
  n5 --> n20
  n6 --> n20
  n17 --> n20
  n15 --> n21
  n4 --> n21
  n13 --> n21
  n14 --> n21
  n11 --> n22
  n19 --> n22
  n17 --> n23
  n21 --> n23
  n20 --> n24
  n23 --> n24
  n19 --> n24
  n24 --> n25
  n22 --> n25
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `fall_law`

```mermaid
flowchart BT
  n0[("HasDerivAt.comp<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.const_mul<br/>HasDerivAt.const_sub<br/>Real.hasDerivAt_arccos<br/>Real.sqrt_mul<br/>and 2 more")]:::base
  n1[("HasDerivAt.congr_deriv<br/>HasDerivAt.const_add<br/>HasDerivAt.const_mul<br/>HasDerivAt.const_sub<br/>HasDerivAt.fun_div<br/>hasDerivAt_id'")]:::base
  n2[("HasDerivAt.add_const<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.const_add<br/>HasDerivAt.const_mul<br/>HasDerivAt.const_sub<br/>HasDerivAt.div_const<br/>and 1 more")]:::base
  n3[("DifferentiableAt.const_add<br/>DifferentiableAt.const_mul<br/>DifferentiableAt.const_sub<br/>DifferentiableAt.continuousAt<br/>DifferentiableAt.cos<br/>DifferentiableAt.fun_add<br/>and 19 more")]:::base
  n4[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n5("Node"):::definition
  n6["arccos_share"]:::proved
  n7("step"):::definition
  n8("backward"):::definition
  n9("total"):::definition
  n10("stiffness"):::definition
  n11("toneShare"):::definition
  n12("tone"):::definition
  n13("Packet"):::definition
  n14["tone_slope"]:::proved
  n15["tone_speed"]:::proved
  n16["fall_law"]:::proved
  n4 --> n0
  n0 --> n6
  n4 --> n1
  n1 --> n14
  n4 --> n2
  n2 --> n15
  n4 --> n3
  n3 --> n16
  n5 --> n7
  n7 --> n8
  n8 --> n9
  n9 --> n10
  n10 --> n11
  n11 --> n12
  n12 --> n13
  n6 --> n14
  n12 --> n14
  n6 --> n15
  n12 --> n15
  n13 --> n16
  n14 --> n16
  n15 --> n16
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `well_depth`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("LinearOrder.supConvergenceClass<br/>tendsto_atTop_ciSup")]:::base
  n2[("tendsto_const_nhds<br/>tendsto_nhds_unique")]:::base
  n3[("Filter.Tendsto.const_mul<br/>Filter.Tendsto.div_const<br/>tendsto_finsetSum<br/>tendsto_nhds_unique")]:::base
  n4[("tendsto_const_nhds<br/>tendsto_nhds_unique")]:::base
  n5[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n6("V4"):::definition
  n7("grip"):::definition
  n8("lap"):::definition
  n9("runArr"):::definition
  n10("verlet"):::definition
  n11("hop"):::definition
  n12["lap_selfadjoint"]:::proved
  n13("vol"):::definition
  n14("home"):::definition
  n15["hop_mono"]:::proved
  n16["hop_range"]:::proved
  n17("joined"):::definition
  n18["vol_add1"]:::proved
  n19["vol_add2"]:::proved
  n20["vol_add3"]:::proved
  n21["vol_smul1"]:::proved
  n22["vol_smul2"]:::proved
  n23["vol_smul3"]:::proved
  n24("evened"):::definition
  n25("homing"):::definition
  n26["lap_hop"]:::proved
  n27("lost"):::definition
  n28("[anonymous]"):::definition
  n29["home.eq_def"]:::proved
  n30["home_range"]:::proved
  n31["home_mono"]:::proved
  n32["home_tendsto"]:::proved
  n33["homing_edge"]:::proved
  n34["homing_hop"]:::proved
  n35["homing_start"]:::proved
  n36["well_depth"]:::proved
  n0 --> n12
  n0 --> n15
  n0 --> n16
  n0 --> n18
  n0 --> n19
  n0 --> n20
  n0 --> n21
  n0 --> n22
  n0 --> n23
  n0 --> n26
  n0 --> n29
  n5 --> n1
  n1 --> n32
  n5 --> n2
  n2 --> n33
  n5 --> n3
  n3 --> n34
  n5 --> n4
  n4 --> n35
  n5 --> n0
  n7 --> n11
  n8 --> n12
  n6 --> n13
  n11 --> n14
  n11 --> n15
  n11 --> n16
  n13 --> n17
  n13 --> n18
  n13 --> n19
  n13 --> n20
  n13 --> n21
  n13 --> n22
  n13 --> n23
  n17 --> n24
  n14 --> n25
  n11 --> n26
  n8 --> n26
  n25 --> n27
  n24 --> n28
  n14 --> n28
  n9 --> n28
  n10 --> n28
  n18 --> n28
  n19 --> n28
  n20 --> n28
  n21 --> n28
  n22 --> n28
  n23 --> n28
  n28 --> n29
  n29 --> n30
  n16 --> n30
  n30 --> n31
  n15 --> n31
  n31 --> n32
  n25 --> n32
  n32 --> n33
  n32 --> n34
  n32 --> n35
  n33 --> n36
  n34 --> n36
  n35 --> n36
  n26 --> n36
  n12 --> n36
  n27 --> n36
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `action_reaction`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Real.pi_pos")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("lap"):::definition
  n4("Well"):::definition
  n5["lap_selfadjoint"]:::proved
  n6["Well.test"]:::proved
  n7["action_reaction"]:::proved
  n0 --> n5
  n0 --> n6
  n2 --> n1
  n1 --> n7
  n2 --> n0
  n3 --> n4
  n3 --> n5
  n4 --> n6
  n6 --> n7
  n5 --> n7
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `corner_frees`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Real.pi_pos")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("lap"):::definition
  n4("level"):::definition
  n5("onto"):::definition
  n6["triangular_sum"]:::proved
  n7("water"):::definition
  n8("Well"):::definition
  n9("below"):::definition
  n10["energy_squares"]:::proved
  n11["mem_level"]:::proved
  n12["onto_sum"]:::proved
  n13["Well.test"]:::proved
  n14["level_weight"]:::proved
  n15["level_shift"]:::proved
  n16["level_shift_all"]:::proved
  n17["level_card"]:::proved
  n18["level_step"]:::proved
  n19["water_cost"]:::proved
  n20["corner_frees"]:::proved
  n0 --> n6
  n0 --> n10
  n0 --> n11
  n0 --> n12
  n0 --> n13
  n2 --> n1
  n1 --> n20
  n2 --> n0
  n3 --> n8
  n4 --> n9
  n3 --> n10
  n4 --> n11
  n5 --> n12
  n8 --> n13
  n11 --> n14
  n11 --> n15
  n12 --> n15
  n15 --> n16
  n16 --> n17
  n14 --> n17
  n17 --> n18
  n7 --> n18
  n17 --> n19
  n7 --> n19
  n13 --> n20
  n9 --> n20
  n10 --> n20
  n18 --> n20
  n6 --> n20
  n19 --> n20
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `flat_traps`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Real.pi_pos<br/>Real.tendsto_sum_range_one_div_nat_succ_atTop")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("lap"):::definition
  n4("Well"):::definition
  n5["energy_squares"]:::proved
  n6["lap_add_smul"]:::proved
  n7["lap_selfadjoint"]:::proved
  n8["Well.test"]:::proved
  n9["layers_deepen"]:::proved
  n10["flat_traps"]:::proved
  n0 --> n5
  n0 --> n6
  n0 --> n7
  n0 --> n8
  n2 --> n1
  n1 --> n10
  n2 --> n0
  n3 --> n4
  n3 --> n5
  n3 --> n6
  n3 --> n7
  n4 --> n8
  n8 --> n9
  n5 --> n9
  n6 --> n9
  n7 --> n9
  n9 --> n10
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## Full gravity

### `FullGravity.full_gravity`

```mermaid
flowchart BT
  n0[("Filter.Eventually.self_of_nhds<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.fun_sum<br/>HasDerivAt.mul<br/>HasDerivAt.unique<br/>hasDerivAt_const")]:::base
  n1[("AddGroup.continuousConstSMul_int<br/>Differentiable.const_smul<br/>Differentiable.fun_finsetProd<br/>Differentiable.fun_sum")]:::base
  n2[("Algebra and logic<br/>(Mathlib)")]:::base
  n3[("Differentiable.const_add<br/>Differentiable.fun_pow<br/>differentiable_const<br/>differentiable_id")]:::base
  n4[("Differentiable.div_const<br/>Differentiable.neg<br/>differentiable_const")]:::base
  n5[("HasDerivAt.mul<br/>HasDerivAt.sum")]:::base
  n6[("HasDerivAt.add<br/>HasDerivAt.div_const<br/>HasDerivAt.unique<br/>Real.pi_pos")]:::base
  n7[("Real.sqrt_lt_sqrt<br/>Real.sqrt_pos<br/>Real.sqrt_sq_eq_abs")]:::base
  n8[("Continuous.comp'<br/>Continuous.div_const<br/>Continuous.fun_pow<br/>Continuous.matrix_adjugate<br/>Continuous.matrix_det<br/>Continuous.matrix_elem<br/>and 9 more")]:::base
  n9[("DifferentiableAt.comp<br/>DifferentiableAt.div<br/>DifferentiableAt.mul<br/>DifferentiableAt.sqrt<br/>Real.differentiableAt_arccos<br/>Real.sqrt_pos")]:::base
  n10[("Continuous.continuousAt<br/>ContinuousAt.eventually_lt<br/>Differentiable.continuous<br/>DifferentiableAt.div<br/>DifferentiableAt.hasDerivAt<br/>DifferentiableAt.mul<br/>and 13 more")]:::base
  n11[("DifferentiableAt.hasDerivAt<br/>HasDerivAt.const_sub<br/>HasDerivAt.div_const<br/>HasDerivAt.fun_sum<br/>hasDerivAt_const")]:::base
  n12[("Real.sqrt_div'<br/>Real.sqrt_mul<br/>Real.sqrt_pos<br/>Real.sqrt_sq")]:::base
  n13[("Differentiable.div_const<br/>Differentiable.fun_sum<br/>Differentiable.pow<br/>Differentiable.sub<br/>DifferentiableAt.div_const<br/>DifferentiableAt.sqrt")]:::base
  n14[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n15("FullGravity.SolidWith"):::definition
  n16["FullGravity.closing_costs_nothing"]:::proved
  n17["FullGravity.det_smooth"]:::proved
  n18["FullGravity.jacobi_last"]:::proved
  n19("FullGravity.nine"):::definition
  n20("FullGravity.split"):::definition
  n21("FullGravity.sq"):::definition
  n22("FullGravity.table"):::definition
  n23("FullGravity.tri"):::definition
  n24("Matrix.toBlocks₁₁"):::definition
  n25("Regge4"):::definition
  n26("FullGravity.Hinge"):::definition
  n27("FullGravity.area16"):::definition
  n28("FullGravity.block"):::definition
  n29("FullGravity.heron3"):::definition
  n30("FullGravity.room"):::definition
  n31["FullGravity.split_inr"]:::proved
  n32["FullGravity.sq_smooth"]:::proved
  n33["FullGravity.sq_symm"]:::proved
  n34["FullGravity.table_smooth"]:::proved
  n35["FullGravity.table_symm"]:::proved
  n36("FullGravity.wall"):::definition
  n37("Regge4.action"):::definition
  n38("FullGravity.angle"):::definition
  n39["FullGravity.block_diag"]:::proved
  n40["FullGravity.corner_det"]:::proved
  n41["FullGravity.room_eq"]:::proved
  n42["FullGravity.wall_perm"]:::proved
  n43["FullGravity.walls_close"]:::proved
  n44["regge_eom"]:::proved
  n45["FullGravity.block_symm"]:::proved
  n46["FullGravity.corner_table"]:::proved
  n47["FullGravity.wall_symm"]:::proved
  n48["regge_einstein"]:::proved
  n49("FullGravity.Solid"):::definition
  n50("FullGravity.hingeArea"):::definition
  n51["FullGravity.wall_smooth"]:::proved
  n52["FullGravity.angle_bounds"]:::proved
  n53["FullGravity.tri_area"]:::proved
  n54("FullGravity.missing"):::definition
  n55("FullGravity.Real4"):::definition
  n56["FullGravity.real4_open"]:::proved
  n57["FullGravity.angle_smooth"]:::proved
  n58["FullGravity.area_last"]:::proved
  n59["FullGravity.hinge_area"]:::proved
  n60["FullGravity.schlafli_block"]:::proved
  n61["FullGravity.angle_moves"]:::proved
  n62["FullGravity.room_area"]:::proved
  n63["FullGravity.missing_moves"]:::proved
  n64["FullGravity.tri_area_pos"]:::proved
  n65["FullGravity.tri_hingeArea"]:::proved
  n66["FullGravity.hingeArea_smooth"]:::proved
  n67["FullGravity.schlafli_truss"]:::proved
  n68("FullGravity.trussGravity"):::definition
  n69["FullGravity.full_gravity"]:::proved
  n14 --> n0
  n0 --> n16
  n14 --> n1
  n1 --> n17
  n2 --> n18
  n2 --> n31
  n14 --> n3
  n3 --> n32
  n2 --> n33
  n14 --> n4
  n4 --> n34
  n2 --> n35
  n2 --> n39
  n2 --> n40
  n2 --> n41
  n2 --> n42
  n2 --> n43
  n14 --> n5
  n5 --> n44
  n2 --> n46
  n14 --> n6
  n6 --> n48
  n14 --> n7
  n7 --> n52
  n2 --> n53
  n14 --> n8
  n8 --> n56
  n14 --> n9
  n9 --> n57
  n14 --> n10
  n10 --> n60
  n14 --> n11
  n11 --> n63
  n14 --> n12
  n12 --> n65
  n14 --> n13
  n13 --> n66
  n14 --> n2
  n23 --> n26
  n22 --> n27
  n21 --> n28
  n22 --> n29
  n22 --> n30
  n20 --> n31
  n21 --> n32
  n21 --> n33
  n22 --> n34
  n22 --> n35
  n22 --> n36
  n25 --> n37
  n36 --> n38
  n28 --> n39
  n29 --> n40
  n30 --> n41
  n36 --> n42
  n36 --> n43
  n37 --> n44
  n28 --> n45
  n33 --> n45
  n20 --> n46
  n22 --> n46
  n24 --> n46
  n35 --> n47
  n36 --> n47
  n44 --> n48
  n15 --> n49
  n30 --> n49
  n36 --> n49
  n27 --> n50
  n19 --> n50
  n21 --> n50
  n17 --> n51
  n34 --> n51
  n36 --> n51
  n49 --> n52
  n27 --> n53
  n28 --> n53
  n23 --> n53
  n38 --> n54
  n28 --> n54
  n23 --> n54
  n49 --> n55
  n28 --> n55
  n55 --> n56
  n38 --> n57
  n52 --> n57
  n51 --> n57
  n40 --> n58
  n46 --> n58
  n18 --> n58
  n31 --> n58
  n47 --> n58
  n27 --> n59
  n58 --> n59
  n42 --> n59
  n38 --> n60
  n52 --> n60
  n16 --> n60
  n51 --> n60
  n47 --> n60
  n43 --> n60
  n55 --> n61
  n57 --> n61
  n32 --> n61
  n59 --> n62
  n41 --> n62
  n61 --> n63
  n54 --> n63
  n49 --> n64
  n39 --> n64
  n45 --> n64
  n62 --> n64
  n53 --> n64
  n49 --> n65
  n39 --> n65
  n45 --> n65
  n50 --> n65
  n62 --> n65
  n53 --> n65
  n26 --> n66
  n55 --> n66
  n50 --> n66
  n32 --> n66
  n64 --> n66
  n26 --> n67
  n55 --> n67
  n60 --> n67
  n32 --> n67
  n65 --> n67
  n66 --> n68
  n63 --> n68
  n56 --> n68
  n67 --> n68
  n25 --> n68
  n68 --> n69
  n48 --> n69
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `FullGravity.schlafli_truss`

```mermaid
flowchart BT
  n0[("Filter.Eventually.self_of_nhds<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.fun_sum<br/>HasDerivAt.mul<br/>HasDerivAt.unique<br/>hasDerivAt_const")]:::base
  n1[("AddGroup.continuousConstSMul_int<br/>Differentiable.const_smul<br/>Differentiable.fun_finsetProd<br/>Differentiable.fun_sum")]:::base
  n2[("Algebra and logic<br/>(Mathlib)")]:::base
  n3[("Differentiable.const_add<br/>Differentiable.fun_pow<br/>differentiable_const<br/>differentiable_id")]:::base
  n4[("Differentiable.div_const<br/>Differentiable.neg<br/>differentiable_const")]:::base
  n5[("Real.sqrt_lt_sqrt<br/>Real.sqrt_pos<br/>Real.sqrt_sq_eq_abs")]:::base
  n6[("Continuous.continuousAt<br/>ContinuousAt.eventually_lt<br/>Differentiable.continuous<br/>DifferentiableAt.div<br/>DifferentiableAt.hasDerivAt<br/>DifferentiableAt.mul<br/>and 13 more")]:::base
  n7[("Real.sqrt_div'<br/>Real.sqrt_mul<br/>Real.sqrt_pos<br/>Real.sqrt_sq")]:::base
  n8[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n9("FullGravity.SolidWith"):::definition
  n10["FullGravity.closing_costs_nothing"]:::proved
  n11["FullGravity.det_smooth"]:::proved
  n12["FullGravity.jacobi_last"]:::proved
  n13("FullGravity.nine"):::definition
  n14("FullGravity.split"):::definition
  n15("FullGravity.sq"):::definition
  n16("FullGravity.table"):::definition
  n17("FullGravity.tri"):::definition
  n18("Matrix.toBlocks₁₁"):::definition
  n19("FullGravity.Hinge"):::definition
  n20("FullGravity.area16"):::definition
  n21("FullGravity.block"):::definition
  n22("FullGravity.heron3"):::definition
  n23("FullGravity.room"):::definition
  n24["FullGravity.split_inr"]:::proved
  n25["FullGravity.sq_smooth"]:::proved
  n26["FullGravity.sq_symm"]:::proved
  n27["FullGravity.table_smooth"]:::proved
  n28["FullGravity.table_symm"]:::proved
  n29("FullGravity.wall"):::definition
  n30("FullGravity.angle"):::definition
  n31["FullGravity.block_diag"]:::proved
  n32["FullGravity.corner_det"]:::proved
  n33["FullGravity.room_eq"]:::proved
  n34["FullGravity.wall_perm"]:::proved
  n35["FullGravity.walls_close"]:::proved
  n36["FullGravity.block_symm"]:::proved
  n37["FullGravity.corner_table"]:::proved
  n38["FullGravity.wall_symm"]:::proved
  n39("FullGravity.Solid"):::definition
  n40("FullGravity.hingeArea"):::definition
  n41["FullGravity.wall_smooth"]:::proved
  n42["FullGravity.angle_bounds"]:::proved
  n43["FullGravity.tri_area"]:::proved
  n44("FullGravity.Real4"):::definition
  n45["FullGravity.area_last"]:::proved
  n46["FullGravity.hinge_area"]:::proved
  n47["FullGravity.schlafli_block"]:::proved
  n48["FullGravity.room_area"]:::proved
  n49["FullGravity.tri_hingeArea"]:::proved
  n50["FullGravity.schlafli_truss"]:::proved
  n8 --> n0
  n0 --> n10
  n8 --> n1
  n1 --> n11
  n2 --> n12
  n2 --> n24
  n8 --> n3
  n3 --> n25
  n2 --> n26
  n8 --> n4
  n4 --> n27
  n2 --> n28
  n2 --> n31
  n2 --> n32
  n2 --> n33
  n2 --> n34
  n2 --> n35
  n2 --> n37
  n8 --> n5
  n5 --> n42
  n2 --> n43
  n8 --> n6
  n6 --> n47
  n8 --> n7
  n7 --> n49
  n8 --> n2
  n17 --> n19
  n16 --> n20
  n15 --> n21
  n16 --> n22
  n16 --> n23
  n14 --> n24
  n15 --> n25
  n15 --> n26
  n16 --> n27
  n16 --> n28
  n16 --> n29
  n29 --> n30
  n21 --> n31
  n22 --> n32
  n23 --> n33
  n29 --> n34
  n29 --> n35
  n21 --> n36
  n26 --> n36
  n14 --> n37
  n16 --> n37
  n18 --> n37
  n28 --> n38
  n29 --> n38
  n9 --> n39
  n23 --> n39
  n29 --> n39
  n20 --> n40
  n13 --> n40
  n15 --> n40
  n11 --> n41
  n27 --> n41
  n29 --> n41
  n39 --> n42
  n20 --> n43
  n21 --> n43
  n17 --> n43
  n39 --> n44
  n21 --> n44
  n32 --> n45
  n37 --> n45
  n12 --> n45
  n24 --> n45
  n38 --> n45
  n20 --> n46
  n45 --> n46
  n34 --> n46
  n30 --> n47
  n42 --> n47
  n10 --> n47
  n41 --> n47
  n38 --> n47
  n35 --> n47
  n46 --> n48
  n33 --> n48
  n39 --> n49
  n31 --> n49
  n36 --> n49
  n40 --> n49
  n48 --> n49
  n43 --> n49
  n19 --> n50
  n44 --> n50
  n47 --> n50
  n25 --> n50
  n49 --> n50
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `FullGravity.every_truss_exists`

```mermaid
flowchart BT
  n0[("Filter.Eventually.self_of_nhds<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.fun_sum<br/>HasDerivAt.mul<br/>HasDerivAt.unique<br/>hasDerivAt_const")]:::base
  n1[("AddGroup.continuousConstSMul_int<br/>Differentiable.const_smul<br/>Differentiable.fun_finsetProd<br/>Differentiable.fun_sum")]:::base
  n2[("Algebra and logic<br/>(Mathlib)")]:::base
  n3[("Differentiable.const_add<br/>Differentiable.fun_pow<br/>differentiable_const<br/>differentiable_id")]:::base
  n4[("Differentiable.div_const<br/>Differentiable.neg<br/>differentiable_const")]:::base
  n5[("Real.sqrt_lt_sqrt<br/>Real.sqrt_pos<br/>Real.sqrt_sq_eq_abs")]:::base
  n6[("Continuous.comp'<br/>Continuous.div_const<br/>Continuous.fun_pow<br/>Continuous.matrix_adjugate<br/>Continuous.matrix_det<br/>Continuous.matrix_elem<br/>and 9 more")]:::base
  n7[("DifferentiableAt.comp<br/>DifferentiableAt.div<br/>DifferentiableAt.mul<br/>DifferentiableAt.sqrt<br/>Real.differentiableAt_arccos<br/>Real.sqrt_pos")]:::base
  n8[("Continuous.continuousAt<br/>ContinuousAt.eventually_lt<br/>Differentiable.continuous<br/>DifferentiableAt.div<br/>DifferentiableAt.hasDerivAt<br/>DifferentiableAt.mul<br/>and 13 more")]:::base
  n9[("DifferentiableAt.hasDerivAt<br/>HasDerivAt.const_sub<br/>HasDerivAt.div_const<br/>HasDerivAt.fun_sum<br/>hasDerivAt_const")]:::base
  n10[("Real.sqrt_div'<br/>Real.sqrt_mul<br/>Real.sqrt_pos<br/>Real.sqrt_sq")]:::base
  n11[("Differentiable.div_const<br/>Differentiable.fun_sum<br/>Differentiable.pow<br/>Differentiable.sub<br/>DifferentiableAt.div_const<br/>DifferentiableAt.sqrt")]:::base
  n12[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n13("FullGravity.SolidWith"):::definition
  n14["FullGravity.closing_costs_nothing"]:::proved
  n15["FullGravity.det_smooth"]:::proved
  n16["FullGravity.jacobi_last"]:::proved
  n17("FullGravity.nine"):::definition
  n18("FullGravity.split"):::definition
  n19("FullGravity.sq"):::definition
  n20("FullGravity.table"):::definition
  n21("FullGravity.tri"):::definition
  n22("Matrix.toBlocks₁₁"):::definition
  n23("Regge4"):::definition
  n24("FullGravity.Hinge"):::definition
  n25("FullGravity.area16"):::definition
  n26("FullGravity.block"):::definition
  n27("FullGravity.heron3"):::definition
  n28("FullGravity.room"):::definition
  n29["FullGravity.split_inr"]:::proved
  n30["FullGravity.sq_smooth"]:::proved
  n31["FullGravity.sq_symm"]:::proved
  n32["FullGravity.table_smooth"]:::proved
  n33["FullGravity.table_symm"]:::proved
  n34("FullGravity.wall"):::definition
  n35("FullGravity.angle"):::definition
  n36["FullGravity.block_diag"]:::proved
  n37["FullGravity.corner_det"]:::proved
  n38["FullGravity.room_eq"]:::proved
  n39["FullGravity.wall_perm"]:::proved
  n40["FullGravity.walls_close"]:::proved
  n41["FullGravity.block_symm"]:::proved
  n42["FullGravity.corner_table"]:::proved
  n43["FullGravity.wall_symm"]:::proved
  n44("FullGravity.Solid"):::definition
  n45("FullGravity.hingeArea"):::definition
  n46["FullGravity.wall_smooth"]:::proved
  n47["FullGravity.angle_bounds"]:::proved
  n48["FullGravity.tri_area"]:::proved
  n49["FullGravity.equal_struts_solid"]:::proved
  n50("FullGravity.missing"):::definition
  n51("FullGravity.Real4"):::definition
  n52["FullGravity.real4_open"]:::proved
  n53["FullGravity.angle_smooth"]:::proved
  n54["FullGravity.area_last"]:::proved
  n55["FullGravity.hinge_area"]:::proved
  n56["FullGravity.schlafli_block"]:::proved
  n57["FullGravity.angle_moves"]:::proved
  n58["FullGravity.room_area"]:::proved
  n59["FullGravity.missing_moves"]:::proved
  n60["FullGravity.tri_area_pos"]:::proved
  n61["FullGravity.tri_hingeArea"]:::proved
  n62["FullGravity.hingeArea_smooth"]:::proved
  n63["FullGravity.schlafli_truss"]:::proved
  n64("FullGravity.trussGravity"):::definition
  n65["FullGravity.every_truss_exists"]:::proved
  n12 --> n0
  n0 --> n14
  n12 --> n1
  n1 --> n15
  n2 --> n16
  n2 --> n29
  n12 --> n3
  n3 --> n30
  n2 --> n31
  n12 --> n4
  n4 --> n32
  n2 --> n33
  n2 --> n36
  n2 --> n37
  n2 --> n38
  n2 --> n39
  n2 --> n40
  n2 --> n42
  n12 --> n5
  n5 --> n47
  n2 --> n48
  n12 --> n6
  n6 --> n52
  n12 --> n7
  n7 --> n53
  n12 --> n8
  n8 --> n56
  n12 --> n9
  n9 --> n59
  n12 --> n10
  n10 --> n61
  n12 --> n11
  n11 --> n62
  n12 --> n2
  n21 --> n24
  n20 --> n25
  n19 --> n26
  n20 --> n27
  n20 --> n28
  n18 --> n29
  n19 --> n30
  n19 --> n31
  n20 --> n32
  n20 --> n33
  n20 --> n34
  n34 --> n35
  n26 --> n36
  n27 --> n37
  n28 --> n38
  n34 --> n39
  n34 --> n40
  n26 --> n41
  n31 --> n41
  n18 --> n42
  n20 --> n42
  n22 --> n42
  n33 --> n43
  n34 --> n43
  n13 --> n44
  n28 --> n44
  n34 --> n44
  n25 --> n45
  n17 --> n45
  n19 --> n45
  n15 --> n46
  n32 --> n46
  n34 --> n46
  n44 --> n47
  n25 --> n48
  n26 --> n48
  n21 --> n48
  n44 --> n49
  n38 --> n49
  n35 --> n50
  n26 --> n50
  n21 --> n50
  n44 --> n51
  n26 --> n51
  n51 --> n52
  n35 --> n53
  n47 --> n53
  n46 --> n53
  n37 --> n54
  n42 --> n54
  n16 --> n54
  n29 --> n54
  n43 --> n54
  n25 --> n55
  n54 --> n55
  n39 --> n55
  n35 --> n56
  n47 --> n56
  n14 --> n56
  n46 --> n56
  n43 --> n56
  n40 --> n56
  n51 --> n57
  n53 --> n57
  n30 --> n57
  n55 --> n58
  n38 --> n58
  n57 --> n59
  n50 --> n59
  n44 --> n60
  n36 --> n60
  n41 --> n60
  n58 --> n60
  n48 --> n60
  n44 --> n61
  n36 --> n61
  n41 --> n61
  n45 --> n61
  n58 --> n61
  n48 --> n61
  n24 --> n62
  n51 --> n62
  n45 --> n62
  n30 --> n62
  n60 --> n62
  n24 --> n63
  n51 --> n63
  n56 --> n63
  n30 --> n63
  n61 --> n63
  n62 --> n64
  n59 --> n64
  n52 --> n64
  n63 --> n64
  n23 --> n64
  n49 --> n65
  n64 --> n65
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `FullGravity.tip_is_finite`

```mermaid
flowchart BT
  n0[("Real.sqrt_lt_sqrt<br/>Real.sqrt_pos<br/>Real.sqrt_sq_eq_abs")]:::base
  n1[("Real.arccos_lt_arccos<br/>Real.arccos_neg_one<br/>Real.arccos_pos")]:::base
  n2[("Real.pi_pos")]:::base
  n3[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n4("FullGravity.SolidWith"):::definition
  n5("FullGravity.sq"):::definition
  n6("FullGravity.table"):::definition
  n7("FullGravity.tri"):::definition
  n8("FullGravity.Hinge"):::definition
  n9("FullGravity.block"):::definition
  n10("FullGravity.room"):::definition
  n11("FullGravity.wall"):::definition
  n12("FullGravity.angle"):::definition
  n13("FullGravity.Solid"):::definition
  n14["FullGravity.angle_bounds"]:::proved
  n15("FullGravity.missing"):::definition
  n16("FullGravity.Real4"):::definition
  n17["FullGravity.angle_range"]:::proved
  n18["FullGravity.tip_is_finite"]:::proved
  n3 --> n0
  n0 --> n14
  n3 --> n1
  n1 --> n17
  n3 --> n2
  n2 --> n18
  n7 --> n8
  n5 --> n9
  n6 --> n10
  n6 --> n11
  n11 --> n12
  n4 --> n13
  n10 --> n13
  n11 --> n13
  n13 --> n14
  n12 --> n15
  n9 --> n15
  n7 --> n15
  n13 --> n16
  n9 --> n16
  n12 --> n17
  n14 --> n17
  n8 --> n18
  n16 --> n18
  n17 --> n18
  n15 --> n18
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `FullGravity.einstein_from_light`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Real.sq_sqrt<br/>Real.sqrt_pos")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("FullGravity.IsLight"):::definition
  n4("FullGravity.flat"):::definition
  n5("FullGravity.nine"):::definition
  n6("Node"):::definition
  n7("lightWeights"):::definition
  n8("stretch"):::definition
  n9("ahead"):::definition
  n10("back"):::definition
  n11("step"):::definition
  n12("aheadL"):::definition
  n13["ahead_comm"]:::proved
  n14("backL"):::definition
  n15["back_comm"]:::proved
  n16("backward"):::definition
  n17("onward"):::definition
  n18["FullGravity.nine_are_light"]:::proved
  n19["back_ahead"]:::proved
  n20("netFlow"):::definition
  n21("total"):::definition
  n22["FullGravity.nine_light_struts"]:::proved
  n23["FullGravity.same_everywhere"]:::proved
  n24["aheadL_comm"]:::proved
  n25["backL_comm"]:::proved
  n26("wave"):::definition
  n27["backL_aheadL"]:::proved
  n28["wave_eq"]:::proved
  n29["FullGravity.light_decides"]:::proved
  n30["backL_onward"]:::proved
  n31("knot"):::definition
  n32["wave_aheadL"]:::proved
  n33["wave_backL"]:::proved
  n34("bend"):::definition
  n35["FullGravity.bend_symm"]:::proved
  n36["bend_conserved"]:::proved
  n37["FullGravity.einstein_from_light"]:::proved
  n0 --> n13
  n0 --> n15
  n0 --> n18
  n0 --> n19
  n0 --> n22
  n0 --> n23
  n0 --> n28
  n2 --> n1
  n1 --> n29
  n0 --> n30
  n2 --> n0
  n6 --> n9
  n6 --> n10
  n6 --> n11
  n9 --> n12
  n9 --> n13
  n10 --> n14
  n10 --> n15
  n11 --> n16
  n11 --> n17
  n3 --> n18
  n5 --> n18
  n7 --> n18
  n9 --> n19
  n10 --> n19
  n14 --> n20
  n16 --> n21
  n4 --> n22
  n5 --> n22
  n7 --> n22
  n8 --> n22
  n14 --> n23
  n11 --> n23
  n12 --> n24
  n13 --> n24
  n14 --> n25
  n15 --> n25
  n12 --> n26
  n14 --> n26
  n12 --> n27
  n14 --> n27
  n19 --> n27
  n26 --> n28
  n18 --> n29
  n22 --> n29
  n12 --> n30
  n14 --> n30
  n17 --> n30
  n20 --> n31
  n21 --> n31
  n26 --> n31
  n24 --> n32
  n27 --> n32
  n28 --> n32
  n27 --> n33
  n25 --> n33
  n28 --> n33
  n31 --> n34
  n17 --> n34
  n24 --> n35
  n34 --> n35
  n30 --> n36
  n34 --> n36
  n32 --> n36
  n33 --> n36
  n35 --> n37
  n29 --> n37
  n23 --> n37
  n36 --> n37
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `FullGravity.eight_are_not_enough`

```mermaid
flowchart BT
  n0[("FiniteDimensional.rclike_to_real")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("FullGravity.flat"):::definition
  n3("FullGravity.slot"):::definition
  n4("lightWeights"):::definition
  n5("stretch"):::definition
  n6["FullGravity.eight_are_not_enough"]:::proved
  n1 --> n0
  n0 --> n6
  n2 --> n6
  n3 --> n6
  n4 --> n6
  n5 --> n6
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## Time, smooth space and the action

### `SpacetimeGravity.full_gravity_in_time`

```mermaid
flowchart BT
  n0[("Filter.Eventually.self_of_nhds<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.fun_sum<br/>HasDerivAt.mul<br/>HasDerivAt.unique<br/>hasDerivAt_const")]:::base
  n1[("AddGroup.continuousConstSMul_int<br/>Differentiable.const_smul<br/>Differentiable.fun_finsetProd<br/>Differentiable.fun_sum")]:::base
  n2[("Algebra and logic<br/>(Mathlib)")]:::base
  n3[("Differentiable.div_const<br/>Differentiable.neg<br/>differentiable_const")]:::base
  n4[("Differentiable.const_add<br/>differentiable_const<br/>differentiable_id")]:::base
  n5[("ContinuousAt.eventually_lt<br/>ContinuousAt.pow<br/>HasDerivAt.comp<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.const_add<br/>and 8 more")]:::base
  n6[("HasDerivAt.mul<br/>HasDerivAt.sum")]:::base
  n7[("HasDerivAt.add<br/>HasDerivAt.div_const<br/>HasDerivAt.unique<br/>Real.pi_pos")]:::base
  n8[("Differentiable.div_const<br/>Differentiable.fun_sum<br/>Differentiable.pow<br/>Differentiable.sub")]:::base
  n9[("Continuous.div_const<br/>Continuous.matrix_adjugate<br/>Continuous.matrix_det<br/>Continuous.matrix_elem<br/>Continuous.mul<br/>Continuous.neg<br/>and 7 more")]:::base
  n10[("DifferentiableAt.abs<br/>DifferentiableAt.continuousAt<br/>DifferentiableAt.div<br/>DifferentiableAt.hasDerivAt<br/>DifferentiableAt.mul<br/>DifferentiableAt.sqrt<br/>and 1 more")]:::base
  n11[("Continuous.continuousAt<br/>ContinuousAt.eventually_lt<br/>ContinuousAt.eventually_ne<br/>Differentiable.continuous<br/>DifferentiableAt.abs<br/>DifferentiableAt.div<br/>and 10 more")]:::base
  n12[("HasDerivAt.differentiableAt")]:::base
  n13[("Real.sqrt_div'<br/>Real.sqrt_mul<br/>Real.sqrt_pos<br/>Real.sqrt_sq")]:::base
  n14[("DifferentiableAt.abs<br/>DifferentiableAt.div_const<br/>DifferentiableAt.sqrt")]:::base
  n15[("Continuous.continuousAt<br/>ContinuousAt.eventually_lt<br/>Differentiable.continuous<br/>DifferentiableAt.hasDerivAt<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.div_const<br/>and 4 more")]:::base
  n16[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n17["FullGravity.closing_costs_nothing"]:::proved
  n18["FullGravity.det_smooth"]:::proved
  n19["FullGravity.jacobi_last"]:::proved
  n20("FullGravity.split"):::definition
  n21("FullGravity.table"):::definition
  n22("FullGravity.tri"):::definition
  n23("Matrix.toBlocks₁₁"):::definition
  n24("Regge4"):::definition
  n25("SpacetimeGravity.SolidWith"):::definition
  n26("SpacetimeGravity.gap"):::definition
  n27("SpacetimeGravity.turn"):::definition
  n28("FullGravity.Hinge"):::definition
  n29("FullGravity.area16"):::definition
  n30("FullGravity.heron3"):::definition
  n31("FullGravity.room"):::definition
  n32["FullGravity.split_inr"]:::proved
  n33["FullGravity.table_smooth"]:::proved
  n34["FullGravity.table_symm"]:::proved
  n35("FullGravity.wall"):::definition
  n36("Regge4.action"):::definition
  n37("SpacetimeGravity.block"):::definition
  n38["SpacetimeGravity.gap_smooth"]:::proved
  n39["SpacetimeGravity.gap_symm"]:::proved
  n40["SpacetimeGravity.turn_moves"]:::proved
  n41["FullGravity.corner_det"]:::proved
  n42["FullGravity.room_eq"]:::proved
  n43["FullGravity.wall_perm"]:::proved
  n44["FullGravity.walls_close"]:::proved
  n45["SpacetimeGravity.block_diag"]:::proved
  n46["regge_eom"]:::proved
  n47["FullGravity.corner_table"]:::proved
  n48["FullGravity.wall_symm"]:::proved
  n49("SpacetimeGravity.angle"):::definition
  n50["SpacetimeGravity.block_symm"]:::proved
  n51("SpacetimeGravity.hingeArea"):::definition
  n52["regge_einstein"]:::proved
  n53["FullGravity.wall_smooth"]:::proved
  n54("SpacetimeGravity.Solid"):::definition
  n55["SpacetimeGravity.area_smooth"]:::proved
  n56("SpacetimeGravity.whole"):::definition
  n57["SpacetimeGravity.tri_area"]:::proved
  n58("SpacetimeGravity.Real31"):::definition
  n59["SpacetimeGravity.real31_open"]:::proved
  n60("SpacetimeGravity.missing"):::definition
  n61["FullGravity.area_last"]:::proved
  n62["SpacetimeGravity.angle_moves"]:::proved
  n63["FullGravity.hinge_area"]:::proved
  n64["SpacetimeGravity.schlafli_block"]:::proved
  n65["SpacetimeGravity.turn_changes"]:::proved
  n66["SpacetimeGravity.tri_room"]:::proved
  n67["SpacetimeGravity.tri_area_ne"]:::proved
  n68["SpacetimeGravity.tri_hingeArea"]:::proved
  n69["SpacetimeGravity.hingeArea_smooth"]:::proved
  n70["SpacetimeGravity.missing_moves"]:::proved
  n71["SpacetimeGravity.schlafli_truss"]:::proved
  n72("SpacetimeGravity.trussSpacetime"):::definition
  n73["SpacetimeGravity.full_gravity_in_time"]:::proved
  n16 --> n0
  n0 --> n17
  n16 --> n1
  n1 --> n18
  n2 --> n19
  n2 --> n32
  n16 --> n3
  n3 --> n33
  n2 --> n34
  n16 --> n4
  n4 --> n38
  n2 --> n39
  n16 --> n5
  n5 --> n40
  n2 --> n41
  n2 --> n42
  n2 --> n43
  n2 --> n44
  n2 --> n45
  n16 --> n6
  n6 --> n46
  n2 --> n47
  n16 --> n7
  n7 --> n52
  n16 --> n8
  n8 --> n55
  n2 --> n57
  n16 --> n9
  n9 --> n59
  n16 --> n10
  n10 --> n62
  n16 --> n11
  n11 --> n64
  n16 --> n12
  n12 --> n65
  n16 --> n13
  n13 --> n68
  n16 --> n14
  n14 --> n69
  n16 --> n15
  n15 --> n70
  n16 --> n2
  n22 --> n28
  n21 --> n29
  n21 --> n30
  n21 --> n31
  n20 --> n32
  n21 --> n33
  n21 --> n34
  n21 --> n35
  n24 --> n36
  n26 --> n37
  n26 --> n38
  n26 --> n39
  n27 --> n40
  n30 --> n41
  n31 --> n42
  n35 --> n43
  n35 --> n44
  n37 --> n45
  n36 --> n46
  n20 --> n47
  n21 --> n47
  n23 --> n47
  n34 --> n48
  n35 --> n48
  n35 --> n49
  n27 --> n49
  n37 --> n50
  n39 --> n50
  n29 --> n51
  n26 --> n51
  n46 --> n52
  n18 --> n53
  n33 --> n53
  n35 --> n53
  n31 --> n54
  n35 --> n54
  n25 --> n54
  n29 --> n55
  n38 --> n55
  n29 --> n56
  n26 --> n56
  n27 --> n56
  n29 --> n57
  n22 --> n57
  n37 --> n57
  n54 --> n58
  n37 --> n58
  n58 --> n59
  n22 --> n60
  n49 --> n60
  n37 --> n60
  n56 --> n60
  n41 --> n61
  n47 --> n61
  n19 --> n61
  n32 --> n61
  n48 --> n61
  n53 --> n62
  n54 --> n62
  n49 --> n62
  n40 --> n62
  n29 --> n63
  n61 --> n63
  n43 --> n63
  n17 --> n64
  n48 --> n64
  n44 --> n64
  n62 --> n64
  n58 --> n65
  n62 --> n65
  n38 --> n65
  n63 --> n66
  n42 --> n66
  n54 --> n66
  n45 --> n66
  n50 --> n66
  n57 --> n66
  n66 --> n67
  n51 --> n68
  n66 --> n68
  n28 --> n69
  n58 --> n69
  n55 --> n69
  n51 --> n69
  n67 --> n69
  n28 --> n70
  n55 --> n70
  n60 --> n70
  n67 --> n70
  n65 --> n70
  n28 --> n71
  n58 --> n71
  n38 --> n71
  n64 --> n71
  n68 --> n71
  n24 --> n72
  n69 --> n72
  n70 --> n72
  n59 --> n72
  n71 --> n72
  n72 --> n73
  n52 --> n73
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `SpacetimeGravity.boosts_close`

```mermaid
flowchart BT
  n0[("Real.arcosh_cosh<br/>Real.arsinh_sinh<br/>Real.cosh_eq<br/>Real.cosh_neg<br/>Real.exp_log<br/>Real.exp_neg<br/>and 11 more")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("SpacetimeGravity.turn"):::definition
  n3["SpacetimeGravity.boost_is_difference"]:::proved
  n4["SpacetimeGravity.boosts_close"]:::proved
  n1 --> n0
  n0 --> n3
  n2 --> n3
  n3 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `SpacetimeGravity.sliced_truss_exists`

```mermaid
flowchart BT
  n0[("Filter.Eventually.self_of_nhds<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.fun_sum<br/>HasDerivAt.mul<br/>HasDerivAt.unique<br/>hasDerivAt_const")]:::base
  n1[("AddGroup.continuousConstSMul_int<br/>Differentiable.const_smul<br/>Differentiable.fun_finsetProd<br/>Differentiable.fun_sum")]:::base
  n2[("Algebra and logic<br/>(Mathlib)")]:::base
  n3[("Differentiable.div_const<br/>Differentiable.neg<br/>differentiable_const")]:::base
  n4[("Differentiable.const_add<br/>differentiable_const<br/>differentiable_id")]:::base
  n5[("ContinuousAt.eventually_lt<br/>ContinuousAt.pow<br/>HasDerivAt.comp<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.const_add<br/>and 8 more")]:::base
  n6[("Differentiable.div_const<br/>Differentiable.fun_sum<br/>Differentiable.pow<br/>Differentiable.sub")]:::base
  n7[("Continuous.div_const<br/>Continuous.matrix_adjugate<br/>Continuous.matrix_det<br/>Continuous.matrix_elem<br/>Continuous.mul<br/>Continuous.neg<br/>and 7 more")]:::base
  n8[("DifferentiableAt.abs<br/>DifferentiableAt.continuousAt<br/>DifferentiableAt.div<br/>DifferentiableAt.hasDerivAt<br/>DifferentiableAt.mul<br/>DifferentiableAt.sqrt<br/>and 1 more")]:::base
  n9[("Continuous.continuousAt<br/>ContinuousAt.eventually_lt<br/>ContinuousAt.eventually_ne<br/>Differentiable.continuous<br/>DifferentiableAt.abs<br/>DifferentiableAt.div<br/>and 10 more")]:::base
  n10[("HasDerivAt.differentiableAt")]:::base
  n11[("Real.sqrt_div'<br/>Real.sqrt_mul<br/>Real.sqrt_pos<br/>Real.sqrt_sq")]:::base
  n12[("DifferentiableAt.abs<br/>DifferentiableAt.div_const<br/>DifferentiableAt.sqrt")]:::base
  n13[("Continuous.continuousAt<br/>ContinuousAt.eventually_lt<br/>Differentiable.continuous<br/>DifferentiableAt.hasDerivAt<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.div_const<br/>and 4 more")]:::base
  n14[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n15["FullGravity.closing_costs_nothing"]:::proved
  n16["FullGravity.det_smooth"]:::proved
  n17["FullGravity.jacobi_last"]:::proved
  n18("FullGravity.split"):::definition
  n19("FullGravity.table"):::definition
  n20("FullGravity.tri"):::definition
  n21("Matrix.toBlocks₁₁"):::definition
  n22("Regge4"):::definition
  n23("SpacetimeGravity.SolidWith"):::definition
  n24["SpacetimeGravity.det_of_clear"]:::proved
  n25("SpacetimeGravity.gap"):::definition
  n26("SpacetimeGravity.mates"):::definition
  n27("SpacetimeGravity.side"):::definition
  n28("SpacetimeGravity.turn"):::definition
  n29("SpacetimeGravity.twoSlices"):::definition
  n30("FullGravity.Hinge"):::definition
  n31("FullGravity.area16"):::definition
  n32("FullGravity.heron3"):::definition
  n33("FullGravity.room"):::definition
  n34["FullGravity.split_inr"]:::proved
  n35["FullGravity.table_smooth"]:::proved
  n36["FullGravity.table_symm"]:::proved
  n37("FullGravity.wall"):::definition
  n38("SpacetimeGravity.block"):::definition
  n39("SpacetimeGravity.clear"):::definition
  n40("SpacetimeGravity.corners"):::definition
  n41["SpacetimeGravity.gap_smooth"]:::proved
  n42["SpacetimeGravity.gap_symm"]:::proved
  n43["SpacetimeGravity.side_sq"]:::proved
  n44["SpacetimeGravity.turn_moves"]:::proved
  n45("SpacetimeGravity.twoWalls"):::definition
  n46["FullGravity.corner_det"]:::proved
  n47["FullGravity.room_eq"]:::proved
  n48["FullGravity.wall_perm"]:::proved
  n49["FullGravity.walls_close"]:::proved
  n50["SpacetimeGravity.block_diag"]:::proved
  n51["SpacetimeGravity.two_walls_solid"]:::proved
  n52["FullGravity.corner_table"]:::proved
  n53["FullGravity.wall_symm"]:::proved
  n54("SpacetimeGravity.angle"):::definition
  n55["SpacetimeGravity.block_symm"]:::proved
  n56["SpacetimeGravity.corners_det"]:::proved
  n57("SpacetimeGravity.hingeArea"):::definition
  n58["FullGravity.wall_smooth"]:::proved
  n59("SpacetimeGravity.Solid"):::definition
  n60["SpacetimeGravity.area_smooth"]:::proved
  n61["SpacetimeGravity.slices_corner"]:::proved
  n62["SpacetimeGravity.two_slices_mul"]:::proved
  n63("SpacetimeGravity.whole"):::definition
  n64["SpacetimeGravity.tri_area"]:::proved
  n65["SpacetimeGravity.clear_works"]:::proved
  n66("SpacetimeGravity.Real31"):::definition
  n67["SpacetimeGravity.real31_open"]:::proved
  n68("SpacetimeGravity.missing"):::definition
  n69["SpacetimeGravity.two_slices_det_eq"]:::proved
  n70["FullGravity.area_last"]:::proved
  n71["SpacetimeGravity.angle_moves"]:::proved
  n72["SpacetimeGravity.two_slices_det"]:::proved
  n73["FullGravity.hinge_area"]:::proved
  n74["SpacetimeGravity.schlafli_block"]:::proved
  n75["SpacetimeGravity.turn_changes"]:::proved
  n76["SpacetimeGravity.two_slices_real"]:::proved
  n77["SpacetimeGravity.tri_room"]:::proved
  n78["SpacetimeGravity.tri_area_ne"]:::proved
  n79["SpacetimeGravity.tri_hingeArea"]:::proved
  n80["SpacetimeGravity.hingeArea_smooth"]:::proved
  n81["SpacetimeGravity.missing_moves"]:::proved
  n82["SpacetimeGravity.schlafli_truss"]:::proved
  n83("SpacetimeGravity.trussSpacetime"):::definition
  n84["SpacetimeGravity.sliced_truss_exists"]:::proved
  n14 --> n0
  n0 --> n15
  n14 --> n1
  n1 --> n16
  n2 --> n17
  n2 --> n24
  n2 --> n34
  n14 --> n3
  n3 --> n35
  n2 --> n36
  n14 --> n4
  n4 --> n41
  n2 --> n42
  n2 --> n43
  n14 --> n5
  n5 --> n44
  n2 --> n46
  n2 --> n47
  n2 --> n48
  n2 --> n49
  n2 --> n50
  n2 --> n51
  n2 --> n52
  n14 --> n6
  n6 --> n60
  n2 --> n62
  n2 --> n64
  n14 --> n7
  n7 --> n67
  n14 --> n8
  n8 --> n71
  n14 --> n9
  n9 --> n74
  n14 --> n10
  n10 --> n75
  n14 --> n11
  n11 --> n79
  n14 --> n12
  n12 --> n80
  n14 --> n13
  n13 --> n81
  n14 --> n2
  n20 --> n30
  n19 --> n31
  n19 --> n32
  n19 --> n33
  n18 --> n34
  n19 --> n35
  n19 --> n36
  n19 --> n37
  n25 --> n38
  n27 --> n39
  n27 --> n40
  n25 --> n41
  n25 --> n42
  n27 --> n43
  n28 --> n44
  n26 --> n45
  n32 --> n46
  n33 --> n47
  n37 --> n48
  n37 --> n49
  n38 --> n50
  n45 --> n51
  n18 --> n52
  n19 --> n52
  n21 --> n52
  n36 --> n53
  n37 --> n53
  n37 --> n54
  n28 --> n54
  n38 --> n55
  n42 --> n55
  n40 --> n56
  n43 --> n56
  n31 --> n57
  n25 --> n57
  n16 --> n58
  n35 --> n58
  n37 --> n58
  n33 --> n59
  n37 --> n59
  n23 --> n59
  n31 --> n60
  n41 --> n60
  n40 --> n61
  n43 --> n61
  n29 --> n61
  n27 --> n62
  n29 --> n62
  n45 --> n62
  n31 --> n63
  n25 --> n63
  n28 --> n63
  n31 --> n64
  n20 --> n64
  n38 --> n64
  n39 --> n65
  n61 --> n65
  n59 --> n66
  n38 --> n66
  n66 --> n67
  n20 --> n68
  n54 --> n68
  n38 --> n68
  n63 --> n68
  n65 --> n69
  n56 --> n69
  n24 --> n69
  n46 --> n70
  n52 --> n70
  n17 --> n70
  n34 --> n70
  n53 --> n70
  n58 --> n71
  n59 --> n71
  n54 --> n71
  n44 --> n71
  n69 --> n72
  n62 --> n72
  n31 --> n73
  n70 --> n73
  n48 --> n73
  n15 --> n74
  n53 --> n74
  n49 --> n74
  n71 --> n74
  n66 --> n75
  n71 --> n75
  n41 --> n75
  n47 --> n76
  n59 --> n76
  n72 --> n76
  n51 --> n76
  n73 --> n77
  n47 --> n77
  n59 --> n77
  n50 --> n77
  n55 --> n77
  n64 --> n77
  n77 --> n78
  n57 --> n79
  n77 --> n79
  n30 --> n80
  n66 --> n80
  n60 --> n80
  n57 --> n80
  n78 --> n80
  n30 --> n81
  n60 --> n81
  n68 --> n81
  n78 --> n81
  n75 --> n81
  n30 --> n82
  n66 --> n82
  n41 --> n82
  n74 --> n82
  n79 --> n82
  n22 --> n83
  n80 --> n83
  n81 --> n83
  n67 --> n83
  n82 --> n83
  n83 --> n84
  n76 --> n84
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `SmoothLimit.full_einstein`

```mermaid
flowchart BT
  n0[("Asymptotics.IsBigO.mul_isLittleO<br/>Asymptotics.IsBigO.norm_right<br/>Asymptotics.IsLittleO.add<br/>Asymptotics.IsLittleO.congr_left<br/>Asymptotics.IsLittleO.mul_isBigO<br/>Asymptotics.IsLittleO.norm_right<br/>and 10 more")]:::base
  n1[("Filter.Tendsto.add")]:::base
  n2[("Filter.Tendsto.const_mul")]:::base
  n3[("Filter.Tendsto.sub")]:::base
  n4[("tendsto_finsetSum")]:::base
  n5[("ContDiff.contDiffAt<br/>ContDiffAt.isSymmSndFDerivAt<br/>minSmoothness_of_isRCLikeNormedField")]:::base
  n6[("Algebra and logic<br/>(Mathlib)")]:::base
  n7[("Asymptotics.IsLittleO.sub<br/>Asymptotics.IsLittleO.tendsto_div_nhds_zero<br/>ContDiff.differentiable<br/>ContDiff.fderiv_right<br/>ContinuousLinearMap.continuousSemilinearMapClass<br/>Convex.taylor_approx_two_segment<br/>and 7 more")]:::base
  n8[("ContDiff.continuous<br/>ContDiff.differentiable<br/>ContDiff.fderiv_right<br/>Continuous.continuousAt<br/>Continuous.matrix_adjugate<br/>Continuous.matrix_det<br/>and 20 more")]:::base
  n9[("Filter.Tendsto.add_const<br/>nhdsGT_neBot<br/>self_mem_nhdsWithin<br/>tendsto_nhds_unique")]:::base
  n10[("Filter.Tendsto.sub_const<br/>self_mem_nhdsWithin")]:::base
  n11[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n12("FullGravity.flat"):::definition
  n13("Node"):::definition
  n14("SmoothLimit.Smooth"):::definition
  n15("SmoothLimit.Settles"):::definition
  n16("SmoothLimit.d2"):::definition
  n17("SmoothLimit.inverse"):::definition
  n18("SmoothLimit.slope"):::definition
  n19["SmoothLimit.slope_mul_zero"]:::proved
  n20("ahead"):::definition
  n21("back"):::definition
  n22("step"):::definition
  n23["SmoothLimit.Settles.add"]:::proved
  n24["SmoothLimit.Settles.smul"]:::proved
  n25["SmoothLimit.Settles.sub"]:::proved
  n26["SmoothLimit.Settles.sum"]:::proved
  n27["SmoothLimit.d2_symm"]:::proved
  n28("SmoothLimit.place"):::definition
  n29("SmoothLimit.smoothBend"):::definition
  n30("aheadL"):::definition
  n31["ahead_comm"]:::proved
  n32("backL"):::definition
  n33("backward"):::definition
  n34("onward"):::definition
  n35("SmoothLimit.Falling"):::definition
  n36("SmoothLimit.christoffel"):::definition
  n37("SmoothLimit.read"):::definition
  n38["back_ahead"]:::proved
  n39("netFlow"):::definition
  n40("total"):::definition
  n41["SmoothLimit.Settles.backward"]:::proved
  n42["SmoothLimit.Settles.onward"]:::proved
  n43("SmoothLimit.ricci"):::definition
  n44["aheadL_comm"]:::proved
  n45("SmoothLimit.einstein"):::definition
  n46("wave"):::definition
  n47["backL_aheadL"]:::proved
  n48["wave_eq"]:::proved
  n49["backward_aheadL"]:::proved
  n50["SmoothLimit.differences_settle"]:::proved
  n51("knot"):::definition
  n52["SmoothLimit.einstein_falling"]:::proved
  n53("bend"):::definition
  n54["SmoothLimit.bend_settles"]:::proved
  n55["SmoothLimit.einstein_on_truss"]:::proved
  n56["SmoothLimit.smooth_einstein"]:::proved
  n57["SmoothLimit.full_einstein"]:::proved
  n11 --> n0
  n0 --> n19
  n11 --> n1
  n1 --> n23
  n11 --> n2
  n2 --> n24
  n11 --> n3
  n3 --> n25
  n11 --> n4
  n4 --> n26
  n11 --> n5
  n5 --> n27
  n6 --> n31
  n6 --> n38
  n6 --> n41
  n6 --> n42
  n6 --> n48
  n6 --> n49
  n11 --> n7
  n7 --> n50
  n11 --> n8
  n8 --> n52
  n11 --> n9
  n9 --> n56
  n11 --> n10
  n10 --> n57
  n11 --> n6
  n13 --> n15
  n14 --> n16
  n14 --> n17
  n14 --> n18
  n14 --> n19
  n13 --> n20
  n13 --> n21
  n13 --> n22
  n15 --> n23
  n15 --> n24
  n15 --> n25
  n15 --> n26
  n16 --> n27
  n13 --> n28
  n14 --> n28
  n16 --> n29
  n20 --> n30
  n20 --> n31
  n21 --> n32
  n22 --> n33
  n22 --> n34
  n12 --> n35
  n18 --> n35
  n17 --> n36
  n18 --> n36
  n28 --> n37
  n20 --> n38
  n21 --> n38
  n32 --> n39
  n33 --> n40
  n15 --> n41
  n33 --> n41
  n15 --> n42
  n34 --> n42
  n36 --> n43
  n30 --> n44
  n31 --> n44
  n43 --> n45
  n30 --> n46
  n32 --> n46
  n30 --> n47
  n32 --> n47
  n38 --> n47
  n46 --> n48
  n30 --> n49
  n32 --> n49
  n33 --> n49
  n15 --> n50
  n16 --> n50
  n37 --> n50
  n30 --> n50
  n22 --> n50
  n39 --> n51
  n40 --> n51
  n46 --> n51
  n35 --> n52
  n27 --> n52
  n45 --> n52
  n19 --> n52
  n29 --> n52
  n51 --> n53
  n34 --> n53
  n23 --> n54
  n41 --> n54
  n42 --> n54
  n24 --> n54
  n25 --> n54
  n26 --> n54
  n50 --> n54
  n29 --> n54
  n44 --> n54
  n47 --> n54
  n49 --> n54
  n53 --> n54
  n48 --> n54
  n54 --> n55
  n54 --> n56
  n52 --> n57
  n55 --> n57
  n56 --> n57
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `SmoothLimit.tidal_curved`

```mermaid
flowchart BT
  n0[("Asymptotics.IsBigO.mul_isLittleO<br/>Asymptotics.IsBigO.norm_right<br/>Asymptotics.IsLittleO.add<br/>Asymptotics.IsLittleO.congr_left<br/>Asymptotics.IsLittleO.mul_isBigO<br/>Asymptotics.IsLittleO.norm_right<br/>and 10 more")]:::base
  n1[("ContDiff.contDiffAt<br/>ContDiffAt.isSymmSndFDerivAt<br/>minSmoothness_of_isRCLikeNormedField")]:::base
  n2[("ContDiff.continuous<br/>ContDiff.differentiable<br/>ContDiff.fderiv_right<br/>Continuous.continuousAt<br/>Continuous.matrix_adjugate<br/>Continuous.matrix_det<br/>and 20 more")]:::base
  n3[("ContDiff.add<br/>ContDiff.pow<br/>ContinuousLinearMap.continuousSMul<br/>ContinuousLinearMap.ext<br/>ContinuousLinearMap.hasFDerivAt<br/>ContinuousLinearMap.isScalarTower<br/>and 15 more")]:::base
  n4[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n5("FullGravity.flat"):::definition
  n6("SmoothLimit.Smooth"):::definition
  n7("SmoothLimit.d2"):::definition
  n8("SmoothLimit.inverse"):::definition
  n9("SmoothLimit.slope"):::definition
  n10["SmoothLimit.slope_mul_zero"]:::proved
  n11["SmoothLimit.d2_symm"]:::proved
  n12("SmoothLimit.smoothBend"):::definition
  n13("SmoothLimit.tidal"):::definition
  n14("SmoothLimit.Falling"):::definition
  n15("SmoothLimit.christoffel"):::definition
  n16("SmoothLimit.ricci"):::definition
  n17("SmoothLimit.einstein"):::definition
  n18["SmoothLimit.einstein_falling"]:::proved
  n19["SmoothLimit.tidal_curved"]:::proved
  n4 --> n0
  n0 --> n10
  n4 --> n1
  n1 --> n11
  n4 --> n2
  n2 --> n18
  n4 --> n3
  n3 --> n19
  n6 --> n7
  n6 --> n8
  n6 --> n9
  n6 --> n10
  n7 --> n11
  n7 --> n12
  n5 --> n13
  n6 --> n13
  n5 --> n14
  n9 --> n14
  n8 --> n15
  n9 --> n15
  n15 --> n16
  n16 --> n17
  n14 --> n18
  n11 --> n18
  n17 --> n18
  n10 --> n18
  n12 --> n18
  n18 --> n19
  n13 --> n19
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `Histories.gravity_over_histories`

```mermaid
flowchart BT
  n0[("HasDerivAt.cexp<br/>HasDerivAt.div_const<br/>HasDerivAt.mul_const<br/>HasDerivAt.ofReal_comp")]:::base
  n1[("MeasureTheory.Integrable.add<br/>MeasureTheory.Integrable.const_mul<br/>MeasureTheory.integral_add<br/>MeasureTheory.integral_const_mul<br/>MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable")]:::base
  n2[("HasDerivAt.mul<br/>HasDerivAt.sum")]:::base
  n3[("Filter.Eventually.self_of_nhds<br/>HasDerivAt.add<br/>HasDerivAt.comp_sub_const<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.div_const<br/>and 5 more")]:::base
  n4[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n5("Histories.arrow"):::definition
  n6("Regge4"):::definition
  n7["Histories.arrow_moves"]:::proved
  n8["Histories.histories_core"]:::proved
  n9("Regge4.action"):::definition
  n10["regge_eom"]:::proved
  n11["Histories.gravity_over_histories"]:::proved
  n4 --> n0
  n0 --> n7
  n4 --> n1
  n1 --> n8
  n4 --> n2
  n2 --> n10
  n4 --> n3
  n3 --> n11
  n5 --> n7
  n5 --> n8
  n6 --> n9
  n9 --> n10
  n7 --> n11
  n8 --> n11
  n10 --> n11
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `Histories.others_cancel`

```mermaid
flowchart BT
  n0[("HasDerivAt.cexp<br/>HasDerivAt.div_const<br/>HasDerivAt.mul_const<br/>HasDerivAt.ofReal_comp")]:::base
  n1[("Complex.norm_exp_ofReal_mul_I")]:::base
  n2[("MeasureTheory.Integrable.add<br/>MeasureTheory.Integrable.const_mul<br/>MeasureTheory.integral_add<br/>MeasureTheory.integral_const_mul<br/>MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable")]:::base
  n3[("Complex.continuous_ofReal<br/>Complex.norm_real<br/>Continuous.aestronglyMeasurable<br/>Continuous.cexp<br/>Continuous.comp'<br/>Continuous.div_const<br/>and 9 more")]:::base
  n4[("Complex.norm_I<br/>Complex.norm_mul<br/>Complex.norm_real<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.continuousAt<br/>HasDerivAt.mul<br/>and 6 more")]:::base
  n5[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n6("Histories.arrow"):::definition
  n7["Histories.arrow_moves"]:::proved
  n8["Histories.arrow_norm"]:::proved
  n9["Histories.histories_core"]:::proved
  n10["Histories.arrow_integrable"]:::proved
  n11["Histories.others_cancel"]:::proved
  n5 --> n0
  n0 --> n7
  n5 --> n1
  n1 --> n8
  n5 --> n2
  n2 --> n9
  n5 --> n3
  n3 --> n10
  n5 --> n4
  n4 --> n11
  n6 --> n7
  n6 --> n8
  n6 --> n9
  n8 --> n10
  n10 --> n11
  n7 --> n11
  n9 --> n11
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## The hidden symmetry

### `no_fastest_boost`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Node"):::definition
  n3("interval"):::definition
  n4("boost"):::definition
  n5["boost_interval"]:::proved
  n6("seen"):::definition
  n7["seen_grows"]:::proved
  n8["seen_interval"]:::proved
  n9["no_fastest_boost"]:::proved
  n0 --> n5
  n0 --> n7
  n1 --> n0
  n2 --> n3
  n3 --> n4
  n4 --> n5
  n4 --> n6
  n6 --> n7
  n5 --> n8
  n6 --> n8
  n7 --> n9
  n8 --> n9
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `finite_rule_picks_a_frame`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Node"):::definition
  n3("interval"):::definition
  n4("boost"):::definition
  n5("unboost"):::definition
  n6["boost_unboost"]:::proved
  n7["unboost_boost"]:::proved
  n8["boost_bijective"]:::proved
  n9["struts_pick_a_frame"]:::proved
  n10["finite_rule_picks_a_frame"]:::proved
  n0 --> n6
  n0 --> n7
  n1 --> n0
  n2 --> n3
  n3 --> n4
  n3 --> n5
  n4 --> n6
  n5 --> n6
  n4 --> n7
  n5 --> n7
  n6 --> n8
  n7 --> n8
  n8 --> n9
  n9 --> n10
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `symmetric_rule_diverges`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Filter.Tendsto.abs<br/>Summable.tendsto_cofinite_zero<br/>tendsto_order")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("Node"):::definition
  n4("interval"):::definition
  n5("boost"):::definition
  n6("unboost"):::definition
  n7["boost_unboost"]:::proved
  n8["unboost_boost"]:::proved
  n9["boost_bijective"]:::proved
  n10["struts_pick_a_frame"]:::proved
  n11["fading_rule_picks_a_frame"]:::proved
  n12["symmetric_rule_diverges"]:::proved
  n0 --> n7
  n0 --> n8
  n2 --> n1
  n1 --> n11
  n2 --> n0
  n3 --> n4
  n4 --> n5
  n4 --> n6
  n5 --> n7
  n6 --> n7
  n5 --> n8
  n6 --> n8
  n7 --> n9
  n8 --> n9
  n9 --> n10
  n10 --> n11
  n11 --> n12
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## The price of negative energy

### `gap_floor`

```mermaid
flowchart BT
  n0[("Real.cos_add<br/>Real.cos_sub")]:::base
  n1[("Real.cos_pi_div_two_sub<br/>Real.pi_pos<br/>Real.sin_pos_of_pos_of_lt_pi")]:::base
  n2[("Real.pi_pos")]:::base
  n3[("Real.one_sub_sq_div_two_le_cos<br/>Real.pi_gt_three<br/>Real.pi_lt_four<br/>Real.pi_pos<br/>Real.sin_le<br/>Real.sin_pos_of_pos_of_lt_pi<br/>and 1 more")]:::base
  n4[("Real.pi_pos<br/>Real.sqrt_nonneg")]:::base
  n5[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n6["sine_sum"]:::proved
  n7("zeroPoint"):::definition
  n8("casimirEnergy"):::definition
  n9["zero_point_sum"]:::proved
  n10["casimir_eq"]:::proved
  n11["gap_price"]:::proved
  n12["gap_floor"]:::proved
  n5 --> n0
  n0 --> n6
  n5 --> n1
  n1 --> n9
  n5 --> n2
  n2 --> n10
  n5 --> n3
  n3 --> n11
  n5 --> n4
  n4 --> n12
  n7 --> n8
  n6 --> n9
  n7 --> n9
  n8 --> n10
  n9 --> n10
  n10 --> n11
  n11 --> n12
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `news_price`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("pull"):::definition
  n3("stored"):::definition
  n4["kick"]:::proved
  n5["news_price"]:::proved
  n0 --> n4
  n1 --> n0
  n2 --> n4
  n3 --> n4
  n4 --> n5
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `free_strut_iff`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("stored"):::definition
  n3("strutCost"):::definition
  n4["free_strut_iff"]:::proved
  n0 --> n4
  n1 --> n0
  n2 --> n3
  n3 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `wormhole_bill`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Consts"):::definition
  n3("lp2"):::definition
  n4("lp"):::definition
  n5("Ep"):::definition
  n6["wormhole_bill"]:::proved
  n0 --> n6
  n1 --> n0
  n2 --> n3
  n3 --> n4
  n4 --> n5
  n5 --> n6
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## The four assumptions behind weak gravity

### `lengths_fix_tensor`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("axisStrut"):::definition
  n3("stretch"):::definition
  n4["stretch_axis"]:::proved
  n5["stretch_brace"]:::proved
  n6["lengths_fix_tensor"]:::proved
  n0 --> n4
  n0 --> n5
  n1 --> n0
  n2 --> n4
  n3 --> n4
  n2 --> n5
  n3 --> n5
  n4 --> n6
  n5 --> n6
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `blind_iff_misfit`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("misfit"):::definition
  n3["moving_nodes_no_misfit"]:::proved
  n4["no_misfit_is_moving"]:::proved
  n5["blind_iff_misfit"]:::proved
  n0 --> n3
  n0 --> n4
  n1 --> n0
  n2 --> n3
  n2 --> n4
  n3 --> n5
  n4 --> n5
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `blind_iff_conserved`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Rule"):::definition
  n3("relabel"):::definition
  n4("sgn"):::definition
  n5("einstein"):::definition
  n6("eta"):::definition
  n7("mdiv"):::definition
  n8("mdot"):::definition
  n9("mtrace"):::definition
  n10("Rule.op"):::definition
  n11("Rule.Conserves"):::definition
  n12["rule_div"]:::proved
  n13("Rule.Blind"):::definition
  n14["conserved_forces"]:::proved
  n15["relabelling_forces"]:::proved
  n16["einstein_relabel"]:::proved
  n17["blind_iff_conserved"]:::proved
  n0 --> n12
  n0 --> n14
  n0 --> n15
  n0 --> n16
  n1 --> n0
  n2 --> n5
  n4 --> n6
  n4 --> n7
  n4 --> n8
  n4 --> n9
  n2 --> n10
  n6 --> n10
  n7 --> n10
  n8 --> n10
  n9 --> n10
  n10 --> n11
  n10 --> n12
  n10 --> n13
  n3 --> n13
  n11 --> n14
  n10 --> n15
  n3 --> n15
  n10 --> n16
  n5 --> n16
  n3 --> n16
  n13 --> n17
  n14 --> n17
  n16 --> n17
  n15 --> n17
  n12 --> n17
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `einstein_no_free_work`

```mermaid
flowchart BT
  n0[("Continuous.intervalIntegrable<br/>Continuous.mul<br/>Real.locallyFinite_volume<br/>continuous_const<br/>continuous_id<br/>integral_id<br/>and 3 more")]:::base
  n1[("Algebra and logic<br/>(Mathlib)")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("Rule"):::definition
  n4("relabel"):::definition
  n5("sgn"):::definition
  n6("work"):::definition
  n7("einstein"):::definition
  n8("eta"):::definition
  n9("mdiv"):::definition
  n10("mdot"):::definition
  n11("mtrace"):::definition
  n12("pair"):::definition
  n13["work_eq"]:::proved
  n14["work_triangle"]:::proved
  n15("Rule.op"):::definition
  n16("Rule.Blind"):::definition
  n17("Rule.push"):::definition
  n18["energy_symmetric"]:::proved
  n19["relabelling_forces"]:::proved
  n20["einstein_forced"]:::proved
  n21["einstein_no_free_work"]:::proved
  n2 --> n0
  n0 --> n13
  n1 --> n18
  n1 --> n19
  n2 --> n1
  n3 --> n7
  n5 --> n8
  n5 --> n9
  n5 --> n10
  n5 --> n11
  n5 --> n12
  n6 --> n13
  n13 --> n14
  n3 --> n15
  n8 --> n15
  n9 --> n15
  n10 --> n15
  n11 --> n15
  n15 --> n16
  n4 --> n16
  n15 --> n17
  n12 --> n17
  n15 --> n18
  n12 --> n18
  n15 --> n19
  n4 --> n19
  n7 --> n20
  n18 --> n20
  n19 --> n20
  n16 --> n21
  n17 --> n21
  n20 --> n21
  n14 --> n21
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `one_geometry`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("V4"):::definition
  n3("TrussRule"):::definition
  n4("vol"):::definition
  n5("TrussRule.alt"):::definition
  n6["TrussRule.blind3"]:::proved
  n7("onBox"):::definition
  n8["volumes_suffice"]:::proved
  n9["TrussRule.push_eq_alt"]:::proved
  n10["TrussRule.alt_left"]:::proved
  n11["TrussRule.alt_right"]:::proved
  n12["one_geometry"]:::proved
  n0 --> n6
  n0 --> n8
  n1 --> n0
  n2 --> n3
  n2 --> n4
  n3 --> n5
  n3 --> n6
  n4 --> n7
  n7 --> n8
  n5 --> n9
  n6 --> n9
  n5 --> n10
  n8 --> n10
  n5 --> n11
  n8 --> n11
  n10 --> n12
  n11 --> n12
  n9 --> n12
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `energy_exists`

```mermaid
flowchart BT
  n0[("Continuous.intervalIntegrable<br/>Continuous.mul<br/>Real.locallyFinite_volume<br/>continuous_const<br/>continuous_id<br/>integral_id<br/>and 3 more")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("work"):::definition
  n3["work_eq"]:::proved
  n4["work_triangle"]:::proved
  n5["no_free_work_iff"]:::proved
  n6["energy_exists"]:::proved
  n1 --> n0
  n0 --> n3
  n2 --> n3
  n3 --> n4
  n4 --> n5
  n5 --> n6
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `light_fixes_gravity`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("IsLightStrut"):::definition
  n3("Rule"):::definition
  n4("V4"):::definition
  n5("sgn"):::definition
  n6("TrussRule"):::definition
  n7("einstein"):::definition
  n8("eta"):::definition
  n9("mdiv"):::definition
  n10("mdot"):::definition
  n11("mtrace"):::definition
  n12("pair"):::definition
  n13("vol"):::definition
  n14("TrussRule.alt"):::definition
  n15["TrussRule.blind3"]:::proved
  n16("onBox"):::definition
  n17["volumes_suffice"]:::proved
  n18["TrussRule.push_eq_alt"]:::proved
  n19("Rule.op"):::definition
  n20["TrussRule.alt_left"]:::proved
  n21["TrussRule.alt_right"]:::proved
  n22["one_geometry"]:::proved
  n23["einstein_volumes"]:::proved
  n24["light_fixes_gravity"]:::proved
  n0 --> n15
  n0 --> n17
  n0 --> n23
  n1 --> n0
  n4 --> n6
  n3 --> n7
  n5 --> n8
  n5 --> n9
  n5 --> n10
  n5 --> n11
  n5 --> n12
  n4 --> n13
  n6 --> n14
  n6 --> n15
  n13 --> n16
  n16 --> n17
  n14 --> n18
  n15 --> n18
  n3 --> n19
  n8 --> n19
  n9 --> n19
  n10 --> n19
  n11 --> n19
  n14 --> n20
  n17 --> n20
  n14 --> n21
  n17 --> n21
  n20 --> n22
  n21 --> n22
  n18 --> n22
  n19 --> n23
  n7 --> n23
  n12 --> n23
  n13 --> n23
  n2 --> n24
  n23 --> n24
  n22 --> n24
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `gravity_wave_rule`

```mermaid
flowchart BT
  n0[("Real.cos_arccos<br/>Real.cos_le_one<br/>Real.cos_two_mul<br/>Real.neg_one_le_cos<br/>Real.sin_sq_add_cos_sq")]:::base
  n1[("Real.arccos_le_pi<br/>Real.arccos_nonneg<br/>Real.injOn_sin<br/>Real.pi_pos<br/>Real.sin_nonneg_of_nonneg_of_le_pi")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("sgn"):::definition
  n4("tickPhase"):::definition
  n5("mdot"):::definition
  n6["tickPhase_rule"]:::proved
  n7["gravity_wave_rule"]:::proved
  n2 --> n0
  n0 --> n6
  n2 --> n1
  n1 --> n7
  n3 --> n5
  n4 --> n6
  n5 --> n7
  n6 --> n7
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `every_geometry`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("V4"):::definition
  n3("grip"):::definition
  n4("runArr"):::definition
  n5("verlet"):::definition
  n6("TrussRule"):::definition
  n7("hop"):::definition
  n8("vol"):::definition
  n9("home"):::definition
  n10("joined"):::definition
  n11["vol_add1"]:::proved
  n12["vol_add2"]:::proved
  n13["vol_add3"]:::proved
  n14["vol_same"]:::proved
  n15["vol_smul1"]:::proved
  n16["vol_smul2"]:::proved
  n17["vol_smul3"]:::proved
  n18["vol_swap"]:::proved
  n19("evened"):::definition
  n20("[anonymous]"):::definition
  n21("layer3"):::definition
  n22("layer2"):::definition
  n23("ruleOf"):::definition
  n24["rule_geometry"]:::proved
  n25["every_geometry"]:::proved
  n0 --> n11
  n0 --> n12
  n0 --> n13
  n0 --> n14
  n0 --> n15
  n0 --> n16
  n0 --> n17
  n0 --> n18
  n0 --> n24
  n1 --> n0
  n2 --> n6
  n3 --> n7
  n2 --> n8
  n7 --> n9
  n8 --> n10
  n8 --> n11
  n8 --> n12
  n8 --> n13
  n8 --> n14
  n8 --> n15
  n8 --> n16
  n8 --> n17
  n8 --> n18
  n10 --> n19
  n19 --> n20
  n9 --> n20
  n4 --> n20
  n5 --> n20
  n11 --> n20
  n12 --> n20
  n13 --> n20
  n15 --> n20
  n16 --> n20
  n17 --> n20
  n20 --> n21
  n21 --> n22
  n6 --> n23
  n22 --> n23
  n14 --> n23
  n18 --> n23
  n23 --> n24
  n24 --> n25
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `geometry_unique`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("V4"):::definition
  n3("vol"):::definition
  n4["geometry_unique"]:::proved
  n0 --> n4
  n1 --> n0
  n2 --> n3
  n3 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## Light on the 45° members

### `light_from_diagonals`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("acrossDiagonal"):::definition
  n3["light_from_diagonals"]:::proved
  n0 --> n3
  n1 --> n0
  n2 --> n3
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `light_keeps_shape`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("acrossDiagonal"):::definition
  n3["light_from_diagonals"]:::proved
  n4["light_keeps_shape"]:::proved
  n0 --> n3
  n1 --> n0
  n2 --> n3
  n3 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `light_is_sum_of_sources`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("acrossDiagonal"):::definition
  n3["light_made_by_source"]:::proved
  n4["light_is_sum_of_sources"]:::proved
  n0 --> n3
  n1 --> n0
  n2 --> n3
  n3 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `mass_breaks_light`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("acrossDiagonal"):::definition
  n3["mass_breaks_light"]:::proved
  n0 --> n3
  n1 --> n0
  n2 --> n3
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## Electric and magnetic fields

### `no_monopoles`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Node"):::definition
  n3("ahead"):::definition
  n4["ahead_comm"]:::proved
  n5("field"):::definition
  n6["no_monopoles"]:::proved
  n0 --> n4
  n1 --> n0
  n2 --> n3
  n3 --> n4
  n3 --> n5
  n4 --> n6
  n5 --> n6
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `gauge_invisible`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Node"):::definition
  n3("ahead"):::definition
  n4["ahead_comm"]:::proved
  n5("field"):::definition
  n6["gauge_invisible"]:::proved
  n0 --> n4
  n1 --> n0
  n2 --> n3
  n3 --> n4
  n3 --> n5
  n4 --> n6
  n5 --> n6
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `charge_conserved`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Node"):::definition
  n3("ahead"):::definition
  n4("back"):::definition
  n5["back_comm"]:::proved
  n6("field"):::definition
  n7("current"):::definition
  n8["charge_conserved"]:::proved
  n0 --> n5
  n1 --> n0
  n2 --> n3
  n2 --> n4
  n4 --> n5
  n3 --> n6
  n4 --> n7
  n6 --> n7
  n5 --> n8
  n7 --> n8
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `light_is_maxwell`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Node"):::definition
  n3("ahead"):::definition
  n4("back"):::definition
  n5("field"):::definition
  n6["back_ahead"]:::proved
  n7("current"):::definition
  n8["light_is_maxwell"]:::proved
  n0 --> n6
  n1 --> n0
  n2 --> n3
  n2 --> n4
  n3 --> n5
  n3 --> n6
  n4 --> n6
  n4 --> n7
  n5 --> n7
  n6 --> n8
  n7 --> n8
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## Free constants

### `no_formula_for_gravity`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("lap"):::definition
  n3("QTSTruss"):::definition
  n4("trussWith"):::definition
  n5["no_formula_for_gravity"]:::proved
  n0 --> n5
  n1 --> n0
  n2 --> n3
  n3 --> n4
  n4 --> n5
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `any_mass_ratio`

```mermaid
flowchart BT
  n0[("Real.cos_arccos<br/>Real.cos_le_one<br/>Real.cos_two_mul<br/>Real.neg_one_le_cos<br/>Real.sin_sq_add_cos_sq")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("tickPhase"):::definition
  n3["tickPhase_rule"]:::proved
  n4["any_mass_ratio"]:::proved
  n1 --> n0
  n0 --> n3
  n2 --> n3
  n3 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `vacuum_energy_unfelt_motion`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("HasDerivAt.add<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.const_add<br/>HasDerivAt.mul_const<br/>HasDerivAt.unique<br/>hasDerivAt_id<br/>and 1 more")]:::base
  n2[("HasDerivAt.add_const<br/>HasDerivAt.sub_const")]:::base
  n3[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n4("lap"):::definition
  n5("strutEnergy"):::definition
  n6["vanishes_of_pushes"]:::proved
  n7("fieldEnergy"):::definition
  n8["lap_add_smul"]:::proved
  n9["lap_selfadjoint"]:::proved
  n10["sum_mul_lap"]:::proved
  n11("tickAction"):::definition
  n12["fieldEnergy_shift"]:::proved
  n13["stationary_iff_tick"]:::proved
  n14["vacuum_energy_unfelt_motion"]:::proved
  n0 --> n6
  n0 --> n8
  n0 --> n9
  n0 --> n10
  n3 --> n1
  n1 --> n13
  n3 --> n2
  n2 --> n14
  n3 --> n0
  n5 --> n7
  n4 --> n8
  n4 --> n9
  n4 --> n10
  n5 --> n10
  n7 --> n11
  n7 --> n12
  n8 --> n12
  n9 --> n12
  n10 --> n12
  n12 --> n13
  n11 --> n13
  n6 --> n13
  n13 --> n14
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `gravity_from_strut`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Consts"):::definition
  n3("lp2"):::definition
  n4["gravity_from_strut"]:::proved
  n0 --> n4
  n1 --> n0
  n2 --> n3
  n3 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## Is space a truss?

### `lag_bounds_spacing`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("ContinuousAt.continuousWithinAt<br/>DifferentiableAt.differentiableWithinAt<br/>HasDerivAt.continuousAt<br/>HasDerivAt.deriv<br/>HasDerivAt.differentiableAt<br/>convex_Ici<br/>and 2 more")]:::base
  n2[("HasDerivAt.add<br/>HasDerivAt.add_const<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.div_const<br/>HasDerivAt.sub<br/>HasDerivAt.sub_const<br/>and 8 more")]:::base
  n3[("Real.arccos_le_pi<br/>Real.arccos_nonneg<br/>Real.cos_arccos<br/>Real.cos_le_one<br/>Real.cos_le_one_sub_mul_cos_sq<br/>Real.neg_one_le_cos<br/>and 3 more")]:::base
  n4[("Real.sq_sqrt")]:::base
  n5[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n6("lagFactor"):::definition
  n7["lag_arith"]:::proved
  n8["nonneg_of_slope"]:::proved
  n9("strutPhase"):::definition
  n10("tickPhase"):::definition
  n11["cos_between"]:::proved
  n12("lightEnergy"):::definition
  n13["strutPhase_cubic"]:::proved
  n14["strut_lag"]:::proved
  n15["cubic_lag"]:::proved
  n16["energy_lag"]:::proved
  n17["lag_is_visible"]:::proved
  n18["lag_bounds_spacing"]:::proved
  n0 --> n7
  n5 --> n1
  n1 --> n8
  n5 --> n2
  n2 --> n11
  n0 --> n13
  n5 --> n3
  n3 --> n14
  n5 --> n4
  n4 --> n16
  n5 --> n0
  n8 --> n11
  n10 --> n12
  n9 --> n13
  n10 --> n13
  n11 --> n14
  n7 --> n14
  n9 --> n14
  n6 --> n15
  n13 --> n15
  n14 --> n15
  n15 --> n16
  n12 --> n16
  n16 --> n17
  n17 --> n18
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `short_struts_pass`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("ContinuousAt.continuousWithinAt<br/>DifferentiableAt.differentiableWithinAt<br/>HasDerivAt.continuousAt<br/>HasDerivAt.deriv<br/>HasDerivAt.differentiableAt<br/>convex_Ici<br/>and 2 more")]:::base
  n2[("HasDerivAt.add<br/>HasDerivAt.add_const<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.div_const<br/>HasDerivAt.sub<br/>HasDerivAt.sub_const<br/>and 8 more")]:::base
  n3[("Real.arccos_le_pi<br/>Real.arccos_nonneg<br/>Real.cos_arccos<br/>Real.cos_le_one<br/>Real.cos_le_one_sub_mul_cos_sq<br/>Real.neg_one_le_cos<br/>and 3 more")]:::base
  n4[("Real.sq_sqrt")]:::base
  n5[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n6("lagFactor"):::definition
  n7["lag_arith"]:::proved
  n8["nonneg_of_slope"]:::proved
  n9("strutPhase"):::definition
  n10("tickPhase"):::definition
  n11["cos_between"]:::proved
  n12["lagFactor_nonneg"]:::proved
  n13("lightEnergy"):::definition
  n14["strutPhase_cubic"]:::proved
  n15["strut_lag"]:::proved
  n16["cubic_lag"]:::proved
  n17["energy_lag"]:::proved
  n18["short_struts_pass"]:::proved
  n0 --> n7
  n5 --> n1
  n1 --> n8
  n5 --> n2
  n2 --> n11
  n0 --> n12
  n0 --> n14
  n5 --> n3
  n3 --> n15
  n5 --> n4
  n4 --> n17
  n5 --> n0
  n8 --> n11
  n6 --> n12
  n10 --> n13
  n9 --> n14
  n10 --> n14
  n11 --> n15
  n7 --> n15
  n9 --> n15
  n6 --> n16
  n14 --> n16
  n15 --> n16
  n16 --> n17
  n13 --> n17
  n17 --> n18
  n12 --> n18
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## Supporting results

### `bell_escape`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("IsLocal"):::definition
  n3("Within"):::definition
  n4["chsh_classical"]:::proved
  n5("reading"):::definition
  n6["Within.succ"]:::proved
  n7("chshTruss"):::definition
  n8["speed_limit"]:::proved
  n9["far_switch"]:::proved
  n10["far_switch'"]:::proved
  n11["classical_truss_bell"]:::proved
  n12["bell_escape"]:::proved
  n0 --> n4
  n0 --> n6
  n1 --> n0
  n3 --> n6
  n5 --> n7
  n2 --> n8
  n6 --> n8
  n5 --> n9
  n8 --> n9
  n5 --> n10
  n8 --> n10
  n7 --> n11
  n4 --> n11
  n9 --> n11
  n10 --> n11
  n11 --> n12
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `energy_lag`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("ContinuousAt.continuousWithinAt<br/>DifferentiableAt.differentiableWithinAt<br/>HasDerivAt.continuousAt<br/>HasDerivAt.deriv<br/>HasDerivAt.differentiableAt<br/>convex_Ici<br/>and 2 more")]:::base
  n2[("HasDerivAt.add<br/>HasDerivAt.add_const<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.div_const<br/>HasDerivAt.sub<br/>HasDerivAt.sub_const<br/>and 8 more")]:::base
  n3[("Real.arccos_le_pi<br/>Real.arccos_nonneg<br/>Real.cos_arccos<br/>Real.cos_le_one<br/>Real.cos_le_one_sub_mul_cos_sq<br/>Real.neg_one_le_cos<br/>and 3 more")]:::base
  n4[("Real.sq_sqrt")]:::base
  n5[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n6("lagFactor"):::definition
  n7["lag_arith"]:::proved
  n8["nonneg_of_slope"]:::proved
  n9("strutPhase"):::definition
  n10("tickPhase"):::definition
  n11["cos_between"]:::proved
  n12("lightEnergy"):::definition
  n13["strutPhase_cubic"]:::proved
  n14["strut_lag"]:::proved
  n15["cubic_lag"]:::proved
  n16["energy_lag"]:::proved
  n0 --> n7
  n5 --> n1
  n1 --> n8
  n5 --> n2
  n2 --> n11
  n0 --> n13
  n5 --> n3
  n3 --> n14
  n5 --> n4
  n4 --> n16
  n5 --> n0
  n8 --> n11
  n10 --> n12
  n9 --> n13
  n10 --> n13
  n11 --> n14
  n7 --> n14
  n9 --> n14
  n6 --> n15
  n13 --> n15
  n14 --> n15
  n15 --> n16
  n12 --> n16
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `even_lag`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("ContinuousAt.continuousWithinAt<br/>DifferentiableAt.differentiableWithinAt<br/>HasDerivAt.continuousAt<br/>HasDerivAt.deriv<br/>HasDerivAt.differentiableAt<br/>convex_Ici<br/>and 2 more")]:::base
  n2[("HasDerivAt.add<br/>HasDerivAt.add_const<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.div_const<br/>HasDerivAt.sub<br/>HasDerivAt.sub_const<br/>and 8 more")]:::base
  n3[("Real.arccos_le_pi<br/>Real.arccos_nonneg<br/>Real.cos_arccos<br/>Real.cos_le_one<br/>Real.cos_le_one_sub_mul_cos_sq<br/>Real.neg_one_le_cos<br/>and 3 more")]:::base
  n4[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n5("evenWeight"):::definition
  n6["lag_arith"]:::proved
  n7["nonneg_of_slope"]:::proved
  n8("quartic"):::definition
  n9("strutPhase"):::definition
  n10["cos_between"]:::proved
  n11("evenStruts"):::definition
  n12["quartic_eq"]:::proved
  n13["strut_lag"]:::proved
  n14["even_lag"]:::proved
  n0 --> n6
  n4 --> n1
  n1 --> n7
  n4 --> n2
  n2 --> n10
  n0 --> n12
  n4 --> n3
  n3 --> n13
  n4 --> n0
  n7 --> n10
  n8 --> n11
  n8 --> n12
  n10 --> n13
  n6 --> n13
  n9 --> n13
  n11 --> n14
  n5 --> n14
  n12 --> n14
  n13 --> n14
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `eight_species`

```mermaid
flowchart BT
  n0[("Continuous.continuousOn<br/>Metric.eventually_nhds_iff<br/>Real.pi_gt_three<br/>dist_zero_right<br/>eventually_nhdsWithin_iff<br/>hasDerivAt_iff_tendsto_slope<br/>and 3 more")]:::base
  n1[("Real.pi_pos")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3["second_species"]:::proved
  n4["eight_species"]:::proved
  n2 --> n0
  n0 --> n3
  n2 --> n1
  n1 --> n4
  n3 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `no_exact_match`

```mermaid
flowchart BT
  n0[("Continuous.continuousOn<br/>Metric.eventually_nhds_iff<br/>Real.pi_gt_three<br/>dist_zero_right<br/>eventually_nhdsWithin_iff<br/>hasDerivAt_iff_tendsto_slope<br/>and 3 more")]:::base
  n1[("Real.sin_pos_of_pos_of_lt_pi<br/>Real.sin_zero")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3["second_species"]:::proved
  n4["no_exact_match"]:::proved
  n2 --> n0
  n0 --> n3
  n2 --> n1
  n1 --> n4
  n3 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `defect_wave`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Complex.exp_mul_I<br/>Complex.exp_natCast_mul<br/>Complex.exp_ne_zero<br/>Complex.ofReal_cos<br/>Complex.ofReal_sin<br/>Real.sin_sq_add_cos_sq<br/>and 1 more")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3["one_sub_ne"]:::proved
  n4("reflAmp"):::definition
  n5("defectWave"):::definition
  n6["defect_left"]:::proved
  n7["defect_right"]:::proved
  n8["defect_wave"]:::proved
  n0 --> n3
  n0 --> n6
  n0 --> n7
  n2 --> n1
  n1 --> n8
  n2 --> n0
  n4 --> n5
  n5 --> n6
  n5 --> n7
  n6 --> n8
  n7 --> n8
  n3 --> n8
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `shares_add_up`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2["one_sub_ne"]:::proved
  n3("reflAmp"):::definition
  n4["reflected_share"]:::proved
  n5["shares_add_up"]:::proved
  n0 --> n2
  n0 --> n4
  n1 --> n0
  n3 --> n4
  n2 --> n5
  n4 --> n5
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `momentum_iff_even`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("ringMomentum"):::definition
  n3("unevenPush"):::definition
  n4["momentum_iff_even"]:::proved
  n0 --> n4
  n1 --> n0
  n2 --> n3
  n3 --> n4
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `tuning`

```mermaid
flowchart BT
  n0[("Real.cos_pi<br/>Real.cos_zero<br/>Real.pi_pos<br/>integral_sin<br/>intervalIntegral.integral_comp_mul_right")]:::base
  n1[("Real.pi_pos")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("jitter"):::definition
  n4["jitter_any_spacing"]:::proved
  n5("speedSq"):::definition
  n6["tuning"]:::proved
  n2 --> n0
  n0 --> n4
  n2 --> n1
  n1 --> n6
  n3 --> n4
  n3 --> n5
  n4 --> n6
  n5 --> n6
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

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

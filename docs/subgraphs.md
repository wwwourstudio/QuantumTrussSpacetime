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
  n7("Within"):::definition
  n8("grip"):::definition
  n9("heat"):::definition
  n10("lap"):::definition
  n11("runArr"):::definition
  n12("verlet"):::definition
  n13("EdgeComputing.lossy"):::definition
  n14("hop"):::definition
  n15["lap_selfadjoint"]:::proved
  n16("vol"):::definition
  n17("home"):::definition
  n18["hop_mono"]:::proved
  n19["hop_range"]:::proved
  n20("joined"):::definition
  n21["vol_add1"]:::proved
  n22["vol_add2"]:::proved
  n23["vol_add3"]:::proved
  n24["vol_smul1"]:::proved
  n25["vol_smul2"]:::proved
  n26["vol_smul3"]:::proved
  n27("evened"):::definition
  n28("homing"):::definition
  n29["lap_hop"]:::proved
  n30("lost"):::definition
  n31("[anonymous]"):::definition
  n32["home.eq_def"]:::proved
  n33["home_range"]:::proved
  n34["home_mono"]:::proved
  n35["home_tendsto"]:::proved
  n36["homing_edge"]:::proved
  n37["homing_hop"]:::proved
  n38["homing_start"]:::proved
  n39["well_depth"]:::proved
  n0 --> n15
  n0 --> n18
  n0 --> n19
  n0 --> n21
  n0 --> n22
  n0 --> n23
  n0 --> n24
  n0 --> n25
  n0 --> n26
  n0 --> n29
  n0 --> n32
  n5 --> n1
  n1 --> n35
  n5 --> n2
  n2 --> n36
  n5 --> n3
  n3 --> n37
  n5 --> n4
  n4 --> n38
  n5 --> n0
  n9 --> n13
  n8 --> n14
  n10 --> n15
  n6 --> n16
  n14 --> n17
  n14 --> n18
  n14 --> n19
  n16 --> n20
  n16 --> n21
  n16 --> n22
  n16 --> n23
  n16 --> n24
  n16 --> n25
  n16 --> n26
  n20 --> n27
  n17 --> n28
  n14 --> n29
  n10 --> n29
  n28 --> n30
  n13 --> n31
  n7 --> n31
  n27 --> n31
  n17 --> n31
  n11 --> n31
  n12 --> n31
  n21 --> n31
  n22 --> n31
  n23 --> n31
  n24 --> n31
  n25 --> n31
  n26 --> n31
  n31 --> n32
  n32 --> n33
  n19 --> n33
  n33 --> n34
  n18 --> n34
  n34 --> n35
  n28 --> n35
  n35 --> n36
  n35 --> n37
  n35 --> n38
  n36 --> n39
  n37 --> n39
  n38 --> n39
  n29 --> n39
  n15 --> n39
  n30 --> n39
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

## Built on the smooth limit

### `SmoothLimit.FallingFrames.full_einstein_everywhere`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Matrix.IsHermitian.det_eq_prod_eigenvalues<br/>Matrix.IsHermitian.spectral_theorem<br/>Real.mul_self_sqrt<br/>Real.sqrt_ne_zero'")]:::base
  n2[("ContDiff.mul<br/>ContDiff.sum<br/>contDiff_const<br/>contDiff_prod")]:::base
  n3[("Asymptotics.IsBigO.mul_isLittleO<br/>Asymptotics.IsBigO.norm_right<br/>Asymptotics.IsLittleO.add<br/>Asymptotics.IsLittleO.congr_left<br/>Asymptotics.IsLittleO.mul_isBigO<br/>Asymptotics.IsLittleO.norm_right<br/>and 10 more")]:::base
  n4[("DifferentiableAt.hasFDerivAt<br/>HasFDerivAt.fderiv<br/>HasFDerivAt.fun_add<br/>Pi.continuousAdd'")]:::base
  n5[("DifferentiableAt.hasFDerivAt<br/>HasFDerivAt.fderiv<br/>HasFDerivAt.fun_mul<br/>Pi.continuousAdd'")]:::base
  n6[("Filter.EventuallyEq.fderiv_eq")]:::base
  n7[("ContDiff.clm_apply<br/>ContDiff.fderiv_right<br/>contDiff_const")]:::base
  n8[("DifferentiableAt.hasFDerivAt<br/>HasFDerivAt.fderiv<br/>HasFDerivAt.fun_sum<br/>Pi.continuousAdd'")]:::base
  n9[("Filter.Tendsto.add")]:::base
  n10[("Filter.Tendsto.const_mul")]:::base
  n11[("Filter.Tendsto.sub")]:::base
  n12[("tendsto_finsetSum")]:::base
  n13[("ContDiff.contDiffAt<br/>ContDiffAt.isSymmSndFDerivAt<br/>minSmoothness_of_isRCLikeNormedField")]:::base
  n14[("ContinuousLinearMap.comp_apply<br/>ContinuousLinearMap.continuousSemilinearMapClass<br/>DifferentiableAt.hasFDerivAt<br/>HasFDerivAt.comp<br/>HasFDerivAt.fderiv<br/>Pi.continuousAdd'<br/>and 1 more")]:::base
  n15[("contDiff_pi")]:::base
  n16[("ContDiff.differentiable<br/>ContDiff.fderiv_right<br/>ContinuousLinearMap.comp_zero<br/>DifferentiableAt.hasFDerivAt<br/>HasFDerivAt.clm_apply<br/>HasFDerivAt.fderiv<br/>and 3 more")]:::base
  n17[("ContDiff.add<br/>ContDiff.mul<br/>ContDiff.sub<br/>ContDiff.sum<br/>contDiff_apply<br/>contDiff_const<br/>and 1 more")]:::base
  n18[("ContDiff.of_le<br/>contDiff_pi")]:::base
  n19[("ContDiff.comp<br/>ContDiff.mul<br/>ContDiff.of_le<br/>ContDiff.sum")]:::base
  n20[("ContDiff.differentiable<br/>DifferentiableAt.fun_add<br/>DifferentiableAt.fun_inv<br/>DifferentiableAt.fun_mul<br/>DifferentiableAt.fun_sub<br/>DifferentiableAt.fun_sum<br/>and 2 more")]:::base
  n21[("HasFDerivAt.const_add<br/>HasFDerivAt.const_mul<br/>HasFDerivAt.fderiv<br/>HasFDerivAt.fun_mul<br/>HasFDerivAt.fun_sub<br/>HasFDerivAt.fun_sum<br/>and 2 more")]:::base
  n22[("HasFDerivAt.const_add<br/>HasFDerivAt.const_mul<br/>HasFDerivAt.fderiv<br/>HasFDerivAt.fun_sum<br/>Pi.continuousAdd'<br/>hasFDerivAt_apply")]:::base
  n23[("ContDiff.comp<br/>ContDiff.differentiable<br/>ContDiff.of_le<br/>DifferentiableAt.fun_mul<br/>DifferentiableAt.fun_sum<br/>contDiff_pi")]:::base
  n24[("Asymptotics.IsLittleO.sub<br/>Asymptotics.IsLittleO.tendsto_div_nhds_zero<br/>ContDiff.differentiable<br/>ContDiff.fderiv_right<br/>ContinuousLinearMap.continuousSemilinearMapClass<br/>Convex.taylor_approx_two_segment<br/>and 7 more")]:::base
  n25[("ContDiff.differentiable<br/>ContinuousLinearMap.coe_injective<br/>DifferentiableAt.hasFDerivAt<br/>FiniteDimensional.rclike_to_real<br/>HasFDerivAt.fderiv<br/>Pi.continuousAdd'<br/>and 1 more")]:::base
  n26[("ContDiff.continuous<br/>ContDiff.differentiable<br/>ContDiff.fderiv_right<br/>Continuous.continuousAt<br/>Continuous.matrix_adjugate<br/>Continuous.matrix_det<br/>and 20 more")]:::base
  n27[("ContDiff.comp<br/>ContDiff.continuous<br/>ContDiff.differentiable<br/>ContDiff.of_le<br/>Continuous.continuousAt<br/>ContinuousAt.eventually_ne<br/>and 5 more")]:::base
  n28[("Filter.Tendsto.add_const<br/>nhdsGT_neBot<br/>self_mem_nhdsWithin<br/>tendsto_nhds_unique")]:::base
  n29[("FiniteDimensional.rclike_to_real")]:::base
  n30[("Filter.Tendsto.sub_const<br/>self_mem_nhdsWithin")]:::base
  n31[("FiniteDimensional.rclike_to_real")]:::base
  n32[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n33("FullGravity.flat"):::definition
  n34("Node"):::definition
  n35["SmoothLimit.FallingFrames.contract_trace"]:::proved
  n36["SmoothLimit.FallingFrames.loop_algebra"]:::proved
  n37["SmoothLimit.FallingFrames.raise_index"]:::proved
  n38["SmoothLimit.FallingFrames.relabel_inj"]:::proved
  n39["SmoothLimit.FallingFrames.straighten"]:::proved
  n40("SmoothLimit.Smooth"):::definition
  n41["SmoothLimit.FallingFrames.det_smooth"]:::proved
  n42("SmoothLimit.FallingFrames.tableM"):::definition
  n43("SmoothLimit.Settles"):::definition
  n44("SmoothLimit.d2"):::definition
  n45("SmoothLimit.inverse"):::definition
  n46("SmoothLimit.slope"):::definition
  n47["SmoothLimit.slope_mul_zero"]:::proved
  n48("ahead"):::definition
  n49("back"):::definition
  n50("step"):::definition
  n51("SmoothLimit.FallingFrames.lowered"):::definition
  n52("SmoothLimit.FallingFrames.push"):::definition
  n53["SmoothLimit.FallingFrames.slope_add"]:::proved
  n54["SmoothLimit.FallingFrames.slope_mul"]:::proved
  n55["SmoothLimit.FallingFrames.slope_near"]:::proved
  n56["SmoothLimit.FallingFrames.slope_smooth"]:::proved
  n57["SmoothLimit.FallingFrames.slope_sum"]:::proved
  n58["SmoothLimit.Settles.add"]:::proved
  n59["SmoothLimit.Settles.smul"]:::proved
  n60["SmoothLimit.Settles.sub"]:::proved
  n61["SmoothLimit.Settles.sum"]:::proved
  n62["SmoothLimit.d2_symm"]:::proved
  n63("SmoothLimit.place"):::definition
  n64("SmoothLimit.smoothBend"):::definition
  n65("aheadL"):::definition
  n66["ahead_comm"]:::proved
  n67("backL"):::definition
  n68("backward"):::definition
  n69("onward"):::definition
  n70("SmoothLimit.Falling"):::definition
  n71("SmoothLimit.FallingFrames.pushM"):::definition
  n72("SmoothLimit.FallingFrames.seen"):::definition
  n73["SmoothLimit.FallingFrames.slope_comp"]:::proved
  n74["SmoothLimit.FallingFrames.slope_lowered"]:::proved
  n75("SmoothLimit.FallingFrames.twist2M"):::definition
  n76("SmoothLimit.FallingFrames.twistM"):::definition
  n77("SmoothLimit.christoffel"):::definition
  n78("SmoothLimit.read"):::definition
  n79["back_ahead"]:::proved
  n80("netFlow"):::definition
  n81("total"):::definition
  n82["SmoothLimit.FallingFrames.christoffel_symm"]:::proved
  n83("SmoothLimit.FallingFrames.dturnM"):::definition
  n84["SmoothLimit.FallingFrames.push_smooth"]:::proved
  n85["SmoothLimit.FallingFrames.seen_symm"]:::proved
  n86["SmoothLimit.FallingFrames.slope_comm"]:::proved
  n87("SmoothLimit.FallingFrames.turnM"):::definition
  n88["SmoothLimit.Settles.backward"]:::proved
  n89["SmoothLimit.Settles.onward"]:::proved
  n90("SmoothLimit.ricci"):::definition
  n91["aheadL_comm"]:::proved
  n92("SmoothLimit.FallingFrames.fallMap"):::definition
  n93("SmoothLimit.einstein"):::definition
  n94("wave"):::definition
  n95("SmoothLimit.FallingFrames.carryM"):::definition
  n96["SmoothLimit.FallingFrames.fallMap_smooth"]:::proved
  n97["SmoothLimit.FallingFrames.fallMap_zero"]:::proved
  n98("SmoothLimit.FallingFrames.loopM"):::definition
  n99["SmoothLimit.FallingFrames.push_comm"]:::proved
  n100["SmoothLimit.FallingFrames.seen_matrix"]:::proved
  n101["SmoothLimit.FallingFrames.seen_smooth"]:::proved
  n102["backL_aheadL"]:::proved
  n103["wave_eq"]:::proved
  n104["SmoothLimit.FallingFrames.carryM_apply"]:::proved
  n105["SmoothLimit.FallingFrames.christoffel_diff"]:::proved
  n106("SmoothLimit.FallingFrames.dcarryM"):::definition
  n107["SmoothLimit.FallingFrames.inverse_seen"]:::proved
  n108["backward_aheadL"]:::proved
  n109["SmoothLimit.FallingFrames.dcarryM_apply"]:::proved
  n110["SmoothLimit.FallingFrames.push_fallMap"]:::proved
  n111["SmoothLimit.FallingFrames.push2_fallMap"]:::proved
  n112["SmoothLimit.FallingFrames.ricci_loop"]:::proved
  n113["SmoothLimit.FallingFrames.slope_seen"]:::proved
  n114["SmoothLimit.differences_settle"]:::proved
  n115["SmoothLimit.FallingFrames.pushM_fallMap"]:::proved
  n116("knot"):::definition
  n117["SmoothLimit.FallingFrames.fallMap_deriv"]:::proved
  n118["SmoothLimit.einstein_falling"]:::proved
  n119("bend"):::definition
  n120["SmoothLimit.FallingFrames.lowered_seen"]:::proved
  n121["SmoothLimit.FallingFrames.christoffel_seen"]:::proved
  n122["SmoothLimit.FallingFrames.turn_seen"]:::proved
  n123["SmoothLimit.FallingFrames.christoffel_seen_slope"]:::proved
  n124["SmoothLimit.bend_settles"]:::proved
  n125["SmoothLimit.FallingFrames.seen_level"]:::proved
  n126["SmoothLimit.einstein_on_truss"]:::proved
  n127["SmoothLimit.smooth_einstein"]:::proved
  n128["SmoothLimit.FallingFrames.dturn_seen"]:::proved
  n129["SmoothLimit.FallingFrames.falling_frame_exists"]:::proved
  n130["SmoothLimit.FallingFrames.loop_seen"]:::proved
  n131["SmoothLimit.full_einstein"]:::proved
  n132["SmoothLimit.FallingFrames.ricci_seen"]:::proved
  n133["SmoothLimit.FallingFrames.einstein_seen"]:::proved
  n134["SmoothLimit.FallingFrames.full_einstein_any_frame"]:::proved
  n135["SmoothLimit.FallingFrames.full_einstein_everywhere"]:::proved
  n0 --> n35
  n0 --> n36
  n0 --> n37
  n0 --> n38
  n32 --> n1
  n1 --> n39
  n32 --> n2
  n2 --> n41
  n32 --> n3
  n3 --> n47
  n32 --> n4
  n4 --> n53
  n32 --> n5
  n5 --> n54
  n32 --> n6
  n6 --> n55
  n32 --> n7
  n7 --> n56
  n32 --> n8
  n8 --> n57
  n32 --> n9
  n9 --> n58
  n32 --> n10
  n10 --> n59
  n32 --> n11
  n11 --> n60
  n32 --> n12
  n12 --> n61
  n32 --> n13
  n13 --> n62
  n0 --> n66
  n32 --> n14
  n14 --> n73
  n0 --> n74
  n0 --> n79
  n0 --> n82
  n32 --> n15
  n15 --> n84
  n0 --> n85
  n32 --> n16
  n16 --> n86
  n0 --> n88
  n0 --> n89
  n32 --> n17
  n17 --> n96
  n0 --> n97
  n32 --> n18
  n18 --> n99
  n0 --> n100
  n32 --> n19
  n19 --> n101
  n0 --> n103
  n0 --> n104
  n32 --> n20
  n20 --> n105
  n0 --> n108
  n0 --> n109
  n32 --> n21
  n21 --> n110
  n32 --> n22
  n22 --> n111
  n32 --> n23
  n23 --> n113
  n32 --> n24
  n24 --> n114
  n32 --> n25
  n25 --> n117
  n32 --> n26
  n26 --> n118
  n32 --> n27
  n27 --> n123
  n32 --> n28
  n28 --> n127
  n32 --> n29
  n29 --> n129
  n32 --> n30
  n30 --> n131
  n32 --> n31
  n31 --> n135
  n32 --> n0
  n40 --> n41
  n40 --> n42
  n34 --> n43
  n40 --> n44
  n40 --> n45
  n40 --> n46
  n40 --> n47
  n34 --> n48
  n34 --> n49
  n34 --> n50
  n46 --> n51
  n46 --> n52
  n46 --> n53
  n46 --> n54
  n46 --> n55
  n46 --> n56
  n46 --> n57
  n43 --> n58
  n43 --> n59
  n43 --> n60
  n43 --> n61
  n44 --> n62
  n34 --> n63
  n40 --> n63
  n44 --> n64
  n48 --> n65
  n48 --> n66
  n49 --> n67
  n50 --> n68
  n50 --> n69
  n33 --> n70
  n46 --> n70
  n52 --> n71
  n52 --> n72
  n52 --> n73
  n51 --> n74
  n52 --> n75
  n52 --> n76
  n45 --> n77
  n46 --> n77
  n63 --> n78
  n48 --> n79
  n49 --> n79
  n67 --> n80
  n68 --> n81
  n77 --> n82
  n77 --> n83
  n52 --> n84
  n56 --> n84
  n72 --> n85
  n62 --> n86
  n46 --> n86
  n77 --> n87
  n43 --> n88
  n68 --> n88
  n43 --> n89
  n69 --> n89
  n77 --> n90
  n65 --> n91
  n66 --> n91
  n51 --> n92
  n77 --> n92
  n90 --> n93
  n65 --> n94
  n67 --> n94
  n52 --> n95
  n87 --> n95
  n92 --> n96
  n92 --> n97
  n83 --> n98
  n87 --> n98
  n52 --> n99
  n86 --> n99
  n71 --> n100
  n72 --> n100
  n42 --> n100
  n84 --> n101
  n72 --> n101
  n65 --> n102
  n67 --> n102
  n79 --> n102
  n94 --> n103
  n95 --> n104
  n41 --> n105
  n56 --> n105
  n42 --> n105
  n77 --> n105
  n83 --> n106
  n52 --> n106
  n87 --> n106
  n100 --> n107
  n65 --> n108
  n67 --> n108
  n68 --> n108
  n106 --> n109
  n82 --> n110
  n92 --> n110
  n52 --> n110
  n110 --> n111
  n82 --> n112
  n98 --> n112
  n90 --> n112
  n84 --> n113
  n72 --> n113
  n73 --> n113
  n54 --> n113
  n57 --> n113
  n43 --> n114
  n44 --> n114
  n78 --> n114
  n65 --> n114
  n50 --> n114
  n71 --> n115
  n110 --> n115
  n80 --> n116
  n81 --> n116
  n94 --> n116
  n96 --> n117
  n115 --> n117
  n70 --> n118
  n62 --> n118
  n93 --> n118
  n47 --> n118
  n64 --> n118
  n116 --> n119
  n69 --> n119
  n51 --> n120
  n99 --> n120
  n113 --> n120
  n107 --> n121
  n120 --> n121
  n37 --> n121
  n77 --> n121
  n95 --> n122
  n121 --> n122
  n76 --> n122
  n105 --> n123
  n121 --> n123
  n101 --> n123
  n53 --> n123
  n55 --> n123
  n58 --> n124
  n88 --> n124
  n89 --> n124
  n59 --> n124
  n60 --> n124
  n61 --> n124
  n114 --> n124
  n64 --> n124
  n91 --> n124
  n102 --> n124
  n108 --> n124
  n119 --> n124
  n103 --> n124
  n121 --> n125
  n96 --> n125
  n97 --> n125
  n111 --> n125
  n115 --> n125
  n85 --> n125
  n74 --> n125
  n124 --> n126
  n124 --> n127
  n104 --> n128
  n123 --> n128
  n109 --> n128
  n75 --> n128
  n76 --> n128
  n70 --> n129
  n117 --> n129
  n125 --> n129
  n101 --> n129
  n128 --> n130
  n98 --> n130
  n36 --> n130
  n122 --> n130
  n118 --> n131
  n126 --> n131
  n127 --> n131
  n130 --> n132
  n112 --> n132
  n85 --> n132
  n35 --> n133
  n132 --> n133
  n93 --> n133
  n133 --> n134
  n38 --> n134
  n131 --> n134
  n129 --> n135
  n134 --> n135
  n39 --> n135
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `SpacetimeGravity.FlatSpace.flat_truss_has_no_curvature`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Complex.norm_mul_cos_arg<br/>Complex.norm_mul_sin_arg<br/>norm_pos_iff")]:::base
  n2[("Real.sqrt_mul<br/>Real.sqrt_sq")]:::base
  n3[("Continuous.comp<br/>Continuous.continuousAt<br/>Continuous.prodMk<br/>ContinuousAt.eventually_lt<br/>Convex.sum_mem<br/>FiniteDimensional.rclike_to_real<br/>and 9 more")]:::base
  n4[("Real.arcosh_cosh<br/>Real.arsinh_sinh<br/>Real.cosh_eq<br/>Real.cosh_neg<br/>Real.exp_log<br/>Real.exp_neg<br/>and 11 more")]:::base
  n5[("Real.arccos_cos<br/>Real.arccos_eq_pi_div_two_sub_arcsin<br/>Real.arcsin_neg<br/>Real.cos_sub<br/>Real.sin_pos_of_pos_of_lt_pi<br/>Real.sin_sq_add_cos_sq<br/>and 1 more")]:::base
  n6[("Real.mul_self_sqrt")]:::base
  n7[("Continuous.const_add<br/>Continuous.const_mul<br/>Continuous.continuousAt<br/>Continuous.fst<br/>Continuous.fun_smul<br/>Continuous.fun_sub<br/>and 9 more")]:::base
  n8[("Continuous.comp'<br/>Continuous.const_add<br/>Continuous.const_mul<br/>Continuous.continuousAt<br/>Continuous.fst<br/>Continuous.fun_smul<br/>and 12 more")]:::base
  n9[("Function.Periodic.intervalIntegrable<br/>Function.Periodic.intervalIntegral_add_eq<br/>IntervalIntegrable.congr_uIoo<br/>IntervalIntegrable.trans<br/>Real.cos_add_two_pi<br/>Real.cos_sub_int_mul_two_pi<br/>and 16 more")]:::base
  n10[("FiniteDimensional.rclike_to_real")]:::base
  n11[("Real.mul_self_sqrt")]:::base
  n12[("IntervalIntegrable.sum<br/>Real.locallyFinite_volume<br/>Real.pi_pos<br/>intervalIntegrable_const<br/>intervalIntegral.integral_const<br/>intervalIntegral.integral_finsetSum<br/>and 1 more")]:::base
  n13[("Continuous.const_add<br/>Continuous.fun_smul<br/>Continuous.tendsto<br/>ContinuousAt.const_add<br/>ContinuousAt.eventually_lt<br/>ContinuousAt.mul_const<br/>and 8 more")]:::base
  n14[("mem_of_mem_nhds")]:::base
  n15[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n16["FullGravity.jacobi_last"]:::proved
  n17("FullGravity.split"):::definition
  n18("FullGravity.table"):::definition
  n19("FullGravity.tri"):::definition
  n20("Matrix.toBlocks₁₁"):::definition
  n21("SpacetimeGravity.FlatSpace.Inside"):::definition
  n22("SpacetimeGravity.FlatSpace.Within"):::definition
  n23("SpacetimeGravity.FlatSpace.fills"):::definition
  n24("SpacetimeGravity.FlatSpace.form"):::definition
  n25["SpacetimeGravity.FlatSpace.has_angle"]:::proved
  n26("SpacetimeGravity.FlatSpace.meet"):::definition
  n27("SpacetimeGravity.FlatSpace.oneTime"):::definition
  n28("SpacetimeGravity.FlatSpace.side"):::definition
  n29("SpacetimeGravity.FlatSpace.weigh"):::definition
  n30("SpacetimeGravity.SolidWith"):::definition
  n31("SpacetimeGravity.gap"):::definition
  n32("SpacetimeGravity.turn"):::definition
  n33("FullGravity.area16"):::definition
  n34("FullGravity.heron3"):::definition
  n35("FullGravity.room"):::definition
  n36["FullGravity.split_inr"]:::proved
  n37["FullGravity.table_symm"]:::proved
  n38("FullGravity.wall"):::definition
  n39("SpacetimeGravity.FlatSpace.Frame"):::definition
  n40("SpacetimeGravity.FlatSpace.Surrounds"):::definition
  n41["SpacetimeGravity.FlatSpace.form_add"]:::proved
  n42["SpacetimeGravity.FlatSpace.form_smul"]:::proved
  n43["SpacetimeGravity.FlatSpace.form_sub"]:::proved
  n44["SpacetimeGravity.FlatSpace.form_symm"]:::proved
  n45["SpacetimeGravity.FlatSpace.inside_swap"]:::proved
  n46["SpacetimeGravity.FlatSpace.meet_swap"]:::proved
  n47("SpacetimeGravity.FlatSpace.shadow"):::definition
  n48["SpacetimeGravity.FlatSpace.side_swap"]:::proved
  n49["SpacetimeGravity.FlatSpace.square_to_three"]:::proved
  n50["SpacetimeGravity.FlatSpace.tri_mem"]:::proved
  n51["SpacetimeGravity.FlatSpace.tri_sub"]:::proved
  n52["SpacetimeGravity.FlatSpace.turn_scale"]:::proved
  n53["SpacetimeGravity.FlatSpace.two_over"]:::proved
  n54["SpacetimeGravity.FlatSpace.weights_inside"]:::proved
  n55["SpacetimeGravity.FlatSpace.within_swap"]:::proved
  n56("SpacetimeGravity.block"):::definition
  n57["SpacetimeGravity.boost_is_difference"]:::proved
  n58["SpacetimeGravity.gap_symm"]:::proved
  n59["FullGravity.corner_det"]:::proved
  n60["FullGravity.room_eq"]:::proved
  n61["FullGravity.wall_perm"]:::proved
  n62("SpacetimeGravity.FlatSpace.EndOn"):::definition
  n63["SpacetimeGravity.FlatSpace.inside_iff"]:::proved
  n64["SpacetimeGravity.FlatSpace.square_to_time"]:::proved
  n65["SpacetimeGravity.FlatSpace.tri_has"]:::proved
  n66["SpacetimeGravity.FlatSpace.turn_is_angle"]:::proved
  n67["SpacetimeGravity.FlatSpace.turn_walls"]:::proved
  n68["SpacetimeGravity.FlatSpace.within_iff"]:::proved
  n69["SpacetimeGravity.block_diag"]:::proved
  n70["FullGravity.corner_table"]:::proved
  n71["FullGravity.wall_symm"]:::proved
  n72("SpacetimeGravity.FlatSpace.OnceRound"):::definition
  n73["SpacetimeGravity.FlatSpace.angles_around"]:::proved
  n74["SpacetimeGravity.FlatSpace.det_of_room"]:::proved
  n75["SpacetimeGravity.FlatSpace.form_gap"]:::proved
  n76["SpacetimeGravity.FlatSpace.form_smul_both"]:::proved
  n77["SpacetimeGravity.FlatSpace.form_sum"]:::proved
  n78("SpacetimeGravity.angle"):::definition
  n79["SpacetimeGravity.block_symm"]:::proved
  n80("SpacetimeGravity.FlatSpace.flatStruts"):::definition
  n81["SpacetimeGravity.FlatSpace.unit_of"]:::proved
  n82("SpacetimeGravity.Solid"):::definition
  n83("SpacetimeGravity.whole"):::definition
  n84["SpacetimeGravity.FlatSpace.same_end"]:::proved
  n85["SpacetimeGravity.FlatSpace.shadow_weights"]:::proved
  n86["SpacetimeGravity.tri_area"]:::proved
  n87["SpacetimeGravity.FlatSpace.area_edges"]:::proved
  n88["SpacetimeGravity.FlatSpace.flat_gap"]:::proved
  n89["SpacetimeGravity.FlatSpace.next_corner"]:::proved
  n90["SpacetimeGravity.FlatSpace.shadow_plane"]:::proved
  n91["SpacetimeGravity.FlatSpace.EndOn.sum"]:::proved
  n92["SpacetimeGravity.FlatSpace.OnceRound.oriented"]:::proved
  n93("SpacetimeGravity.Real31"):::definition
  n94["SpacetimeGravity.FlatSpace.table_weights"]:::proved
  n95["SpacetimeGravity.FlatSpace.corner_covers"]:::proved
  n96("SpacetimeGravity.missing"):::definition
  n97["SpacetimeGravity.FlatSpace.plane_in_space"]:::proved
  n98["SpacetimeGravity.FlatSpace.wall_from_normal"]:::proved
  n99["SpacetimeGravity.FlatSpace.weigh_bijective"]:::proved
  n100["FullGravity.area_last"]:::proved
  n101["SpacetimeGravity.FlatSpace.plane_with_time"]:::proved
  n102["SpacetimeGravity.FlatSpace.reach"]:::proved
  n103["FullGravity.hinge_area"]:::proved
  n104["SpacetimeGravity.FlatSpace.shadows_thick"]:::proved
  n105["SpacetimeGravity.FlatSpace.boosts_close_around"]:::proved
  n106["SpacetimeGravity.FlatSpace.turns_close"]:::proved
  n107["SpacetimeGravity.FlatSpace.wall_shadow"]:::proved
  n108["SpacetimeGravity.FlatSpace.shadows_go_round"]:::proved
  n109["SpacetimeGravity.FlatSpace.walls_shadow"]:::proved
  n110["SpacetimeGravity.tri_room"]:::proved
  n111["SpacetimeGravity.tri_area_ne"]:::proved
  n112["SpacetimeGravity.FlatSpace.angle_is_turn"]:::proved
  n113["SpacetimeGravity.FlatSpace.flat_truss_has_no_curvature"]:::proved
  n0 --> n16
  n15 --> n1
  n1 --> n25
  n0 --> n36
  n0 --> n37
  n0 --> n41
  n0 --> n42
  n0 --> n43
  n0 --> n44
  n0 --> n45
  n0 --> n46
  n0 --> n48
  n0 --> n49
  n0 --> n50
  n0 --> n51
  n15 --> n2
  n2 --> n52
  n0 --> n53
  n15 --> n3
  n3 --> n54
  n0 --> n55
  n15 --> n4
  n4 --> n57
  n0 --> n58
  n0 --> n59
  n0 --> n60
  n0 --> n61
  n0 --> n63
  n0 --> n64
  n15 --> n5
  n5 --> n66
  n0 --> n68
  n0 --> n69
  n0 --> n70
  n15 --> n6
  n6 --> n81
  n15 --> n7
  n7 --> n84
  n0 --> n86
  n0 --> n88
  n15 --> n8
  n8 --> n89
  n15 --> n9
  n9 --> n95
  n15 --> n10
  n10 --> n99
  n15 --> n11
  n11 --> n101
  n15 --> n12
  n12 --> n106
  n15 --> n13
  n13 --> n108
  n15 --> n14
  n14 --> n113
  n15 --> n0
  n18 --> n33
  n18 --> n34
  n18 --> n35
  n17 --> n36
  n18 --> n37
  n18 --> n38
  n24 --> n39
  n23 --> n40
  n24 --> n41
  n24 --> n42
  n24 --> n43
  n24 --> n44
  n21 --> n45
  n26 --> n46
  n24 --> n47
  n28 --> n48
  n24 --> n49
  n19 --> n50
  n19 --> n51
  n32 --> n52
  n19 --> n53
  n29 --> n54
  n22 --> n55
  n31 --> n56
  n32 --> n57
  n31 --> n58
  n34 --> n59
  n35 --> n60
  n38 --> n61
  n47 --> n62
  n21 --> n63
  n28 --> n63
  n24 --> n64
  n27 --> n64
  n50 --> n65
  n26 --> n66
  n32 --> n66
  n52 --> n67
  n22 --> n68
  n28 --> n68
  n56 --> n69
  n17 --> n70
  n18 --> n70
  n20 --> n70
  n37 --> n71
  n38 --> n71
  n21 --> n72
  n22 --> n72
  n28 --> n72
  n50 --> n73
  n51 --> n73
  n60 --> n74
  n43 --> n75
  n44 --> n75
  n42 --> n76
  n44 --> n76
  n41 --> n77
  n42 --> n77
  n38 --> n78
  n32 --> n78
  n56 --> n79
  n58 --> n79
  n75 --> n80
  n76 --> n81
  n35 --> n82
  n38 --> n82
  n30 --> n82
  n33 --> n83
  n31 --> n83
  n32 --> n83
  n72 --> n84
  n63 --> n84
  n77 --> n85
  n47 --> n85
  n33 --> n86
  n19 --> n86
  n56 --> n86
  n33 --> n87
  n75 --> n87
  n80 --> n88
  n31 --> n88
  n72 --> n89
  n63 --> n89
  n68 --> n89
  n39 --> n90
  n41 --> n90
  n42 --> n90
  n44 --> n90
  n47 --> n90
  n62 --> n91
  n85 --> n91
  n72 --> n92
  n45 --> n92
  n48 --> n92
  n55 --> n92
  n82 --> n93
  n56 --> n93
  n18 --> n94
  n75 --> n94
  n77 --> n94
  n25 --> n95
  n63 --> n95
  n66 --> n95
  n68 --> n95
  n19 --> n96
  n78 --> n96
  n56 --> n96
  n83 --> n96
  n39 --> n97
  n41 --> n97
  n49 --> n97
  n64 --> n97
  n81 --> n97
  n38 --> n98
  n94 --> n98
  n94 --> n99
  n29 --> n99
  n59 --> n100
  n70 --> n100
  n16 --> n100
  n36 --> n100
  n71 --> n100
  n39 --> n101
  n41 --> n101
  n43 --> n101
  n49 --> n101
  n64 --> n101
  n81 --> n101
  n91 --> n102
  n90 --> n102
  n29 --> n102
  n33 --> n103
  n100 --> n103
  n61 --> n103
  n102 --> n104
  n28 --> n104
  n92 --> n105
  n46 --> n105
  n89 --> n105
  n84 --> n105
  n57 --> n105
  n92 --> n106
  n95 --> n106
  n46 --> n106
  n26 --> n107
  n104 --> n107
  n98 --> n107
  n99 --> n107
  n72 --> n108
  n40 --> n108
  n43 --> n108
  n104 --> n108
  n65 --> n108
  n54 --> n108
  n46 --> n109
  n48 --> n109
  n107 --> n109
  n103 --> n110
  n60 --> n110
  n82 --> n110
  n69 --> n110
  n79 --> n110
  n86 --> n110
  n110 --> n111
  n74 --> n112
  n67 --> n112
  n109 --> n112
  n78 --> n112
  n112 --> n113
  n73 --> n113
  n87 --> n113
  n105 --> n113
  n88 --> n113
  n97 --> n113
  n101 --> n113
  n108 --> n113
  n106 --> n113
  n53 --> n113
  n93 --> n113
  n96 --> n113
  n111 --> n113
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `NearFlat.near_flat_law_in_time`

```mermaid
flowchart BT
  n0[("Filter.Eventually.self_of_nhds<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.fun_sum<br/>HasDerivAt.mul<br/>HasDerivAt.unique<br/>hasDerivAt_const")]:::base
  n1[("AddGroup.continuousConstSMul_int<br/>Differentiable.const_smul<br/>Differentiable.fun_finsetProd<br/>Differentiable.fun_sum")]:::base
  n2[("Algebra and logic<br/>(Mathlib)")]:::base
  n3[("AddGroup.continuousConstSMul_int<br/>ContDiff.const_smul<br/>ContDiff.sum<br/>Units.continuousConstSMul<br/>contDiff_prod")]:::base
  n4[("HasDerivAt.const_add<br/>hasDerivAt_const<br/>hasDerivAt_id<br/>hasDerivAt_pi")]:::base
  n5[("ContDiffAt.differentiableAt<br/>ContDiffAt.fderiv_right<br/>DifferentiableAt.clm_apply<br/>RingHomIsometric.ids<br/>differentiableAt_const")]:::base
  n6[("ContinuousLinearMap.continuousSemilinearMapClass")]:::base
  n7[("Differentiable.div_const<br/>Differentiable.neg<br/>differentiable_const")]:::base
  n8[("contDiff_apply<br/>contDiff_const")]:::base
  n9[("DifferentiableAt.hasFDerivAt<br/>HasDerivAt.unique<br/>HasFDerivAt.comp_hasDerivAt")]:::base
  n10[("ContDiff.div_const<br/>ContDiff.neg<br/>contDiff_const")]:::base
  n11[("ContDiff.contDiffAt<br/>ContDiffAt.add<br/>ContDiffAt.comp<br/>ContDiffAt.congr_of_eventuallyEq<br/>ContDiffAt.continuousAt<br/>ContDiffAt.div<br/>and 12 more")]:::base
  n12[("Differentiable.const_add<br/>differentiable_const<br/>differentiable_id")]:::base
  n13[("ContinuousAt.eventually_lt<br/>ContinuousAt.pow<br/>HasDerivAt.comp<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.const_add<br/>and 8 more")]:::base
  n14[("ContDiff.div_const<br/>ContDiff.pow<br/>ContDiff.sub<br/>ContDiff.sum")]:::base
  n15[("ContDiffAt.differentiableAt")]:::base
  n16[("ContDiffAt.differentiableAt")]:::base
  n17[("contDiff_const")]:::base
  n18[("Differentiable.div_const<br/>Differentiable.fun_sum<br/>Differentiable.pow<br/>Differentiable.sub")]:::base
  n19[("DifferentiableAt.congr_of_eventuallyEq")]:::base
  n20[("Continuous.div_const<br/>Continuous.matrix_adjugate<br/>Continuous.matrix_det<br/>Continuous.matrix_elem<br/>Continuous.mul<br/>Continuous.neg<br/>and 7 more")]:::base
  n21[("ContDiffAt.differentiableAt<br/>DifferentiableAt.hasFDerivAt<br/>HasDerivAt.fun_sum<br/>HasDerivAt.mul<br/>HasFDerivAt.comp_hasDerivAt")]:::base
  n22[("DifferentiableAt.abs<br/>DifferentiableAt.continuousAt<br/>DifferentiableAt.div<br/>DifferentiableAt.hasDerivAt<br/>DifferentiableAt.mul<br/>DifferentiableAt.sqrt<br/>and 1 more")]:::base
  n23[("Continuous.continuousAt<br/>ContinuousAt.eventually_lt<br/>ContinuousAt.eventually_ne<br/>Differentiable.continuous<br/>DifferentiableAt.abs<br/>DifferentiableAt.div<br/>and 10 more")]:::base
  n24[("HasDerivAt.differentiableAt")]:::base
  n25[("Real.sqrt_div'<br/>Real.sqrt_mul<br/>Real.sqrt_pos<br/>Real.sqrt_sq")]:::base
  n26[("DifferentiableAt.abs<br/>DifferentiableAt.div_const<br/>DifferentiableAt.sqrt")]:::base
  n27[("Continuous.continuousAt<br/>ContinuousAt.eventually_lt<br/>Differentiable.continuous<br/>DifferentiableAt.hasDerivAt<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.div_const<br/>and 4 more")]:::base
  n28[("ContDiff.contDiffAt<br/>ContDiff.continuous<br/>ContDiff.mul<br/>ContDiffAt.comp<br/>ContDiffAt.congr_of_eventuallyEq<br/>ContDiffAt.div_const<br/>and 8 more")]:::base
  n29[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n30["FullGravity.closing_costs_nothing"]:::proved
  n31["FullGravity.det_smooth"]:::proved
  n32["FullGravity.jacobi_last"]:::proved
  n33("FullGravity.split"):::definition
  n34("FullGravity.table"):::definition
  n35("FullGravity.tri"):::definition
  n36("Matrix.toBlocks₁₁"):::definition
  n37["NearFlat.det_twice"]:::proved
  n38["NearFlat.one_strut"]:::proved
  n39["NearFlat.slope_smooth"]:::proved
  n40["NearFlat.slope_sum"]:::proved
  n41("Regge4"):::definition
  n42("SpacetimeGravity.SolidWith"):::definition
  n43("SpacetimeGravity.gap"):::definition
  n44("SpacetimeGravity.turn"):::definition
  n45("FullGravity.Hinge"):::definition
  n46("FullGravity.area16"):::definition
  n47("FullGravity.heron3"):::definition
  n48("FullGravity.room"):::definition
  n49["FullGravity.split_inr"]:::proved
  n50["FullGravity.table_smooth"]:::proved
  n51["FullGravity.table_symm"]:::proved
  n52("FullGravity.wall"):::definition
  n53("NearFlat.Smooth"):::definition
  n54["NearFlat.gap_twice"]:::proved
  n55("NearFlat.left"):::definition
  n56("NearFlat.linear"):::definition
  n57["NearFlat.slope"]:::proved
  n58["NearFlat.table_twice"]:::proved
  n59["NearFlat.turn_twice"]:::proved
  n60("SpacetimeGravity.block"):::definition
  n61["SpacetimeGravity.gap_smooth"]:::proved
  n62["SpacetimeGravity.gap_symm"]:::proved
  n63["SpacetimeGravity.turn_moves"]:::proved
  n64["FullGravity.corner_det"]:::proved
  n65["FullGravity.room_eq"]:::proved
  n66["FullGravity.wall_perm"]:::proved
  n67["FullGravity.walls_close"]:::proved
  n68["NearFlat.area16_twice"]:::proved
  n69["SpacetimeGravity.block_diag"]:::proved
  n70["FullGravity.corner_table"]:::proved
  n71["FullGravity.wall_symm"]:::proved
  n72("SpacetimeGravity.angle"):::definition
  n73["SpacetimeGravity.block_symm"]:::proved
  n74("SpacetimeGravity.hingeArea"):::definition
  n75["FullGravity.wall_smooth"]:::proved
  n76["NearFlat.area_slope"]:::proved
  n77["NearFlat.missing_slope"]:::proved
  n78["NearFlat.wall_twice"]:::proved
  n79("SpacetimeGravity.Solid"):::definition
  n80["SpacetimeGravity.area_smooth"]:::proved
  n81("SpacetimeGravity.whole"):::definition
  n82["SpacetimeGravity.tri_area"]:::proved
  n83["NearFlat.dArea_smooth"]:::proved
  n84("SpacetimeGravity.Real31"):::definition
  n85["SpacetimeGravity.real31_open"]:::proved
  n86("SpacetimeGravity.missing"):::definition
  n87["FullGravity.area_last"]:::proved
  n88["NearFlat.near_flat_law"]:::proved
  n89["SpacetimeGravity.angle_moves"]:::proved
  n90["FullGravity.hinge_area"]:::proved
  n91["SpacetimeGravity.schlafli_block"]:::proved
  n92["SpacetimeGravity.turn_changes"]:::proved
  n93["SpacetimeGravity.tri_room"]:::proved
  n94["SpacetimeGravity.tri_area_ne"]:::proved
  n95["SpacetimeGravity.tri_hingeArea"]:::proved
  n96["SpacetimeGravity.hingeArea_smooth"]:::proved
  n97["SpacetimeGravity.missing_moves"]:::proved
  n98["SpacetimeGravity.schlafli_truss"]:::proved
  n99("SpacetimeGravity.trussSpacetime"):::definition
  n100["NearFlat.spacetime_smooth"]:::proved
  n101["NearFlat.near_flat_law_in_time"]:::proved
  n29 --> n0
  n0 --> n30
  n29 --> n1
  n1 --> n31
  n2 --> n32
  n29 --> n3
  n3 --> n37
  n29 --> n4
  n4 --> n38
  n29 --> n5
  n5 --> n39
  n29 --> n6
  n6 --> n40
  n2 --> n49
  n29 --> n7
  n7 --> n50
  n2 --> n51
  n29 --> n8
  n8 --> n54
  n29 --> n9
  n9 --> n57
  n29 --> n10
  n10 --> n58
  n29 --> n11
  n11 --> n59
  n29 --> n12
  n12 --> n61
  n2 --> n62
  n29 --> n13
  n13 --> n63
  n2 --> n64
  n2 --> n65
  n2 --> n66
  n2 --> n67
  n29 --> n14
  n14 --> n68
  n2 --> n69
  n2 --> n70
  n29 --> n15
  n15 --> n76
  n29 --> n16
  n16 --> n77
  n29 --> n17
  n17 --> n78
  n29 --> n18
  n18 --> n80
  n2 --> n82
  n29 --> n19
  n19 --> n83
  n29 --> n20
  n20 --> n85
  n29 --> n21
  n21 --> n88
  n29 --> n22
  n22 --> n89
  n29 --> n23
  n23 --> n91
  n29 --> n24
  n24 --> n92
  n29 --> n25
  n25 --> n95
  n29 --> n26
  n26 --> n96
  n29 --> n27
  n27 --> n97
  n29 --> n28
  n28 --> n100
  n29 --> n2
  n35 --> n45
  n34 --> n46
  n34 --> n47
  n34 --> n48
  n33 --> n49
  n34 --> n50
  n34 --> n51
  n34 --> n52
  n41 --> n53
  n43 --> n54
  n41 --> n55
  n41 --> n56
  n38 --> n57
  n34 --> n58
  n44 --> n59
  n43 --> n60
  n43 --> n61
  n43 --> n62
  n44 --> n63
  n47 --> n64
  n48 --> n65
  n52 --> n66
  n52 --> n67
  n46 --> n68
  n60 --> n69
  n33 --> n70
  n34 --> n70
  n36 --> n70
  n51 --> n71
  n52 --> n71
  n52 --> n72
  n44 --> n72
  n60 --> n73
  n62 --> n73
  n46 --> n74
  n43 --> n74
  n31 --> n75
  n50 --> n75
  n52 --> n75
  n53 --> n76
  n57 --> n76
  n53 --> n77
  n57 --> n77
  n52 --> n78
  n37 --> n78
  n58 --> n78
  n48 --> n79
  n52 --> n79
  n42 --> n79
  n46 --> n80
  n61 --> n80
  n46 --> n81
  n43 --> n81
  n44 --> n81
  n46 --> n82
  n35 --> n82
  n60 --> n82
  n76 --> n83
  n39 --> n83
  n79 --> n84
  n60 --> n84
  n84 --> n85
  n35 --> n86
  n72 --> n86
  n60 --> n86
  n81 --> n86
  n64 --> n87
  n70 --> n87
  n32 --> n87
  n49 --> n87
  n71 --> n87
  n83 --> n88
  n55 --> n88
  n56 --> n88
  n77 --> n88
  n40 --> n88
  n75 --> n89
  n79 --> n89
  n72 --> n89
  n63 --> n89
  n46 --> n90
  n87 --> n90
  n66 --> n90
  n30 --> n91
  n71 --> n91
  n67 --> n91
  n89 --> n91
  n84 --> n92
  n89 --> n92
  n61 --> n92
  n90 --> n93
  n65 --> n93
  n79 --> n93
  n69 --> n93
  n73 --> n93
  n82 --> n93
  n93 --> n94
  n74 --> n95
  n93 --> n95
  n45 --> n96
  n84 --> n96
  n80 --> n96
  n74 --> n96
  n94 --> n96
  n45 --> n97
  n80 --> n97
  n86 --> n97
  n94 --> n97
  n92 --> n97
  n45 --> n98
  n84 --> n98
  n61 --> n98
  n91 --> n98
  n95 --> n98
  n41 --> n99
  n96 --> n99
  n97 --> n99
  n85 --> n99
  n98 --> n99
  n53 --> n100
  n68 --> n100
  n54 --> n100
  n59 --> n100
  n78 --> n100
  n99 --> n100
  n88 --> n101
  n100 --> n101
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `NearFlat.moving_nodes_invisible`

```mermaid
flowchart BT
  n0[("Filter.Eventually.self_of_nhds<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.fun_sum<br/>HasDerivAt.mul<br/>HasDerivAt.unique<br/>hasDerivAt_const")]:::base
  n1[("AddGroup.continuousConstSMul_int<br/>Differentiable.const_smul<br/>Differentiable.fun_finsetProd<br/>Differentiable.fun_sum")]:::base
  n2[("Algebra and logic<br/>(Mathlib)")]:::base
  n3[("AddGroup.continuousConstSMul_int<br/>ContDiff.const_smul<br/>ContDiff.sum<br/>Units.continuousConstSMul<br/>contDiff_prod")]:::base
  n4[("Differentiable.div_const<br/>Differentiable.neg<br/>differentiable_const")]:::base
  n5[("contDiff_apply<br/>contDiff_const")]:::base
  n6[("ContDiff.div_const<br/>ContDiff.neg<br/>contDiff_const")]:::base
  n7[("Real.sqrt_mul<br/>Real.sqrt_sq")]:::base
  n8[("ContDiff.contDiffAt<br/>ContDiffAt.add<br/>ContDiffAt.comp<br/>ContDiffAt.congr_of_eventuallyEq<br/>ContDiffAt.continuousAt<br/>ContDiffAt.div<br/>and 12 more")]:::base
  n9[("Real.arcosh_cosh<br/>Real.arsinh_sinh<br/>Real.cosh_eq<br/>Real.cosh_neg<br/>Real.exp_log<br/>Real.exp_neg<br/>and 11 more")]:::base
  n10[("Differentiable.const_add<br/>differentiable_const<br/>differentiable_id")]:::base
  n11[("ContinuousAt.eventually_lt<br/>ContinuousAt.pow<br/>HasDerivAt.comp<br/>HasDerivAt.congr_deriv<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.const_add<br/>and 8 more")]:::base
  n12[("ContDiff.div_const<br/>ContDiff.pow<br/>ContDiff.sub<br/>ContDiff.sum")]:::base
  n13[("Complex.exp_eq_one_iff<br/>Complex.exp_mul_I<br/>Complex.exp_natCast_mul<br/>Complex.exp_sum<br/>Complex.ofReal_cos<br/>Complex.ofReal_sin<br/>and 6 more")]:::base
  n14[("Continuous.comp'<br/>Continuous.const_add<br/>Continuous.const_mul<br/>Continuous.fun_pow<br/>Continuous.fun_sub<br/>continuous_apply<br/>and 2 more")]:::base
  n15[("Real.sq_sqrt<br/>Real.sqrt_pos")]:::base
  n16[("contDiff_const")]:::base
  n17[("Differentiable.div_const<br/>Differentiable.fun_sum<br/>Differentiable.pow<br/>Differentiable.sub")]:::base
  n18[("Continuous.comp'<br/>Continuous.const_add<br/>Continuous.const_mul<br/>Continuous.fun_sub<br/>Continuous.prodMk<br/>continuous_add<br/>and 2 more")]:::base
  n19[("Continuous.div_const<br/>Continuous.matrix_adjugate<br/>Continuous.matrix_det<br/>Continuous.matrix_elem<br/>Continuous.mul<br/>Continuous.neg<br/>and 7 more")]:::base
  n20[("DifferentiableAt.abs<br/>DifferentiableAt.continuousAt<br/>DifferentiableAt.div<br/>DifferentiableAt.hasDerivAt<br/>DifferentiableAt.mul<br/>DifferentiableAt.sqrt<br/>and 1 more")]:::base
  n21[("Continuous.continuousAt<br/>ContinuousAt.eventually_lt<br/>ContinuousAt.eventually_ne<br/>Differentiable.continuous<br/>DifferentiableAt.abs<br/>DifferentiableAt.div<br/>and 10 more")]:::base
  n22[("HasDerivAt.differentiableAt")]:::base
  n23[("Real.sqrt_div'<br/>Real.sqrt_mul<br/>Real.sqrt_pos<br/>Real.sqrt_sq")]:::base
  n24[("DifferentiableAt.abs<br/>DifferentiableAt.div_const<br/>DifferentiableAt.sqrt")]:::base
  n25[("Continuous.continuousAt<br/>ContinuousAt.eventually_lt<br/>Differentiable.continuous<br/>DifferentiableAt.hasDerivAt<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.div_const<br/>and 4 more")]:::base
  n26[("ContDiff.contDiffAt<br/>ContDiff.continuous<br/>ContDiff.mul<br/>ContDiffAt.comp<br/>ContDiffAt.congr_of_eventuallyEq<br/>ContDiffAt.div_const<br/>and 8 more")]:::base
  n27[("ContDiffAt.continuousAt<br/>Continuous.continuousAt<br/>Continuous.mul<br/>ContinuousAt.comp<br/>ContinuousAt.eventually_lt<br/>ContinuousAt.eventually_mem<br/>and 6 more")]:::base
  n28[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n29["FullGravity.closing_costs_nothing"]:::proved
  n30["FullGravity.det_smooth"]:::proved
  n31["FullGravity.jacobi_last"]:::proved
  n32("FullGravity.split"):::definition
  n33("FullGravity.table"):::definition
  n34("FullGravity.tri"):::definition
  n35("Matrix.toBlocks₁₁"):::definition
  n36("NearFlat.Layout"):::definition
  n37("NearFlat.Spots"):::definition
  n38("NearFlat.co"):::definition
  n39("NearFlat.cross"):::definition
  n40["NearFlat.det_twice"]:::proved
  n41("NearFlat.dot2"):::definition
  n42["NearFlat.five_places"]:::proved
  n43["NearFlat.same_triangle"]:::proved
  n44("NearFlat.vol"):::definition
  n45("Regge4"):::definition
  n46("SpacetimeGravity.SolidWith"):::definition
  n47("SpacetimeGravity.gap"):::definition
  n48("SpacetimeGravity.turn"):::definition
  n49("FullGravity.Hinge"):::definition
  n50("FullGravity.area16"):::definition
  n51("FullGravity.heron3"):::definition
  n52("FullGravity.room"):::definition
  n53["FullGravity.split_inr"]:::proved
  n54["FullGravity.table_smooth"]:::proved
  n55["FullGravity.table_symm"]:::proved
  n56("FullGravity.wall"):::definition
  n57("NearFlat.Layout.casesOn"):::definition
  n58["NearFlat.Layout.mk.congr_simp"]:::proved
  n59("NearFlat.Layout.move"):::definition
  n60["NearFlat.Layout.self"]:::proved
  n61("NearFlat.Layout.struts"):::definition
  n62("NearFlat.Ring"):::definition
  n63("NearFlat.Smooth"):::definition
  n64("NearFlat.across"):::definition
  n65["NearFlat.co_scale"]:::proved
  n66["NearFlat.gap_twice"]:::proved
  n67["NearFlat.reach"]:::proved
  n68["NearFlat.table_twice"]:::proved
  n69["NearFlat.turn_scale"]:::proved
  n70["NearFlat.turn_twice"]:::proved
  n71["NearFlat.vol_flat"]:::proved
  n72["NearFlat.vol_swap"]:::proved
  n73("SpacetimeGravity.block"):::definition
  n74["SpacetimeGravity.boost_is_difference"]:::proved
  n75["SpacetimeGravity.gap_smooth"]:::proved
  n76["SpacetimeGravity.gap_symm"]:::proved
  n77["SpacetimeGravity.turn_moves"]:::proved
  n78["FullGravity.corner_det"]:::proved
  n79["FullGravity.room_eq"]:::proved
  n80["FullGravity.wall_perm"]:::proved
  n81["FullGravity.walls_close"]:::proved
  n82["NearFlat.Spots.all"]:::proved
  n83["NearFlat.across_mix"]:::proved
  n84["NearFlat.area16_twice"]:::proved
  n85["NearFlat.sizes_out"]:::proved
  n86["NearFlat.vol_across"]:::proved
  n87["NearFlat.wall_column"]:::proved
  n88["SpacetimeGravity.block_diag"]:::proved
  n89["FullGravity.corner_table"]:::proved
  n90["FullGravity.wall_symm"]:::proved
  n91["NearFlat.Spots.sum"]:::proved
  n92["NearFlat.round_angles"]:::proved
  n93["NearFlat.struts_move"]:::proved
  n94("SpacetimeGravity.angle"):::definition
  n95["SpacetimeGravity.block_symm"]:::proved
  n96("SpacetimeGravity.hingeArea"):::definition
  n97["FullGravity.wall_smooth"]:::proved
  n98["NearFlat.Layout.move_zero"]:::proved
  n99("NearFlat.Ring.size"):::definition
  n100["NearFlat.round_boosts"]:::proved
  n101["NearFlat.wall_twice"]:::proved
  n102("SpacetimeGravity.Solid"):::definition
  n103["SpacetimeGravity.area_smooth"]:::proved
  n104("SpacetimeGravity.whole"):::definition
  n105("NearFlat.Ring.Onward"):::definition
  n106["NearFlat.layout_block"]:::proved
  n107["SpacetimeGravity.tri_area"]:::proved
  n108["NearFlat.size_move"]:::proved
  n109["NearFlat.table_size"]:::proved
  n110["NearFlat.unit_direction"]:::proved
  n111("SpacetimeGravity.Real31"):::definition
  n112["SpacetimeGravity.real31_open"]:::proved
  n113("SpacetimeGravity.missing"):::definition
  n114["NearFlat.angle_symm"]:::proved
  n115["NearFlat.flat_column"]:::proved
  n116["FullGravity.area_last"]:::proved
  n117["SpacetimeGravity.angle_moves"]:::proved
  n118["FullGravity.hinge_area"]:::proved
  n119["SpacetimeGravity.schlafli_block"]:::proved
  n120["SpacetimeGravity.turn_changes"]:::proved
  n121["NearFlat.missing_round"]:::proved
  n122["NearFlat.flat_angle"]:::proved
  n123["SpacetimeGravity.tri_room"]:::proved
  n124["SpacetimeGravity.tri_area_ne"]:::proved
  n125["SpacetimeGravity.tri_hingeArea"]:::proved
  n126["SpacetimeGravity.hingeArea_smooth"]:::proved
  n127["SpacetimeGravity.missing_moves"]:::proved
  n128["SpacetimeGravity.schlafli_truss"]:::proved
  n129("SpacetimeGravity.trussSpacetime"):::definition
  n130["NearFlat.ring_angle"]:::proved
  n131["NearFlat.spacetime_smooth"]:::proved
  n132["NearFlat.flat_round"]:::proved
  n133["NearFlat.moving_nodes_invisible"]:::proved
  n28 --> n0
  n0 --> n29
  n28 --> n1
  n1 --> n30
  n2 --> n31
  n28 --> n3
  n3 --> n40
  n2 --> n42
  n2 --> n43
  n2 --> n53
  n28 --> n4
  n4 --> n54
  n2 --> n55
  n2 --> n58
  n2 --> n60
  n2 --> n65
  n28 --> n5
  n5 --> n66
  n2 --> n67
  n28 --> n6
  n6 --> n68
  n28 --> n7
  n7 --> n69
  n28 --> n8
  n8 --> n70
  n2 --> n71
  n2 --> n72
  n28 --> n9
  n9 --> n74
  n28 --> n10
  n10 --> n75
  n2 --> n76
  n28 --> n11
  n11 --> n77
  n2 --> n78
  n2 --> n79
  n2 --> n80
  n2 --> n81
  n2 --> n83
  n28 --> n12
  n12 --> n84
  n2 --> n86
  n2 --> n87
  n2 --> n88
  n2 --> n89
  n28 --> n13
  n13 --> n92
  n28 --> n14
  n14 --> n93
  n28 --> n15
  n15 --> n100
  n28 --> n16
  n16 --> n101
  n28 --> n17
  n17 --> n103
  n2 --> n107
  n28 --> n18
  n18 --> n108
  n28 --> n19
  n19 --> n112
  n28 --> n20
  n20 --> n117
  n28 --> n21
  n21 --> n119
  n28 --> n22
  n22 --> n120
  n28 --> n23
  n23 --> n125
  n28 --> n24
  n24 --> n126
  n28 --> n25
  n25 --> n127
  n28 --> n26
  n26 --> n131
  n28 --> n27
  n27 --> n133
  n28 --> n2
  n34 --> n49
  n33 --> n50
  n33 --> n51
  n33 --> n52
  n32 --> n53
  n33 --> n54
  n33 --> n55
  n33 --> n56
  n36 --> n57
  n36 --> n58
  n36 --> n59
  n36 --> n60
  n36 --> n61
  n34 --> n62
  n45 --> n63
  n44 --> n64
  n38 --> n65
  n47 --> n66
  n44 --> n67
  n33 --> n68
  n48 --> n69
  n48 --> n70
  n44 --> n71
  n44 --> n72
  n47 --> n73
  n48 --> n74
  n47 --> n75
  n47 --> n76
  n48 --> n77
  n51 --> n78
  n52 --> n79
  n56 --> n80
  n56 --> n81
  n37 --> n82
  n42 --> n82
  n64 --> n83
  n50 --> n84
  n69 --> n85
  n64 --> n86
  n56 --> n87
  n73 --> n88
  n32 --> n89
  n33 --> n89
  n35 --> n89
  n55 --> n90
  n56 --> n90
  n82 --> n91
  n39 --> n92
  n41 --> n92
  n48 --> n92
  n59 --> n93
  n61 --> n93
  n56 --> n94
  n48 --> n94
  n73 --> n95
  n76 --> n95
  n50 --> n96
  n47 --> n96
  n30 --> n97
  n54 --> n97
  n56 --> n97
  n57 --> n98
  n58 --> n98
  n59 --> n98
  n36 --> n99
  n62 --> n99
  n44 --> n99
  n39 --> n100
  n41 --> n100
  n74 --> n100
  n56 --> n101
  n40 --> n101
  n68 --> n101
  n52 --> n102
  n56 --> n102
  n46 --> n102
  n50 --> n103
  n75 --> n103
  n50 --> n104
  n47 --> n104
  n48 --> n104
  n99 --> n105
  n60 --> n106
  n61 --> n106
  n73 --> n106
  n50 --> n107
  n34 --> n107
  n73 --> n107
  n59 --> n108
  n99 --> n108
  n79 --> n109
  n102 --> n109
  n82 --> n110
  n86 --> n110
  n71 --> n110
  n102 --> n111
  n73 --> n111
  n111 --> n112
  n34 --> n113
  n94 --> n113
  n73 --> n113
  n104 --> n113
  n90 --> n114
  n94 --> n114
  n95 --> n114
  n91 --> n115
  n38 --> n115
  n67 --> n115
  n87 --> n115
  n78 --> n116
  n89 --> n116
  n31 --> n116
  n53 --> n116
  n90 --> n116
  n97 --> n117
  n102 --> n117
  n94 --> n117
  n77 --> n117
  n50 --> n118
  n116 --> n118
  n80 --> n118
  n29 --> n119
  n90 --> n119
  n81 --> n119
  n117 --> n119
  n111 --> n120
  n117 --> n120
  n75 --> n120
  n62 --> n121
  n114 --> n121
  n43 --> n121
  n113 --> n121
  n65 --> n122
  n115 --> n122
  n85 --> n122
  n109 --> n122
  n110 --> n122
  n72 --> n122
  n94 --> n122
  n118 --> n123
  n79 --> n123
  n102 --> n123
  n88 --> n123
  n95 --> n123
  n107 --> n123
  n123 --> n124
  n96 --> n125
  n123 --> n125
  n49 --> n126
  n111 --> n126
  n103 --> n126
  n96 --> n126
  n124 --> n126
  n49 --> n127
  n103 --> n127
  n113 --> n127
  n124 --> n127
  n120 --> n127
  n49 --> n128
  n111 --> n128
  n75 --> n128
  n119 --> n128
  n125 --> n128
  n45 --> n129
  n126 --> n129
  n127 --> n129
  n112 --> n129
  n128 --> n129
  n105 --> n130
  n122 --> n130
  n106 --> n130
  n111 --> n130
  n123 --> n130
  n63 --> n131
  n84 --> n131
  n66 --> n131
  n70 --> n131
  n101 --> n131
  n129 --> n131
  n83 --> n132
  n121 --> n132
  n130 --> n132
  n92 --> n132
  n100 --> n132
  n98 --> n133
  n132 --> n133
  n108 --> n133
  n131 --> n133
  n93 --> n133
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `SmoothLimit.HolesAndCosmos.friedmann_iff_einstein`

```mermaid
flowchart BT
  n0[("ContDiffAt.comp<br/>contDiffAt_apply")]:::base
  n1[("Algebra and logic<br/>(Mathlib)")]:::base
  n2[("ContDiffAt.differentiableAt<br/>ContDiffAt.eventually")]:::base
  n3[("Asymptotics.IsBigO.mul_isLittleO<br/>Asymptotics.IsBigO.norm_right<br/>Asymptotics.IsLittleO.add<br/>Asymptotics.IsLittleO.congr_left<br/>Asymptotics.IsLittleO.mul_isBigO<br/>Asymptotics.IsLittleO.norm_right<br/>and 10 more")]:::base
  n4[("fderiv_fun_const")]:::base
  n5[("contDiffAt_const")]:::base
  n6[("Filter.EventuallyEq.fderiv_eq")]:::base
  n7[("fderiv_fun_const")]:::base
  n8[("ContDiffAt.differentiableAt<br/>ContDiffAt.fderiv_right<br/>DifferentiableAt.clm_apply<br/>RingHomIsometric.ids<br/>differentiableAt_const")]:::base
  n9[("fderiv_fun_mul")]:::base
  n10[("ContinuousLinearMap.hasFDerivAt<br/>DifferentiableAt.hasDerivAt<br/>HasDerivAt.comp_hasFDerivAt<br/>HasFDerivAt.fderiv<br/>Pi.continuousAdd'")]:::base
  n11[("ContDiffAt.differentiableAt<br/>ContDiffAt.fderiv_right<br/>ContinuousLinearMap.comp_zero<br/>DifferentiableAt.hasFDerivAt<br/>HasFDerivAt.clm_apply<br/>HasFDerivAt.fderiv<br/>and 3 more")]:::base
  n12[("ContDiffAt.continuousAt<br/>ContDiffAt.differentiableAt<br/>Continuous.continuousAt<br/>Continuous.matrix_adjugate<br/>Continuous.matrix_det<br/>Continuous.matrix_elem<br/>and 16 more")]:::base
  n13[("ContDiffAt.differentiableAt<br/>ContDiffAt.eventually<br/>ContDiffAt.fderiv_right<br/>Continuous.continuousAt<br/>DifferentiableAt.clm_apply<br/>RingHomIsometric.ids<br/>and 3 more")]:::base
  n14[("ContDiffAt.differentiableAt<br/>ContDiffAt.mul<br/>DifferentiableAt.fun_mul<br/>fderiv_fun_add")]:::base
  n15[("DifferentiableAt.hasFDerivAt<br/>HasFDerivAt.congr_of_eventuallyEq<br/>HasFDerivAt.const_mul<br/>HasFDerivAt.fderiv<br/>HasFDerivAt.fun_add<br/>HasFDerivAt.fun_mul<br/>and 3 more")]:::base
  n16[("ContDiffAt.differentiableAt<br/>ContDiffAt.pow<br/>contDiffAt_const")]:::base
  n17[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n18("SmoothLimit.HolesAndCosmos.bendAt"):::definition
  n19("SmoothLimit.Smooth"):::definition
  n20("SmoothLimit.HolesAndCosmos.bendSlope"):::definition
  n21["SmoothLimit.HolesAndCosmos.contDiff_one"]:::proved
  n22["SmoothLimit.HolesAndCosmos.det_ne"]:::proved
  n23("SmoothLimit.HolesAndCosmos.diagBend"):::definition
  n24("SmoothLimit.HolesAndCosmos.diagonal"):::definition
  n25["SmoothLimit.HolesAndCosmos.near_diff"]:::proved
  n26("SmoothLimit.d2"):::definition
  n27("SmoothLimit.inverse"):::definition
  n28("SmoothLimit.slope"):::definition
  n29["SmoothLimit.slope_mul_zero"]:::proved
  n30["SmoothLimit.HolesAndCosmos.d2_const"]:::proved
  n31("SmoothLimit.HolesAndCosmos.diagBendSlope"):::definition
  n32["SmoothLimit.HolesAndCosmos.diagonal_inverse"]:::proved
  n33["SmoothLimit.HolesAndCosmos.diagonal_smooth"]:::proved
  n34("SmoothLimit.HolesAndCosmos.expanding"):::definition
  n35["SmoothLimit.HolesAndCosmos.inverse_at"]:::proved
  n36("SmoothLimit.HolesAndCosmos.ricciAt"):::definition
  n37["SmoothLimit.HolesAndCosmos.slope_congr"]:::proved
  n38["SmoothLimit.HolesAndCosmos.slope_const"]:::proved
  n39["SmoothLimit.HolesAndCosmos.slope_diff"]:::proved
  n40["SmoothLimit.HolesAndCosmos.slope_mul"]:::proved
  n41["SmoothLimit.HolesAndCosmos.slope_one"]:::proved
  n42("SmoothLimit.HolesAndCosmos.fluid"):::definition
  n43["SmoothLimit.HolesAndCosmos.slope_slope"]:::proved
  n44("SmoothLimit.christoffel"):::definition
  n45["SmoothLimit.HolesAndCosmos.diagonal_d2"]:::proved
  n46["SmoothLimit.HolesAndCosmos.diagonal_slope"]:::proved
  n47("SmoothLimit.ricci"):::definition
  n48("SmoothLimit.einstein"):::definition
  n49["SmoothLimit.HolesAndCosmos.inverse_slope"]:::proved
  n50["SmoothLimit.HolesAndCosmos.d2_one"]:::proved
  n51["SmoothLimit.HolesAndCosmos.einstein_at"]:::proved
  n52["SmoothLimit.HolesAndCosmos.d2_mul"]:::proved
  n53["SmoothLimit.HolesAndCosmos.einstein_diagonal"]:::proved
  n54["SmoothLimit.HolesAndCosmos.ricci_at"]:::proved
  n55["SmoothLimit.HolesAndCosmos.ricci_diagonal"]:::proved
  n56["SmoothLimit.HolesAndCosmos.expanding_ricci"]:::proved
  n57["SmoothLimit.HolesAndCosmos.expanding_einstein"]:::proved
  n58["SmoothLimit.HolesAndCosmos.friedmann_iff_einstein"]:::proved
  n17 --> n0
  n0 --> n21
  n1 --> n22
  n17 --> n2
  n2 --> n25
  n17 --> n3
  n3 --> n29
  n17 --> n4
  n4 --> n30
  n1 --> n32
  n17 --> n5
  n5 --> n33
  n1 --> n35
  n17 --> n6
  n6 --> n37
  n17 --> n7
  n7 --> n38
  n17 --> n8
  n8 --> n39
  n17 --> n9
  n9 --> n40
  n17 --> n10
  n10 --> n41
  n17 --> n11
  n11 --> n43
  n17 --> n12
  n12 --> n49
  n17 --> n13
  n13 --> n50
  n17 --> n14
  n14 --> n52
  n17 --> n15
  n15 --> n54
  n17 --> n16
  n16 --> n56
  n17 --> n1
  n18 --> n20
  n19 --> n21
  n19 --> n22
  n18 --> n23
  n19 --> n24
  n19 --> n25
  n19 --> n26
  n19 --> n27
  n19 --> n28
  n19 --> n29
  n26 --> n30
  n23 --> n31
  n24 --> n32
  n24 --> n33
  n24 --> n34
  n27 --> n35
  n20 --> n36
  n28 --> n37
  n28 --> n38
  n28 --> n39
  n28 --> n40
  n28 --> n41
  n34 --> n42
  n26 --> n43
  n28 --> n43
  n27 --> n44
  n28 --> n44
  n30 --> n45
  n24 --> n45
  n24 --> n46
  n38 --> n46
  n44 --> n47
  n47 --> n48
  n22 --> n49
  n35 --> n49
  n28 --> n49
  n29 --> n49
  n21 --> n50
  n37 --> n50
  n41 --> n50
  n43 --> n50
  n35 --> n51
  n48 --> n51
  n25 --> n52
  n37 --> n52
  n39 --> n52
  n40 --> n52
  n43 --> n52
  n32 --> n53
  n51 --> n53
  n49 --> n54
  n36 --> n54
  n39 --> n54
  n43 --> n54
  n47 --> n54
  n31 --> n55
  n45 --> n55
  n32 --> n55
  n46 --> n55
  n33 --> n55
  n54 --> n55
  n52 --> n56
  n50 --> n56
  n34 --> n56
  n55 --> n56
  n53 --> n57
  n56 --> n57
  n57 --> n58
  n42 --> n58
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `SmoothLimit.HolesAndCosmos.birkhoff`

```mermaid
flowchart BT
  n0[("HasDerivAt.deriv<br/>HasDerivAt.fun_pow<br/>Real.hasDerivAt_sin")]:::base
  n1[("ContDiffAt.comp<br/>contDiffAt_apply")]:::base
  n2[("Algebra and logic<br/>(Mathlib)")]:::base
  n3[("ContDiffAt.differentiableAt<br/>ContDiffAt.eventually")]:::base
  n4[("ContDiff.contDiffAt<br/>ContDiffAt.fun_comp<br/>ContDiffAt.pow<br/>Real.contDiff_sin<br/>contDiffAt_apply")]:::base
  n5[("ContDiffAt.pow<br/>contDiffAt_apply")]:::base
  n6[("Asymptotics.IsBigO.mul_isLittleO<br/>Asymptotics.IsBigO.norm_right<br/>Asymptotics.IsLittleO.add<br/>Asymptotics.IsLittleO.congr_left<br/>Asymptotics.IsLittleO.mul_isBigO<br/>Asymptotics.IsLittleO.norm_right<br/>and 10 more")]:::base
  n7[("ContDiffAt.isSymmSndFDerivAt<br/>minSmoothness_of_isRCLikeNormedField")]:::base
  n8[("fderiv_fun_const")]:::base
  n9[("RingHomIsometric.ids<br/>fderiv_fun_neg")]:::base
  n10[("contDiffAt_const")]:::base
  n11[("Filter.EventuallyEq.fderiv_eq")]:::base
  n12[("fderiv_fun_const")]:::base
  n13[("ContDiffAt.differentiableAt<br/>ContDiffAt.fderiv_right<br/>DifferentiableAt.clm_apply<br/>RingHomIsometric.ids<br/>differentiableAt_const")]:::base
  n14[("fderiv_fun_mul")]:::base
  n15[("fderiv_fun_neg")]:::base
  n16[("ContinuousLinearMap.hasFDerivAt<br/>DifferentiableAt.hasDerivAt<br/>HasDerivAt.comp_hasFDerivAt<br/>HasFDerivAt.fderiv<br/>Pi.continuousAdd'")]:::base
  n17[("ContDiffAt.differentiableAt<br/>ContDiffAt.fderiv_right<br/>ContinuousLinearMap.comp_zero<br/>DifferentiableAt.hasFDerivAt<br/>HasFDerivAt.clm_apply<br/>HasFDerivAt.fderiv<br/>and 3 more")]:::base
  n18[("DifferentiableAt.fun_pow<br/>deriv_fun_pow<br/>deriv_id''<br/>differentiableAt_id")]:::base
  n19[("ContDiffAt.comp<br/>ContDiffAt.prodMk<br/>contDiffAt_apply")]:::base
  n20[("DifferentiableAt.fun_pow<br/>DifferentiableAt.sin<br/>differentiableAt_id")]:::base
  n21[("ContinuousLinearMap.continuousSemilinearMapClass<br/>ContinuousLinearMap.hasFDerivAt<br/>DifferentiableAt.hasFDerivAt<br/>HasDerivAt.deriv<br/>HasDerivAt.prodMk<br/>HasFDerivAt.comp<br/>and 8 more")]:::base
  n22[("ContDiffAt.continuousAt<br/>ContDiffAt.differentiableAt<br/>Continuous.continuousAt<br/>Continuous.matrix_adjugate<br/>Continuous.matrix_det<br/>Continuous.matrix_elem<br/>and 16 more")]:::base
  n23[("ContDiffAt.differentiableAt<br/>ContDiffAt.eventually<br/>ContDiffAt.fderiv_right<br/>Continuous.continuousAt<br/>DifferentiableAt.clm_apply<br/>RingHomIsometric.ids<br/>and 3 more")]:::base
  n24[("ContDiffAt.differentiableAt<br/>ContDiffAt.eventually<br/>Continuous.prodMk<br/>Continuous.tendsto<br/>continuous_apply")]:::base
  n25[("ContDiffAt.differentiableAt<br/>ContDiffAt.mul<br/>DifferentiableAt.fun_mul<br/>fderiv_fun_add")]:::base
  n26[("ContDiffAt.pow<br/>contDiffAt_id<br/>deriv_const_mul_id'<br/>deriv_fun_pow<br/>deriv_id''")]:::base
  n27[("ContDiffAt.differentiableAt")]:::base
  n28[("ContDiff.contDiffAt<br/>ContDiffAt.pow<br/>HasDerivAt.const_mul<br/>HasDerivAt.deriv<br/>HasDerivAt.fun_mul<br/>Real.contDiff_sin<br/>and 2 more")]:::base
  n29[("DifferentiableAt.hasFDerivAt<br/>HasFDerivAt.congr_of_eventuallyEq<br/>HasFDerivAt.const_mul<br/>HasFDerivAt.fderiv<br/>HasFDerivAt.fun_add<br/>HasFDerivAt.fun_mul<br/>and 3 more")]:::base
  n30[("ContDiffAt.mul<br/>ContDiffAt.neg<br/>Filter.Eventually.self_of_nhds<br/>Real.sin_sq_add_cos_sq")]:::base
  n31[("ContDiffAt.differentiableAt<br/>ContDiffOn.contDiffAt<br/>DifferentiableAt.comp<br/>DifferentiableAt.differentiableWithinAt<br/>DifferentiableAt.hasDerivAt<br/>DifferentiableAt.prodMk<br/>and 16 more")]:::base
  n32[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n33("SmoothLimit.HolesAndCosmos.bendAt"):::definition
  n34["SmoothLimit.HolesAndCosmos.sin_sq_deriv"]:::proved
  n35("SmoothLimit.Smooth"):::definition
  n36("SmoothLimit.HolesAndCosmos.bendSlope"):::definition
  n37["SmoothLimit.HolesAndCosmos.contDiff_one"]:::proved
  n38["SmoothLimit.HolesAndCosmos.det_ne"]:::proved
  n39("SmoothLimit.HolesAndCosmos.diagBend"):::definition
  n40("SmoothLimit.HolesAndCosmos.diagonal"):::definition
  n41("SmoothLimit.HolesAndCosmos.holeRate"):::definition
  n42["SmoothLimit.HolesAndCosmos.near_diff"]:::proved
  n43["SmoothLimit.HolesAndCosmos.sin_smooth"]:::proved
  n44["SmoothLimit.HolesAndCosmos.spherical_ne"]:::proved
  n45["SmoothLimit.HolesAndCosmos.sq_smooth"]:::proved
  n46("SmoothLimit.d2"):::definition
  n47("SmoothLimit.inverse"):::definition
  n48("SmoothLimit.slope"):::definition
  n49["SmoothLimit.slope_mul_zero"]:::proved
  n50["SmoothLimit.HolesAndCosmos.d2_comm"]:::proved
  n51["SmoothLimit.HolesAndCosmos.d2_const"]:::proved
  n52["SmoothLimit.HolesAndCosmos.d2_neg"]:::proved
  n53("SmoothLimit.HolesAndCosmos.diagBendSlope"):::definition
  n54["SmoothLimit.HolesAndCosmos.diagonal_inverse"]:::proved
  n55["SmoothLimit.HolesAndCosmos.diagonal_smooth"]:::proved
  n56("SmoothLimit.HolesAndCosmos.expanding"):::definition
  n57["SmoothLimit.HolesAndCosmos.inverse_at"]:::proved
  n58("SmoothLimit.HolesAndCosmos.ricciAt"):::definition
  n59["SmoothLimit.HolesAndCosmos.round_bend"]:::proved
  n60["SmoothLimit.HolesAndCosmos.slope_congr"]:::proved
  n61["SmoothLimit.HolesAndCosmos.slope_const"]:::proved
  n62["SmoothLimit.HolesAndCosmos.slope_diff"]:::proved
  n63["SmoothLimit.HolesAndCosmos.slope_mul"]:::proved
  n64["SmoothLimit.HolesAndCosmos.slope_neg"]:::proved
  n65["SmoothLimit.HolesAndCosmos.slope_one"]:::proved
  n66("SmoothLimit.HolesAndCosmos.lift"):::definition
  n67["SmoothLimit.HolesAndCosmos.slope_slope"]:::proved
  n68("SmoothLimit.HolesAndCosmos.spherical"):::definition
  n69["SmoothLimit.HolesAndCosmos.sq_slope"]:::proved
  n70("SmoothLimit.christoffel"):::definition
  n71("SmoothLimit.HolesAndCosmos.Round"):::definition
  n72["SmoothLimit.HolesAndCosmos.diagonal_d2"]:::proved
  n73["SmoothLimit.HolesAndCosmos.diagonal_slope"]:::proved
  n74["SmoothLimit.HolesAndCosmos.lift_smooth"]:::proved
  n75["SmoothLimit.HolesAndCosmos.round_arith"]:::proved
  n76["SmoothLimit.HolesAndCosmos.sin_slope"]:::proved
  n77("SmoothLimit.ricci"):::definition
  n78["SmoothLimit.HolesAndCosmos.lift_slope"]:::proved
  n79("SmoothLimit.einstein"):::definition
  n80["SmoothLimit.HolesAndCosmos.inverse_slope"]:::proved
  n81["SmoothLimit.HolesAndCosmos.d2_one"]:::proved
  n82["SmoothLimit.HolesAndCosmos.einstein_at"]:::proved
  n83["SmoothLimit.HolesAndCosmos.lift_round"]:::proved
  n84["SmoothLimit.HolesAndCosmos.d2_mul"]:::proved
  n85["SmoothLimit.HolesAndCosmos.sq_d2"]:::proved
  n86["SmoothLimit.HolesAndCosmos.cap_slope"]:::proved
  n87["SmoothLimit.HolesAndCosmos.sin_d2"]:::proved
  n88["SmoothLimit.HolesAndCosmos.Round.d2_zero"]:::proved
  n89["SmoothLimit.HolesAndCosmos.einstein_diagonal"]:::proved
  n90["SmoothLimit.HolesAndCosmos.ricci_at"]:::proved
  n91["SmoothLimit.HolesAndCosmos.cap_d2"]:::proved
  n92["SmoothLimit.HolesAndCosmos.ricci_diagonal"]:::proved
  n93["SmoothLimit.HolesAndCosmos.spherical_ricci"]:::proved
  n94["SmoothLimit.HolesAndCosmos.spherical_einstein"]:::proved
  n95["SmoothLimit.HolesAndCosmos.birkhoff"]:::proved
  n32 --> n0
  n0 --> n34
  n32 --> n1
  n1 --> n37
  n2 --> n38
  n32 --> n3
  n3 --> n42
  n32 --> n4
  n4 --> n43
  n2 --> n44
  n32 --> n5
  n5 --> n45
  n32 --> n6
  n6 --> n49
  n32 --> n7
  n7 --> n50
  n32 --> n8
  n8 --> n51
  n32 --> n9
  n9 --> n52
  n2 --> n54
  n32 --> n10
  n10 --> n55
  n2 --> n57
  n2 --> n59
  n32 --> n11
  n11 --> n60
  n32 --> n12
  n12 --> n61
  n32 --> n13
  n13 --> n62
  n32 --> n14
  n14 --> n63
  n32 --> n15
  n15 --> n64
  n32 --> n16
  n16 --> n65
  n32 --> n17
  n17 --> n67
  n32 --> n18
  n18 --> n69
  n32 --> n19
  n19 --> n74
  n32 --> n20
  n20 --> n76
  n32 --> n21
  n21 --> n78
  n32 --> n22
  n22 --> n80
  n32 --> n23
  n23 --> n81
  n32 --> n24
  n24 --> n83
  n32 --> n25
  n25 --> n84
  n32 --> n26
  n26 --> n85
  n32 --> n27
  n27 --> n86
  n32 --> n28
  n28 --> n87
  n32 --> n29
  n29 --> n90
  n32 --> n30
  n30 --> n93
  n32 --> n31
  n31 --> n95
  n32 --> n2
  n33 --> n36
  n35 --> n37
  n35 --> n38
  n33 --> n39
  n35 --> n40
  n33 --> n41
  n35 --> n42
  n35 --> n43
  n35 --> n44
  n35 --> n45
  n35 --> n46
  n35 --> n47
  n35 --> n48
  n35 --> n49
  n46 --> n50
  n46 --> n51
  n46 --> n52
  n39 --> n53
  n40 --> n54
  n40 --> n55
  n40 --> n56
  n47 --> n57
  n36 --> n58
  n39 --> n59
  n48 --> n60
  n48 --> n61
  n48 --> n62
  n48 --> n63
  n48 --> n64
  n48 --> n65
  n56 --> n66
  n46 --> n67
  n48 --> n67
  n56 --> n68
  n65 --> n69
  n47 --> n70
  n48 --> n70
  n56 --> n71
  n48 --> n71
  n51 --> n72
  n40 --> n72
  n40 --> n73
  n61 --> n73
  n66 --> n74
  n53 --> n75
  n59 --> n75
  n34 --> n76
  n65 --> n76
  n70 --> n77
  n66 --> n78
  n48 --> n78
  n77 --> n79
  n38 --> n80
  n57 --> n80
  n48 --> n80
  n49 --> n80
  n37 --> n81
  n60 --> n81
  n65 --> n81
  n67 --> n81
  n57 --> n82
  n79 --> n82
  n71 --> n83
  n78 --> n83
  n42 --> n84
  n60 --> n84
  n62 --> n84
  n63 --> n84
  n67 --> n84
  n81 --> n85
  n76 --> n86
  n43 --> n86
  n63 --> n86
  n69 --> n86
  n45 --> n86
  n81 --> n87
  n34 --> n87
  n71 --> n88
  n50 --> n88
  n60 --> n88
  n61 --> n88
  n67 --> n88
  n54 --> n89
  n82 --> n89
  n80 --> n90
  n58 --> n90
  n62 --> n90
  n67 --> n90
  n77 --> n90
  n84 --> n91
  n87 --> n91
  n76 --> n91
  n43 --> n91
  n85 --> n91
  n69 --> n91
  n45 --> n91
  n53 --> n92
  n72 --> n92
  n54 --> n92
  n73 --> n92
  n55 --> n92
  n90 --> n92
  n88 --> n93
  n91 --> n93
  n86 --> n93
  n52 --> n93
  n92 --> n93
  n75 --> n93
  n64 --> n93
  n68 --> n93
  n44 --> n93
  n89 --> n94
  n93 --> n94
  n41 --> n95
  n83 --> n95
  n74 --> n95
  n94 --> n95
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `Histories.StationaryCounts.many_average_law`

```mermaid
flowchart BT
  n0[("ContinuousAt.congr<br/>continuousAt_const<br/>continuous_iff_continuousAt")]:::base
  n1[("LinearMap.IsSymmetric.det_eq_prod_eigenvalues")]:::base
  n2[("HasCompactSupport.exists_bound_of_continuous<br/>HasCompactSupport.isCompact<br/>MeasureTheory.integrableOn_const<br/>MeasureTheory.integrable_indicator_iff<br/>continuous_snd<br/>eNorm_ne_top<br/>and 2 more")]:::base
  n3[("Asymptotics.IsLittleO.def<br/>Continuous.abs<br/>Continuous.tendsto<br/>Convex.norm_image_sub_le_of_norm_hasDerivWithin_le<br/>Filter.Tendsto.eventually_lt_const<br/>HasDerivAt.const_mul<br/>and 23 more")]:::base
  n4[("ContDiff.div_const<br/>ContDiff.inner<br/>ContinuousLinearMap.contDiff<br/>ContinuousLinearMap.ext<br/>ContinuousLinearMap.hasFDerivAt<br/>HasFDerivAt.fderiv<br/>and 5 more")]:::base
  n5[("Filter.Tendsto.div<br/>Filter.Tendsto.eventually_ne")]:::base
  n6[("Complex.continuous_ofReal<br/>Continuous.continuousAt<br/>ContinuousAt.cpow<br/>ContinuousAt.div₀<br/>ContinuousAt.fun_sub<br/>Real.pi_ne_zero<br/>and 1 more")]:::base
  n7[("HasCompactSupport.intro<br/>HasCompactSupport.isCompact<br/>continuous_snd<br/>subset_tsupport")]:::base
  n8[("ContDiff.contDiffAt<br/>ContDiffAt.congr_of_eventuallyEq<br/>ContDiffAt.smul<br/>contDiffAt_const<br/>contDiff_iff_contDiffAt<br/>notMem_tsupport_iff_eventuallyEq")]:::base
  n9[("Algebra and logic<br/>(Mathlib)")]:::base
  n10[("Filter.Eventually.eventually_nhds<br/>Filter.Eventually.self_of_nhds<br/>HasDerivAt.congr_of_eventuallyEq<br/>HasDerivAt.unique<br/>hasDerivAt_const<br/>notMem_tsupport_iff_eventuallyEq")]:::base
  n11[("FiniteDimensional.proper_real<br/>closure_minimal<br/>exists_compact_between<br/>interior_subset<br/>isClosed_tsupport<br/>isOpen_interior<br/>and 1 more")]:::base
  n12[("Complex.exp_add")]:::base
  n13[("Complex.continuous_ofReal<br/>Continuous.cexp<br/>Continuous.comp'<br/>Continuous.div_const<br/>continuous_id'<br/>continuous_mul_const")]:::base
  n14[("Complex.exp_ne_zero")]:::base
  n15[("ContDiff.differentiable<br/>DifferentiableAt.hasFDerivAt<br/>HasDerivAt.prodMk<br/>HasFDerivAt.comp_hasDerivAt<br/>hasDerivAt_const<br/>hasDerivAt_id")]:::base
  n16[("ContDiff.clm_apply<br/>ContDiff.fderiv_right<br/>contDiff_const")]:::base
  n17[("ContDiff.differentiable<br/>DifferentiableAt.hasFDerivAt<br/>HasFDerivAt.comp<br/>Prod.continuousAdd<br/>Prod.continuousSMul<br/>hasFDerivAt_prodMk_right")]:::base
  n18[("ContDiff.clm_comp<br/>ContDiff.fderiv_right<br/>RingHomIsometric.ids<br/>contDiff_const")]:::base
  n19[("ContDiff.clm_apply<br/>ContDiff.inner<br/>ContDiff.sum<br/>RingHomIsometric.ids<br/>contDiff_const")]:::base
  n20[("Complex.norm_I<br/>Complex.norm_real<br/>Real.norm_eq_abs<br/>norm_add_le<br/>norm_mul")]:::base
  n21[("Complex.continuous_ofReal<br/>Continuous.cexp<br/>Continuous.comp'<br/>Continuous.const_mul<br/>Continuous.fun_neg<br/>Continuous.fun_pow<br/>and 3 more")]:::base
  n22[("Complex.exp_add<br/>Complex.exp_sum<br/>FiniteDimensional.rclike_to_real<br/>GaussianFourier.integral_cexp_neg_sum_mul_add<br/>Mathlib.Meta.Positivity.ofReal_ne_zero_of_ne_zero<br/>MeasurableEquiv.measurableEmbedding<br/>and 5 more")]:::base
  n23[("FiniteDimensional.rclike_to_real<br/>GaussianFourier.integrable_cexp_neg_sum_mul_add<br/>MeasurableEquiv.measurableEmbedding<br/>MeasureTheory.MeasurePreserving.integrable_comp_emb<br/>PiLp.volume_preserving_toLp")]:::base
  n24[("Complex.norm_exp<br/>Real.exp_le_one_iff")]:::base
  n25[("HasDerivAt.cexp<br/>HasDerivAt.div_const<br/>HasDerivAt.mul_const<br/>HasDerivAt.ofReal_comp")]:::base
  n26[("Complex.norm_exp_ofReal_mul_I")]:::base
  n27[("ContDiff.continuous<br/>Continuous.comp<br/>Continuous.fun_smul<br/>Continuous.prodMk<br/>RingHomIsometric.ids<br/>continuous_const<br/>and 1 more")]:::base
  n28[("SeminormedAddCommGroup.to_isUniformAddGroup<br/>intervalIntegral.integral_const")]:::base
  n29[("Complex.continuous_ofReal<br/>Continuous.comp<br/>Continuous.integrable_of_hasCompactSupport<br/>Continuous.mul<br/>HasCompactSupport.intro<br/>HasCompactSupport.isCompact<br/>and 1 more")]:::base
  n30[("ContDiff.comp<br/>ContDiff.fst<br/>ContDiff.fun_smul<br/>ContDiff.parametric_intervalIntegral<br/>ContDiff.prodMk<br/>ContDiff.snd<br/>and 3 more")]:::base
  n31[("closure_minimal<br/>image_eq_zero_of_notMem_tsupport<br/>isClosed_tsupport<br/>tsupport_fderiv_subset")]:::base
  n32[("FiniteDimensional.proper_real<br/>FiniteDimensional.rclike_to_real<br/>MeasureTheory.Measure.IsAddHaarMeasure.sigmaFinite<br/>MeasureTheory.integral_congr_ae<br/>MeasureTheory.integral_const_mul<br/>Real.continuous_fourierChar<br/>and 4 more")]:::base
  n33[("Complex.continuous_exp<br/>Continuous.aestronglyMeasurable<br/>Continuous.comp<br/>Continuous.mul<br/>Continuous.neg<br/>Continuous.tendsto<br/>and 10 more")]:::base
  n34[("Real.exp_add<br/>Real.exp_le_exp<br/>Real.exp_pos<br/>Real.pow_div_factorial_le_exp")]:::base
  n35[("Real.exp_pos")]:::base
  n36[("HasDerivAt.congr_deriv<br/>HasDerivAt.div_const<br/>HasDerivAt.exp<br/>HasDerivAt.neg<br/>HasDerivAt.pow<br/>HasDerivAt.sub_const<br/>and 1 more")]:::base
  n37[("FiniteDimensional.proper_real<br/>complete_of_proper")]:::base
  n38[("Continuous.intervalIntegrable<br/>ContinuousLinearMap.intervalIntegral_apply<br/>Real.locallyFinite_volume<br/>RingHomIsometric.ids")]:::base
  n39[("Asymptotics.isLittleO_iff<br/>ContDiff.comp<br/>ContDiff.differentiable<br/>ContDiff.fderiv_right<br/>DifferentiableAt.hasFDerivAt<br/>HasFDerivAt.fderiv<br/>and 9 more")]:::base
  n40[("ContDiffAt.isSymmSndFDerivAt<br/>minSmoothness_of_isRCLikeNormedField<br/>real_inner_comm")]:::base
  n41[("closure_mono")]:::base
  n42[("ContDiff.continuous<br/>ContinuousLinearEquiv.isOpen<br/>FiniteDimensional.proper_real<br/>RingHomIsometric.ids<br/>complete_of_proper")]:::base
  n43[("Complex.continuous_ofReal<br/>ContDiff.continuous<br/>ContDiff.continuous_fderiv<br/>ContDiff.differentiable<br/>ContDiff.fun_comp<br/>ContDiff.snd<br/>and 32 more")]:::base
  n44[("ContinuousLinearMap.zero_comp<br/>closure_minimal<br/>image_eq_zero_of_notMem_tsupport<br/>inner_zero_right<br/>isClosed_tsupport<br/>tsupport_fderiv_subset")]:::base
  n45[("Complex.continuous_ofReal<br/>Continuous.continuousAt<br/>ContinuousAt.comp<br/>ContinuousAt.comp'<br/>ContinuousAt.const_add<br/>ContinuousAt.const_mul<br/>and 9 more")]:::base
  n46[("Complex.norm_real<br/>ContDiff.continuous<br/>MeasureTheory.integral_nonneg<br/>MeasureTheory.norm_integral_le_of_norm_le<br/>norm_mul<br/>norm_nonneg")]:::base
  n47[("Complex.exp_add<br/>Complex.ofReal_exp<br/>MeasureTheory.integral_const_mul<br/>integral_cexp_quadratic")]:::base
  n48[("Continuous.clm_apply<br/>Continuous.intervalIntegrable<br/>HasDerivAt.smul_const<br/>HasFDerivAt.comp_hasDerivAt<br/>Real.locallyFinite_volume<br/>continuous_const<br/>and 2 more")]:::base
  n49[("ContDiff.comp<br/>ContDiff.contDiffAt<br/>ContDiffAt.isSymmSndFDerivAt<br/>Continuous.clm_apply<br/>Continuous.intervalIntegrable<br/>ContinuousLinearMap.continuousSMul<br/>and 8 more")]:::base
  n50[("Complex.continuous_ofReal<br/>Complex.norm_real<br/>Continuous.aestronglyMeasurable<br/>Continuous.continuousAt<br/>ContinuousAt.comp<br/>ContinuousAt.comp'<br/>and 24 more")]:::base
  n51[("ContDiff.contDiffAt<br/>ContDiffAt.comp<br/>FiniteDimensional.proper_real<br/>RingHomIsometric.ids<br/>complete_of_proper<br/>contDiffAt_map_inverse")]:::base
  n52[("Complex.norm_I<br/>Complex.norm_real<br/>ContDiff.clm_apply<br/>ContDiff.contDiffAt<br/>ContDiff.fderiv_right<br/>ContDiff.of_le<br/>and 21 more")]:::base
  n53[("ContDiff.clm_apply<br/>RingHomIsometric.ids")]:::base
  n54[("Complex.continuous_ofReal<br/>ContDiff.continuous<br/>Continuous.add<br/>Continuous.aestronglyMeasurable<br/>Continuous.comp<br/>Continuous.const_smul<br/>and 18 more")]:::base
  n55[("ContinuousLinearEquiv.apply_symm_apply<br/>ContinuousLinearMap.continuousSemilinearMapClass<br/>ContinuousLinearMap.inverse_equiv<br/>RingHomIsometric.ids<br/>SeminormedAddCommGroup.to_isUniformAddGroup<br/>image_eq_zero_of_notMem_tsupport")]:::base
  n56[("Continuous.aestronglyMeasurable<br/>Continuous.comp<br/>Continuous.const_add<br/>Continuous.const_mul<br/>Continuous.continuousAt<br/>Continuous.tendsto<br/>and 42 more")]:::base
  n57[("Continuous.aestronglyMeasurable<br/>Continuous.comp'<br/>Continuous.div_const<br/>Continuous.fun_neg<br/>Continuous.fun_sub<br/>Continuous.prodMk<br/>and 21 more")]:::base
  n58[("Complex.continuous_ofReal<br/>Complex.exp_zero<br/>Complex.ofReal_cpow<br/>Complex.ofReal_mul_cpow<br/>Continuous.continuousAt<br/>ContinuousAt.comp<br/>and 17 more")]:::base
  n59[("Complex.norm_I<br/>Complex.norm_cpow_real<br/>Complex.norm_real<br/>Real.norm_eq_abs<br/>Real.norm_of_nonneg<br/>Real.pi_pos<br/>and 3 more")]:::base
  n60[("Complex.ofReal_cpow<br/>Complex.ofReal_mul_cpow<br/>Mathlib.Meta.Positivity.ofReal_ne_zero_of_ne_zero<br/>Real.pi_pos<br/>Real.sqrt_eq_rpow")]:::base
  n61[("Real.pi_pos<br/>Real.sqrt_pos_of_pos<br/>norm_ne_zero_iff")]:::base
  n62[("ContinuousAt.tendsto<br/>nhdsWithin_le_nhds")]:::base
  n63[("ContDiff.comp<br/>ContDiff.of_le<br/>HasFDerivAt.fderiv<br/>RingHomIsometric.ids<br/>contDiff_prodMk_right<br/>isClosed_tsupport")]:::base
  n64[("FiniteDimensional.rclike_to_real<br/>HasCompactSupport.isCompact<br/>image_eq_zero_of_notMem_tsupport")]:::base
  n65[("Complex.continuous_ofReal<br/>Continuous.div<br/>Continuous.fun_sub<br/>Filter.Tendsto.mul<br/>FiniteDimensional.rclike_to_real<br/>Real.pi_ne_zero<br/>and 6 more")]:::base
  n66[("Complex.continuous_ofReal<br/>ContDiff.comp<br/>ContDiff.continuous<br/>ContDiff.fst<br/>ContDiff.fun_comp<br/>ContDiff.mul<br/>and 22 more")]:::base
  n67[("Complex.continuous_ofReal<br/>Complex.exp_zero<br/>Continuous.comp'<br/>Continuous.const_mul<br/>Continuous.div_const<br/>Filter.Tendsto.const_mul<br/>and 12 more")]:::base
  n68[("Complex.norm_I<br/>Complex.norm_real<br/>ContDiff.continuous<br/>HasCompactSupport.exists_bound_of_continuous<br/>Real.norm_of_nonneg<br/>norm_add_le<br/>and 2 more")]:::base
  n69[("FiniteDimensional.rclike_to_real<br/>Homeomorph.measurableEmbedding<br/>LinearIsometryEquiv.inner_map_map<br/>LinearIsometryEquiv.measurePreserving<br/>LinearIsometryEquiv.symm_apply_apply<br/>LinearMap.IsSymmetric.eigenvectorBasis_apply_self_apply<br/>and 4 more")]:::base
  n70[("Complex.norm_I<br/>Complex.norm_div<br/>Complex.norm_real<br/>ContDiff.add<br/>ContDiff.comp<br/>ContDiff.differentiable<br/>and 54 more")]:::base
  n71[("Complex.norm_I<br/>Complex.norm_div<br/>Complex.norm_real<br/>ContDiff.add<br/>ContDiff.comp<br/>ContDiff.contDiffAt<br/>and 70 more")]:::base
  n72[("ContDiff.add<br/>ContDiff.comp<br/>ContDiff.contDiffAt<br/>ContDiff.continuous<br/>ContDiffOn.contDiffAt<br/>Filter.Eventually.self_of_nhds<br/>and 19 more")]:::base
  n73[("ContDiffOn.contDiffAt<br/>HasCompactSupport.mul_left<br/>tsupport_mul_subset_right")]:::base
  n74[("ContDiffOn.clm_apply<br/>ContDiffOn.fderiv_of_isOpen<br/>contDiffOn_const")]:::base
  n75[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n76("Histories.StationaryCounts.Amp"):::definition
  n77["Histories.StationaryCounts.cont_of"]:::proved
  n78["Histories.StationaryCounts.eigen_ne"]:::proved
  n79["Histories.StationaryCounts.one_bound"]:::proved
  n80["Histories.StationaryCounts.parabola"]:::proved
  n81["Histories.StationaryCounts.parabola_slopes"]:::proved
  n82["Histories.StationaryCounts.ratio_settles"]:::proved
  n83["Histories.StationaryCounts.root_cont"]:::proved
  n84["Histories.StationaryCounts.slice_cs"]:::proved
  n85("Histories.StationaryCounts.slopeS"):::definition
  n86("Histories.StationaryCounts.slopeX"):::definition
  n87["Histories.StationaryCounts.smooth_window"]:::proved
  n88("Histories.StationaryCounts.spread"):::definition
  n89["Histories.StationaryCounts.square_done"]:::proved
  n90("Histories.StationaryCounts.tamed"):::definition
  n91("Histories.StationaryCounts.tent"):::definition
  n92["Histories.StationaryCounts.weight_off"]:::proved
  n93["Histories.StationaryCounts.window"]:::proved
  n94("Histories.arrow"):::definition
  n95["Histories.StationaryCounts.arrow_add"]:::proved
  n96["Histories.StationaryCounts.arrow_cont"]:::proved
  n97["Histories.StationaryCounts.arrow_ne"]:::proved
  n98("Histories.StationaryCounts.chord"):::definition
  n99["Histories.StationaryCounts.slopeS_has"]:::proved
  n100["Histories.StationaryCounts.slopeS_smooth"]:::proved
  n101["Histories.StationaryCounts.slopeX_has"]:::proved
  n102["Histories.StationaryCounts.slopeX_smooth"]:::proved
  n103["Histories.StationaryCounts.spread.congr_simp"]:::proved
  n104["Histories.StationaryCounts.spread_smooth"]:::proved
  n105["Histories.StationaryCounts.tamed_le"]:::proved
  n106["Histories.StationaryCounts.tent_cont"]:::proved
  n107["Histories.StationaryCounts.tent_fourier"]:::proved
  n108["Histories.StationaryCounts.tent_integrable"]:::proved
  n109["Histories.StationaryCounts.tent_norm"]:::proved
  n110("Histories.StationaryCounts.total"):::definition
  n111["Histories.arrow_moves"]:::proved
  n112["Histories.arrow_norm"]:::proved
  n113("Histories.StationaryCounts.Free"):::definition
  n114["Histories.StationaryCounts.chord_cont"]:::proved
  n115["Histories.StationaryCounts.chord_zero"]:::proved
  n116("Histories.StationaryCounts.model"):::definition
  n117["Histories.StationaryCounts.total.congr_simp"]:::proved
  n118["Histories.StationaryCounts.total_integrable"]:::proved
  n119("Histories.StationaryCounts.bell"):::definition
  n120("Histories.StationaryCounts.bend"):::definition
  n121["Histories.StationaryCounts.chord_smooth"]:::proved
  n122("Histories.StationaryCounts.manyModel"):::definition
  n123["Histories.StationaryCounts.slopeS_amp"]:::proved
  n124["Histories.StationaryCounts.swap_sum"]:::proved
  n125["Histories.StationaryCounts.tent_limit"]:::proved
  n126("Histories.StationaryCounts.undo"):::definition
  n127["Histories.StationaryCounts.bell_beats"]:::proved
  n128["Histories.StationaryCounts.bell_pos"]:::proved
  n129["Histories.StationaryCounts.bell_slope"]:::proved
  n130["Histories.StationaryCounts.bend_inner"]:::proved
  n131["Histories.StationaryCounts.chord_apply"]:::proved
  n132["Histories.StationaryCounts.chord_flat"]:::proved
  n133("Histories.StationaryCounts.field"):::definition
  n134["Histories.StationaryCounts.manyModel_same"]:::proved
  n135["Histories.StationaryCounts.bend_symm"]:::proved
  n136["Histories.StationaryCounts.field_off"]:::proved
  n137["Histories.StationaryCounts.free_open"]:::proved
  n138["Histories.StationaryCounts.parts_many"]:::proved
  n139["Histories.StationaryCounts.spread_amp"]:::proved
  n140["Histories.StationaryCounts.tamed_cont"]:::proved
  n141["Histories.StationaryCounts.total_bound"]:::proved
  n142["Histories.StationaryCounts.bell_sum_exact"]:::proved
  n143["Histories.StationaryCounts.chord_eq"]:::proved
  n144["Histories.StationaryCounts.chord_symm"]:::proved
  n145["Histories.StationaryCounts.sum_tamed"]:::proved
  n146["Histories.StationaryCounts.undo_smooth"]:::proved
  n147["Histories.StationaryCounts.far_tiny"]:::proved
  n148["Histories.StationaryCounts.field_smooth"]:::proved
  n149["Histories.StationaryCounts.total_moves"]:::proved
  n150["Histories.StationaryCounts.field_slope"]:::proved
  n151["Histories.StationaryCounts.phase_core"]:::proved
  n152["Histories.StationaryCounts.bell_phase"]:::proved
  n153["Histories.StationaryCounts.model_eq"]:::proved
  n154["Histories.StationaryCounts.model_norm"]:::proved
  n155["Histories.StationaryCounts.root_model"]:::proved
  n156["Histories.StationaryCounts.model_ne"]:::proved
  n157["Histories.StationaryCounts.root_limit"]:::proved
  n158["Histories.StationaryCounts.field_parts"]:::proved
  n159["Histories.StationaryCounts.manyModel_ne"]:::proved
  n160["Histories.StationaryCounts.gain"]:::proved
  n161["Histories.StationaryCounts.many_exact"]:::proved
  n162["Histories.StationaryCounts.reduce"]:::proved
  n163["Histories.StationaryCounts.many_diagonal"]:::proved
  n164["Histories.StationaryCounts.controlled"]:::proved
  n165["Histories.StationaryCounts.many_struts"]:::proved
  n166["Histories.StationaryCounts.same_size"]:::proved
  n167["Histories.StationaryCounts.many_phase_zero"]:::proved
  n168["Histories.StationaryCounts.many_phase"]:::proved
  n169["Histories.StationaryCounts.many_average_settles"]:::proved
  n170["Histories.StationaryCounts.many_average_law"]:::proved
  n75 --> n0
  n0 --> n77
  n75 --> n1
  n1 --> n78
  n75 --> n2
  n2 --> n79
  n75 --> n3
  n3 --> n80
  n75 --> n4
  n4 --> n81
  n75 --> n5
  n5 --> n82
  n75 --> n6
  n6 --> n83
  n75 --> n7
  n7 --> n84
  n75 --> n8
  n8 --> n87
  n9 --> n89
  n75 --> n10
  n10 --> n92
  n75 --> n11
  n11 --> n93
  n75 --> n12
  n12 --> n95
  n75 --> n13
  n13 --> n96
  n75 --> n14
  n14 --> n97
  n75 --> n15
  n15 --> n99
  n75 --> n16
  n16 --> n100
  n75 --> n17
  n17 --> n101
  n75 --> n18
  n18 --> n102
  n9 --> n103
  n75 --> n19
  n19 --> n104
  n75 --> n20
  n20 --> n105
  n75 --> n21
  n21 --> n106
  n75 --> n22
  n22 --> n107
  n75 --> n23
  n23 --> n108
  n75 --> n24
  n24 --> n109
  n75 --> n25
  n25 --> n111
  n75 --> n26
  n26 --> n112
  n75 --> n27
  n27 --> n114
  n75 --> n28
  n28 --> n115
  n9 --> n117
  n75 --> n29
  n29 --> n118
  n75 --> n30
  n30 --> n121
  n75 --> n31
  n31 --> n123
  n75 --> n32
  n32 --> n124
  n75 --> n33
  n33 --> n125
  n75 --> n34
  n34 --> n127
  n75 --> n35
  n35 --> n128
  n75 --> n36
  n36 --> n129
  n75 --> n37
  n37 --> n130
  n75 --> n38
  n38 --> n131
  n75 --> n39
  n39 --> n132
  n9 --> n134
  n75 --> n40
  n40 --> n135
  n75 --> n41
  n41 --> n136
  n75 --> n42
  n42 --> n137
  n75 --> n43
  n43 --> n138
  n75 --> n44
  n44 --> n139
  n75 --> n45
  n45 --> n140
  n75 --> n46
  n46 --> n141
  n75 --> n47
  n47 --> n142
  n75 --> n48
  n48 --> n143
  n75 --> n49
  n49 --> n144
  n75 --> n50
  n50 --> n145
  n75 --> n51
  n51 --> n146
  n75 --> n52
  n52 --> n147
  n75 --> n53
  n53 --> n148
  n75 --> n54
  n54 --> n149
  n75 --> n55
  n55 --> n150
  n75 --> n56
  n56 --> n151
  n75 --> n57
  n57 --> n152
  n75 --> n58
  n58 --> n153
  n75 --> n59
  n59 --> n154
  n75 --> n60
  n60 --> n155
  n75 --> n61
  n61 --> n156
  n75 --> n62
  n62 --> n157
  n75 --> n63
  n63 --> n158
  n75 --> n64
  n64 --> n160
  n75 --> n65
  n65 --> n161
  n75 --> n66
  n66 --> n162
  n75 --> n67
  n67 --> n163
  n75 --> n68
  n68 --> n164
  n75 --> n69
  n69 --> n165
  n75 --> n70
  n70 --> n166
  n75 --> n71
  n71 --> n167
  n75 --> n72
  n72 --> n168
  n75 --> n73
  n73 --> n169
  n75 --> n74
  n74 --> n170
  n75 --> n9
  n94 --> n95
  n94 --> n96
  n94 --> n97
  n86 --> n98
  n85 --> n99
  n85 --> n100
  n86 --> n101
  n86 --> n102
  n88 --> n103
  n88 --> n104
  n90 --> n105
  n91 --> n106
  n91 --> n107
  n91 --> n108
  n91 --> n109
  n94 --> n110
  n94 --> n111
  n94 --> n112
  n98 --> n113
  n102 --> n114
  n98 --> n115
  n90 --> n116
  n94 --> n116
  n110 --> n117
  n96 --> n118
  n116 --> n119
  n113 --> n120
  n98 --> n121
  n102 --> n121
  n116 --> n122
  n76 --> n123
  n100 --> n123
  n107 --> n124
  n108 --> n124
  n106 --> n125
  n109 --> n125
  n113 --> n126
  n119 --> n127
  n119 --> n128
  n119 --> n129
  n120 --> n130
  n98 --> n131
  n114 --> n131
  n115 --> n132
  n101 --> n132
  n126 --> n133
  n122 --> n134
  n130 --> n135
  n133 --> n136
  n113 --> n137
  n121 --> n137
  n96 --> n138
  n88 --> n138
  n110 --> n138
  n111 --> n138
  n76 --> n139
  n102 --> n139
  n104 --> n139
  n96 --> n140
  n77 --> n140
  n90 --> n140
  n92 --> n140
  n76 --> n141
  n79 --> n141
  n110 --> n141
  n112 --> n141
  n95 --> n142
  n119 --> n142
  n89 --> n142
  n131 --> n143
  n101 --> n143
  n131 --> n144
  n101 --> n144
  n96 --> n145
  n77 --> n145
  n90 --> n145
  n92 --> n145
  n111 --> n145
  n112 --> n145
  n76 --> n146
  n121 --> n146
  n87 --> n146
  n126 --> n146
  n138 --> n147
  n87 --> n147
  n104 --> n147
  n112 --> n147
  n133 --> n148
  n146 --> n148
  n96 --> n149
  n79 --> n149
  n84 --> n149
  n123 --> n149
  n99 --> n149
  n110 --> n149
  n111 --> n149
  n76 --> n150
  n143 --> n150
  n144 --> n150
  n133 --> n150
  n95 --> n151
  n97 --> n151
  n116 --> n151
  n80 --> n151
  n145 --> n151
  n140 --> n151
  n105 --> n151
  n127 --> n152
  n128 --> n152
  n129 --> n152
  n151 --> n152
  n152 --> n153
  n142 --> n153
  n153 --> n154
  n153 --> n155
  n154 --> n156
  n83 --> n157
  n155 --> n157
  n136 --> n158
  n150 --> n158
  n148 --> n158
  n138 --> n158
  n84 --> n158
  n103 --> n158
  n117 --> n158
  n78 --> n159
  n122 --> n159
  n156 --> n159
  n158 --> n160
  n137 --> n160
  n139 --> n160
  n93 --> n160
  n157 --> n161
  n124 --> n161
  n125 --> n161
  n160 --> n162
  n161 --> n163
  n162 --> n164
  n141 --> n164
  n78 --> n165
  n122 --> n165
  n163 --> n165
  n132 --> n166
  n164 --> n166
  n149 --> n166
  n135 --> n167
  n147 --> n167
  n165 --> n167
  n81 --> n167
  n166 --> n167
  n118 --> n167
  n134 --> n168
  n167 --> n168
  n159 --> n169
  n168 --> n169
  n82 --> n169
  n169 --> n170
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `HandsCancel.two_band_no_go`

```mermaid
flowchart BT
  n0[("fderiv_comp_add_right")]:::base
  n1[("ContDiff.contDiffAt<br/>ContDiff.continuous_fderiv<br/>ContDiffAt.hasStrictFDerivAt_fderiv<br/>Continuous.comp<br/>Continuous.continuousAt<br/>ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero<br/>and 10 more")]:::base
  n2[("Algebra and logic<br/>(Mathlib)")]:::base
  n3[("ContDiff.comp<br/>ContDiff.differentiable<br/>ContDiff.mul<br/>ContDiffBump.contDiff<br/>ContDiffBump.continuous<br/>ContDiffBump.nonneg<br/>and 30 more")]:::base
  n4[("ContDiff.continuous<br/>Continuous.continuousAt<br/>ContinuousAt.eventually_ne<br/>Pi.compact_Icc_space'<br/>Set.Infinite.exists_accPt_of_subset_isCompact<br/>accPt_iff_frequently_nhdsNE<br/>and 3 more")]:::base
  n5[("ContDiff.differentiable<br/>ContDiff.fderiv_right<br/>Differentiable.clm_apply<br/>Differentiable.comp<br/>Differentiable.mul<br/>Differentiable.sub<br/>and 4 more")]:::base
  n6[("ContDiff.contDiffAt<br/>ContDiff.differentiable<br/>ContDiff.fderiv_right<br/>ContDiffAt.isSymmSndFDerivAt<br/>ContinuousLinearMap.comp_zero<br/>ContinuousLinearMap.continuousSemilinearMapClass<br/>and 11 more")]:::base
  n7[("ContDiff.continuous<br/>ContDiff.continuous_fderiv<br/>Continuous.clm_apply<br/>Continuous.comp<br/>Continuous.continuousOn<br/>Continuous.mul<br/>and 12 more")]:::base
  n8[("ContDiff.continuous<br/>ContDiff.continuous_fderiv<br/>ContDiff.differentiable<br/>Continuous.clm_apply<br/>Continuous.comp<br/>Continuous.continuousOn<br/>and 26 more")]:::base
  n9[("gt_mem_nhds<br/>nhdsGT_neBot<br/>nhdsWithin_le_nhds<br/>self_mem_nhdsWithin")]:::base
  n10[("ContDiff.comp<br/>ContDiff.div_const<br/>ContDiff.neg<br/>ContDiff.sub<br/>ContinuousLinearMap.contDiff<br/>contDiff_pi")]:::base
  n11[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n12["HandsCancel.fderiv_repeat"]:::proved
  n13["HandsCancel.good_patch"]:::proved
  n14["HandsCancel.repeat_all"]:::proved
  n15("HandsCancel.slac"):::definition
  n16["HandsCancel.sum_sign_eq"]:::proved
  n17("HandsCancel.unitStep"):::definition
  n18["stays_above"]:::proved
  n19["HandsCancel.det_steps"]:::proved
  n20["HandsCancel.exists_test"]:::proved
  n21["HandsCancel.finitely_many_points"]:::proved
  n22("HandsCancel.splitting"):::definition
  n23["HandsCancel.sum_steps"]:::proved
  n24("HandsCancel.testFlow"):::definition
  n25["HandsCancel.bands_meet_iff"]:::proved
  n26["HandsCancel.testFlow_differentiable"]:::proved
  n27["HandsCancel.testFlow_out"]:::proved
  n28["HandsCancel.period_total_zero"]:::proved
  n29["HandsCancel.box_hands_cancel"]:::proved
  n30["HandsCancel.hands_cancel"]:::proved
  n31["HandsCancel.right_handed_eq_left_handed"]:::proved
  n32["HandsCancel.two_band_no_go"]:::proved
  n11 --> n0
  n0 --> n12
  n11 --> n1
  n1 --> n13
  n2 --> n14
  n2 --> n16
  n2 --> n18
  n2 --> n19
  n11 --> n3
  n3 --> n20
  n11 --> n4
  n4 --> n21
  n2 --> n23
  n2 --> n25
  n11 --> n5
  n5 --> n26
  n11 --> n6
  n6 --> n27
  n11 --> n7
  n7 --> n28
  n11 --> n8
  n8 --> n29
  n11 --> n9
  n9 --> n30
  n11 --> n10
  n10 --> n32
  n11 --> n2
  n17 --> n19
  n17 --> n20
  n13 --> n21
  n15 --> n22
  n17 --> n23
  n17 --> n24
  n22 --> n25
  n24 --> n26
  n19 --> n27
  n23 --> n27
  n24 --> n27
  n12 --> n28
  n26 --> n28
  n27 --> n28
  n20 --> n29
  n13 --> n29
  n28 --> n29
  n18 --> n29
  n29 --> n30
  n14 --> n30
  n21 --> n31
  n30 --> n31
  n16 --> n31
  n25 --> n32
  n31 --> n32
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## Six bodies

### `SixBodies.one_future`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("SixBodies.pull"):::definition
  n3("SixBodies.Moves"):::definition
  n4["SixBodies.one_future"]:::proved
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

### `SixBodies.momentum_kept`

```mermaid
flowchart BT
  n0[("norm_sub_rev")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("SixBodies.pull"):::definition
  n3("SixBodies.Moves"):::definition
  n4["SixBodies.pulls_cancel"]:::proved
  n5["SixBodies.momentum_kept"]:::proved
  n1 --> n0
  n0 --> n4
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

### `SixBodies.hexagon_turns`

```mermaid
flowchart BT
  n0[("norm_mul")]:::base
  n1[("Complex.normSq_eq_norm_sq<br/>Real.sq_sqrt<br/>norm_nonneg")]:::base
  n2[("Complex.norm_real<br/>Real.mul_self_sqrt<br/>Real.norm_of_nonneg<br/>Real.sq_sqrt<br/>Real.sqrt_pos_of_pos<br/>norm_mul")]:::base
  n3[("Complex.exp_ne_zero<br/>Complex.exp_neg<br/>Complex.norm_exp_ofReal_mul_I<br/>Complex.ofReal_cos<br/>NormedDivisionRing.to_normOneClass<br/>norm_pow")]:::base
  n4[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n5("SixBodies.pull"):::definition
  n6("SixBodies.Moves"):::definition
  n7["SixBodies.pull_turns"]:::proved
  n8("SixBodies.corner"):::definition
  n9["SixBodies.corner_far"]:::proved
  n10("SixBodies.grip"):::definition
  n11["SixBodies.hexagon_pull"]:::proved
  n12["SixBodies.hexagon_turns"]:::proved
  n4 --> n0
  n0 --> n7
  n4 --> n1
  n1 --> n9
  n4 --> n2
  n2 --> n11
  n4 --> n3
  n3 --> n12
  n5 --> n6
  n5 --> n7
  n6 --> n8
  n8 --> n9
  n8 --> n10
  n9 --> n11
  n10 --> n11
  n11 --> n12
  n7 --> n12
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `SixBodies.hexagon_can_turn`

```mermaid
flowchart BT
  n0[("Real.cos_arccos<br/>Real.sqrt_pos_of_pos")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("SixBodies.pull"):::definition
  n3("SixBodies.Moves"):::definition
  n4("SixBodies.corner"):::definition
  n5("SixBodies.grip"):::definition
  n6["SixBodies.hexagon_can_turn"]:::proved
  n1 --> n0
  n0 --> n6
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

## Edge computing and straight light

### `EdgeComputing.fewest_rounds`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("EdgeComputing.DependsOn"):::definition
  n3("EdgeComputing.gossip"):::definition
  n4("IsLocal"):::definition
  n5("Within"):::definition
  n6("EdgeComputing.Knows"):::definition
  n7["Within.self"]:::proved
  n8["Within.succ"]:::proved
  n9["EdgeComputing.gossip_local"]:::proved
  n10["speed_limit"]:::proved
  n11["EdgeComputing.gossip_reaches"]:::proved
  n12["EdgeComputing.too_few_rounds"]:::proved
  n13["EdgeComputing.fewest_rounds"]:::proved
  n0 --> n7
  n0 --> n8
  n0 --> n9
  n1 --> n0
  n4 --> n6
  n5 --> n7
  n5 --> n8
  n3 --> n9
  n4 --> n9
  n4 --> n10
  n8 --> n10
  n3 --> n11
  n7 --> n11
  n8 --> n11
  n2 --> n12
  n10 --> n12
  n6 --> n13
  n9 --> n13
  n11 --> n13
  n12 --> n13
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `EdgeComputing.cannot_count`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2["EdgeComputing.cannot_count"]:::proved
  n0 --> n2
  n1 --> n0
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `EdgeComputing.lossy_agree`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("heat"):::definition
  n3("share"):::definition
  n4("EdgeComputing.Heard"):::definition
  n5("EdgeComputing.lossy"):::definition
  n6["heat_total"]:::proved
  n7["share_nonneg"]:::proved
  n8["share_sum"]:::proved
  n9["heat_eq"]:::proved
  n10["EdgeComputing.heard_share"]:::proved
  n11["EdgeComputing.lossy_total"]:::proved
  n12["EdgeComputing.lossy_step"]:::proved
  n13["heat_le"]:::proved
  n14["le_heat"]:::proved
  n15["EdgeComputing.lossy_agree"]:::proved
  n0 --> n6
  n0 --> n7
  n0 --> n8
  n0 --> n9
  n1 --> n0
  n3 --> n4
  n2 --> n5
  n2 --> n6
  n3 --> n7
  n3 --> n8
  n2 --> n9
  n3 --> n9
  n4 --> n10
  n7 --> n10
  n5 --> n11
  n6 --> n11
  n5 --> n12
  n9 --> n12
  n9 --> n13
  n7 --> n13
  n8 --> n13
  n9 --> n14
  n7 --> n14
  n8 --> n14
  n10 --> n15
  n12 --> n15
  n11 --> n15
  n13 --> n15
  n14 --> n15
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `StraightLight.light_is_not_twisted`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2("Node"):::definition
  n3("ahead"):::definition
  n4("back"):::definition
  n5("field"):::definition
  n6["StraightLight.nothing_from_nothing"]:::proved
  n7["back_ahead"]:::proved
  n8("current"):::definition
  n9["light_is_maxwell"]:::proved
  n10["StraightLight.light_is_not_twisted"]:::proved
  n0 --> n6
  n0 --> n7
  n1 --> n0
  n2 --> n3
  n2 --> n4
  n3 --> n5
  n3 --> n6
  n4 --> n6
  n3 --> n7
  n4 --> n7
  n4 --> n8
  n5 --> n8
  n7 --> n9
  n8 --> n9
  n6 --> n10
  n9 --> n10
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

## Red and blue shift

### `Shifts.doppler`

```mermaid
flowchart BT
  n0[("AddMonoid.continuousConstSMul_nat<br/>Asymptotics.IsBigO.of_bound<br/>Asymptotics.IsBigO.prod_left<br/>Asymptotics.IsBigO.trans_tendsto<br/>Asymptotics.IsLittleO.comp_tendsto<br/>Asymptotics.IsLittleO.congr_left<br/>and 32 more")]:::base
  n1[("HasDerivAt.comp<br/>HasDerivAt.deriv")]:::base
  n2[("HasDerivAt.mul_const<br/>hasDerivAt_id")]:::base
  n3[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n4["Shifts.arrival_rate"]:::proved
  n5("Shifts.shift"):::definition
  n6["Shifts.shift_eq"]:::proved
  n7["Shifts.doppler"]:::proved
  n3 --> n0
  n0 --> n4
  n3 --> n1
  n1 --> n6
  n3 --> n2
  n2 --> n7
  n5 --> n6
  n4 --> n7
  n6 --> n7
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `Shifts.motion_shift`

```mermaid
flowchart BT
  n0[("HasDerivAt.comp<br/>HasDerivAt.deriv")]:::base
  n1[("HasDerivAt.const_add<br/>HasDerivAt.fun_add<br/>HasDerivAt.mul_const<br/>HasDerivAt.norm_sq<br/>HasDerivAt.smul_const<br/>HasDerivAt.sqrt<br/>and 4 more")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("Shifts.shift"):::definition
  n4["Shifts.shift_eq"]:::proved
  n5["Shifts.motion_shift"]:::proved
  n2 --> n0
  n0 --> n4
  n2 --> n1
  n1 --> n5
  n3 --> n4
  n4 --> n5
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `Shifts.shift_hides_who_moves`

```mermaid
flowchart BT
  n0[("Real.mul_self_sqrt<br/>Real.sqrt_div<br/>Real.sqrt_mul<br/>Real.sqrt_pos<br/>Real.sqrt_pos_of_pos")]:::base
  n1[("HasDerivAt.comp<br/>HasDerivAt.deriv")]:::base
  n2[("HasDerivAt.div_const<br/>HasDerivAt.mul_const<br/>Real.mul_self_sqrt<br/>Real.sqrt_pos<br/>hasDerivAt_id")]:::base
  n3[("HasDerivAt.const_mul<br/>HasDerivAt.fun_add<br/>HasDerivAt.mul_const<br/>hasDerivAt_id")]:::base
  n4[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n5("Shifts.away"):::definition
  n6("Shifts.shift"):::definition
  n7["Shifts.away_eq"]:::proved
  n8["Shifts.shift_eq"]:::proved
  n9["Shifts.eye_moves"]:::proved
  n10["Shifts.lamp_moves"]:::proved
  n11["Shifts.shift_hides_who_moves"]:::proved
  n4 --> n0
  n0 --> n7
  n4 --> n1
  n1 --> n8
  n4 --> n2
  n2 --> n9
  n4 --> n3
  n3 --> n10
  n5 --> n7
  n6 --> n8
  n7 --> n9
  n8 --> n9
  n7 --> n10
  n8 --> n10
  n9 --> n11
  n10 --> n11
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `Shifts.same_beat_everywhere`

```mermaid
flowchart BT
  n0[("Algebra and logic<br/>(Mathlib)")]:::base
  n1[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n2["Shifts.same_beat_everywhere"]:::proved
  n0 --> n2
  n1 --> n0
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `Shifts.climbing_is_red`

```mermaid
flowchart BT
  n0[("HasDerivAt.comp<br/>HasDerivAt.deriv")]:::base
  n1[("HasDerivAt.add_const<br/>HasDerivAt.mul_const<br/>hasDerivAt_id")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("Shifts.shift"):::definition
  n4("restingClock"):::definition
  n5["Shifts.shift_eq"]:::proved
  n6["Shifts.gravity_shift"]:::proved
  n7["Shifts.climbing_is_red"]:::proved
  n2 --> n0
  n0 --> n5
  n2 --> n1
  n1 --> n6
  n3 --> n5
  n5 --> n6
  n6 --> n7
  n4 --> n7
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `Shifts.horizon_shift`

```mermaid
flowchart BT
  n0[("HasDerivAt.comp<br/>HasDerivAt.deriv")]:::base
  n1[("HasDerivAt.add_const<br/>HasDerivAt.mul_const<br/>hasDerivAt_id")]:::base
  n2[("Algebra and logic<br/>(Mathlib)")]:::base
  n3[("ContinuousAt.div<br/>ContinuousAt.sqrt<br/>ContinuousAt.sub<br/>ContinuousAt.tendsto<br/>Real.sqrt_pos<br/>Real.sqrt_zero<br/>and 6 more")]:::base
  n4[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n5("Shifts.shift"):::definition
  n6("SmoothLimit.HolesAndCosmos.bendAt"):::definition
  n7["Shifts.shift_eq"]:::proved
  n8("SmoothLimit.HolesAndCosmos.holeRate"):::definition
  n9["Shifts.gravity_shift"]:::proved
  n10("Shifts.holeClock"):::definition
  n11["Shifts.holeClock_eq"]:::proved
  n12["Shifts.horizon_shift"]:::proved
  n4 --> n0
  n0 --> n7
  n4 --> n1
  n1 --> n9
  n2 --> n11
  n4 --> n3
  n3 --> n12
  n4 --> n2
  n5 --> n7
  n6 --> n8
  n7 --> n9
  n8 --> n10
  n10 --> n11
  n9 --> n12
  n11 --> n12
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

### `Shifts.stretch_shift`

```mermaid
flowchart BT
  n0[("HasDerivAt.comp<br/>HasDerivAt.deriv")]:::base
  n1[("ContinuousAt.continuousWithinAt<br/>ContinuousAt.div<br/>ContinuousAt.tendsto<br/>ContinuousLinearMap.ext_ring<br/>ContinuousOn.continuousAt<br/>Convex.is_const_of_fderivWithin_eq_zero<br/>and 22 more")]:::base
  n2[("Lean's three axioms<br/>propext, Classical.choice, Quot.sound")]:::base
  n3("Shifts.shift"):::definition
  n4["Shifts.shift_eq"]:::proved
  n5["Shifts.stretch_shift"]:::proved
  n2 --> n0
  n0 --> n4
  n2 --> n1
  n1 --> n5
  n3 --> n4
  n4 --> n5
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
  n3("Within"):::definition
  n4("grip"):::definition
  n5("heat"):::definition
  n6("runArr"):::definition
  n7("verlet"):::definition
  n8("EdgeComputing.lossy"):::definition
  n9("TrussRule"):::definition
  n10("hop"):::definition
  n11("vol"):::definition
  n12("home"):::definition
  n13("joined"):::definition
  n14["vol_add1"]:::proved
  n15["vol_add2"]:::proved
  n16["vol_add3"]:::proved
  n17["vol_same"]:::proved
  n18["vol_smul1"]:::proved
  n19["vol_smul2"]:::proved
  n20["vol_smul3"]:::proved
  n21["vol_swap"]:::proved
  n22("evened"):::definition
  n23("[anonymous]"):::definition
  n24("layer3"):::definition
  n25("layer2"):::definition
  n26("ruleOf"):::definition
  n27["rule_geometry"]:::proved
  n28["every_geometry"]:::proved
  n0 --> n14
  n0 --> n15
  n0 --> n16
  n0 --> n17
  n0 --> n18
  n0 --> n19
  n0 --> n20
  n0 --> n21
  n0 --> n27
  n1 --> n0
  n5 --> n8
  n2 --> n9
  n4 --> n10
  n2 --> n11
  n10 --> n12
  n11 --> n13
  n11 --> n14
  n11 --> n15
  n11 --> n16
  n11 --> n17
  n11 --> n18
  n11 --> n19
  n11 --> n20
  n11 --> n21
  n13 --> n22
  n8 --> n23
  n3 --> n23
  n22 --> n23
  n12 --> n23
  n6 --> n23
  n7 --> n23
  n14 --> n23
  n15 --> n23
  n16 --> n23
  n18 --> n23
  n19 --> n23
  n20 --> n23
  n23 --> n24
  n24 --> n25
  n9 --> n26
  n25 --> n26
  n17 --> n26
  n21 --> n26
  n26 --> n27
  n27 --> n28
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

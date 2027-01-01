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

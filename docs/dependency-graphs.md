# Dependency graphs

What the hardest questions about QTS rest on, and how far the proofs go. Green boxes are proved, with the theorem name in italics. Yellow are assumed, blue are measured and red are open. Arrows run upwards and show the line of argument; dotted ones are looser links. The subgraphs show exactly what each proof uses.

[Subgraphs](subgraphs.md) follow each result down to its base: Mathlib facts and Lean's three axioms.

| Question | Answer so far |
|---|---|
| Does general relativity follow from the truss? | Its linear, weak-field equations do, given four assumptions. The full theory does not yet. |
| Can QTS predict particle masses, the strength of gravity and dark energy? | No. It is proved that the present rules fit other values equally well. One measured number links strut length and G. |
| Is space really a truss? | No proof can say. Any given strut length can be refuted by observation; no measurement so far reaches the Planck length. |

## General relativity from the truss (§69)

```mermaid
flowchart BT
  n0(["Small changes of strut lengths<br/>form a symmetric tensor field"]):::assumed
  n1(["Relabelling nodes<br/>changes nothing physical"]):::assumed
  n2(["The rule comes from an energy<br/>with two differences"]):::assumed
  n3(["Space and time directions<br/>share one speed c"]):::assumed
  n4(["Struts store energy quadratically;<br/>mass loads them with strength 4πG"]):::assumed
  n5["Five free numbers become two<br/><i>relabelling_forces</i>"]:::proved
  n6["Two become one<br/><i>energy_symmetric</i>"]:::proved
  n7["Einstein's linear equations,<br/>up to one strength<br/><i>einstein_forced</i>"]:::proved
  n8["Matter must be conserved<br/><i>source_conserved</i>"]:::proved
  n9["Poisson's law on the truss<br/><i>poisson_from_energy</i>"]:::proved
  n10["Newton's gravity solves them<br/><i>newton_from_einstein</i>"]:::proved
  n11["Light feels twice the pull<br/><i>light_feels_double</i>"]:::proved
  n12[/"Strength of gravity G"/]:::measured
  n13{{"Gravity's own energy acts as a source<br/>on the truss, at every order"}}:::open
  n14{{"The truss has a smooth limit<br/>with no preferred direction"}}:::open
  n15{{"Full general relativity"}}:::open
  n0 --> n5
  n1 --> n5
  n3 --> n5
  n2 --> n6
  n5 --> n7
  n6 --> n7
  n7 --> n8
  n7 --> n10
  n4 --> n9
  n9 -.-> n10
  n10 --> n11
  n12 --> n10
  n8 --> n13
  n7 --> n13
  n13 --> n15
  n14 --> n15
  n11 -.-> n15
  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff
```

**Still needed.** Gravity's own energy must act as a source at every order, and the truss must have a smooth limit. In smooth space the first step is known to lead to Einstein's theory. On a truss both are open.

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

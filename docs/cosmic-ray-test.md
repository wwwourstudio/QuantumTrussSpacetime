# A cosmic-ray test of the truss

Written down on 2 January 2027, **before** opening any events from the Pierre Auger Observatory. The Results section at the end is added afterwards.

## The idea

On a truss, very energetic light lags slightly. That makes it harder for light to turn into matter in the air. So part of a big air shower's light slips through to the ground without making a flash, and telescopes watching the sky see too little energy.

- The extra cost of making a pair: `pair_cost`.
- It matters above about 2.2 × 10¹⁷ eV, if struts are a Planck length long and the lag factor χ is 1: `pair_energy`.
- In QTS matter lags too, which weakens the effect: `matter_lag_helps`.

The slowing of pair-making by lagging light is known physics ([Rubtsov, Satunin and Sibiryakov 2012](https://arxiv.org/abs/1204.5782)).

## What is already known

[Martynenko and others 2026](https://arxiv.org/abs/2608.05106) looked for this in the depth of Auger's showers. They write light's lag as E² = k² − k⁴/M² and find M above about 7 × 10¹⁸ GeV. They call this a toy analysis, good to an order of magnitude, and it lets only light lag.

| | M |
|---|---|
| Their limit | 7 × 10¹⁸ GeV |
| QTS, light alone lagging (χ = 1) | 4.2 × 10¹⁹ GeV |
| QTS, matter lagging too: our estimate of the equivalent | about 6 × 10¹⁹ GeV |

So Planck-length struts pass, by a factor of about 6 to 9. Turned round (`limit_bounds_struts`), struts longer than about 6 to 9 Planck lengths, divided by √χ, are disfavoured. That is as rough as the limit it rests on.

## The prediction

From the fitted formulas in that paper, with M = 6.3 × 10¹⁹ GeV. How much energy the sky telescopes miss:

| Energy | Protons | Helium | Nitrogen | Iron |
|---|---|---|---|---|
| 10¹⁸ eV | 0.2% | 0 | 0 | 0 |
| 10¹⁹ eV | 10% | 1% | 0.1% | 0 |
| 2 × 10¹⁹ eV | 18% | 4% | 0.4% | 0 |
| 3 × 10¹⁹ eV | 24% | 8% | 1% | 0.1% |

Given as true energy over seen energy, less one. Shower depth changes by less than 2 g/cm², too little to see.

## The test, fixed in advance

1. Use Auger's public hybrid events, seen both by telescopes (energy E) and by detectors on the ground (signal S38).
2. Fit a straight line for log₁₀ E against log₁₀ S38 on events with 18.4 ≤ log₁₀ E_ground < 19.0, where E_ground is the published ground energy.
3. Take the events with log₁₀ E_ground ≥ 19.0. Let Δ be the mean of log₁₀ E minus the line.
4. A dip means missing light. If all were protons, expect Δ of about −0.05. For helium, about −0.01. For heavier nuclei, 0.

**How it will be read**

- Δ above −0.05 by more than twice its error: "all protons and Planck-length struts" is disfavoured. Auger already finds mostly heavier nuclei, so this alone does **not** rule out QTS.
- Δ below zero by more than three times its error: something is missing, and ordinary causes must be checked first.
- Anything else: no answer. This is the likeliest result, because only a tenth of the data is public.

## What would decide it

Finding protons among the highest-energy particles, one by one. Auger's upgrade, [AugerPrime](https://arxiv.org/abs/1604.03637), is built to tell light particles from heavy ones. With protons picked out, the missing 10 to 24% should either be there or not.

# Negative energy: what is known, and what connects

An audit on 1 January 2027. It covers the main results, not every paper. Names in code font are theorems in [`QTS.lean`](../QTS.lean).

**In short.** Negative energy is real. It is small, brief and always paid for. On a truss we can prove a floor that smooth space does not have. Nothing found here makes it cheap.

## What is known

| Finding | Where it stands | In QTS |
|---|---|---|
| Two plates close together lower the energy of the space between them (Casimir 1948) | The force is measured. The energy density itself has not been measured directly | `casimir_negative`, `casimir_limit` (§57) |
| Quantum theory breaks every pointwise rule that says energy is positive | Settled: [Kontou and Sanders 2020](https://arxiv.org/abs/2003.01815) | `negative_expectation` (§57) |
| Averaged over time, negative energy has a limit: the more of it, the shorter it lasts | Proved for many fields: [Fewster 2012](https://arxiv.org/abs/1208.5399) | `negative_energy_budget` (§57) takes the limit as given |
| A pulse of negative energy must be repaid with interest | Proved for simple pulses of massless fields: [Ford and Roman 1999](https://arxiv.org/abs/gr-qc/9901074) | `debt_is_covered` (§93), without the interest |
| A mirror moving fast turns vacuum into light | Seen in a superconducting circuit: [Wilson and others 2011](https://arxiv.org/abs/1105.4714) | Not done |
| News from one place lets you draw energy from the vacuum at another | Proposed by [Hotta 2008](https://arxiv.org/abs/0803.0348); shown on small quantum systems [in 2022](https://arxiv.org/abs/2203.16269) and [in 2023](https://arxiv.org/abs/2301.02666) | `news_price`, `kick_floor` (§93) |
| Joining the two ends of an entangled pair of black holes makes the negative energy that opens the wormhole between them | Calculated, not observed: [Gao, Jafferis and Wall 2016](https://arxiv.org/abs/1608.05687) | `strut_cost_eq` (§93) is a first step |
| Some states hold more negative energy than the Casimir vacuum | Found numerically on a lattice: [Swingle and Van Raamsdonk 2022](https://arxiv.org/abs/2212.02609) | Not done |
| Does negative energy weigh less than nothing? | Not yet measured. [Archimedes](https://arxiv.org/abs/1511.04269) is being built to weigh a Casimir cavity | Gravity answers to energy in §85, so QTS says yes |

## How the pieces connect

None of these links is claimed as new physics. Some may be known to specialists. Each says what is proved and what is a reading.

1. **A smallest length puts a floor under negative energy.** In smooth space the energy of a gap falls without limit as it closes. On a truss it stops at −πħ√s/16 (`gap_floor`). Every node has a floor as well, because its energy is a sum of squares (`node_floor`). For Planck-length struts both floors lie near the Planck energy, far beyond anything in a laboratory.
2. **News is the fuel.** Shifting a node without news gains nothing (`no_news_no_gain`). With news the gain is exactly the square of how well the news tracks the force, over twice its mean square times the stiffness (`news_price`). Steering by feedback and teleporting energy follow the same formula. Perfect news still stops at a limit (`kick_floor`).
3. **Entanglement is a discount.** A new strut costs energy, never releases it (`new_strut_costs`). The price falls as its ends move together and is zero exactly when they always agree (`free_strut_iff`). That fits the idea that entanglement and wormholes go together: a bridge is cheapest where the two ends already agree. Ordinary correlation gives the same discount, so this alone does not single out entanglement.
4. **Fitting an ordinary strut does not supply the negative energy.** In the wormhole calculation the joint between the ends lowers the energy. Fitting a strut of positive weight raises it (`new_strut_costs`). Energy may still sink elsewhere once the truss settles, which is not worked out here. This is a real difficulty for the picture of wormholes as struts.
5. **The bill is two black holes.** The energy c⁴r/G that a wormhole wants is exactly twice the energy of a black hole of the same radius (`bill_is_two_black_holes`). For one metre that is over 10⁴⁴ J (`metre_wormhole`).
6. **The bill in nodes.** It also equals one Planck energy for every Planck length of radius. So the floor does not forbid a wormhole. It says at least how many nodes must be at their lowest (`wormhole_bill`).

## Can it be cheap?

Not with anything here. The limits above say how little can be drawn, not how to draw more. Three questions would change the picture:

- Does a truss obey a limit over time like the one for smooth fields? That is within reach for a free field.
- How much negative energy can a whole slab of truss hold, not just one node? Point 1 gives a floor, but probably not the best one.
- Can a joint of the right sign come from any QTS rule? Without it, point 4 stands.

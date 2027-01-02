# The atoms test: does everything keep the same top speed?

2 January 2027. **Result: the simplest form of QTS fails.** On a cubic truss with smooth time, matter ends up about 1% slower than light. Measurements allow about one part in 10¹¹. Real ticks make the gap bigger, not smaller.

## The question

Put matter and light on a truss with exactly the same top speed. Then let them act on each other, as charged matter does. Do they still have the same top speed afterwards?

[Collins and others](https://arxiv.org/abs/gr-qc/0403053) argued in 2004 that in general they do not, however fine the truss is. §76 found the same in a toy model. Here is the number for a cubic truss.

## What we found

| Time on the truss | Matter minus light |
|---|---|
| Smooth time, matter rule r = ½ | −1.0% |
| Smooth time, r = 1 | −1.3% |
| Smooth time, r = 2 | −1.6% |
| Time as just another direction of space (not real time) | 0, exactly, by symmetry |

- **The length of the struts drops out.** Planck-length struts do not help.
- **It is not about direction.** A cube looks the same along its three axes, and that is enough to stop a percent-size effect that depends on direction. What remains there shrinks with the square of the strut length and is far too small to see. An earlier version of our list got this wrong.
- **It is about speed.** Nothing in a cube ties time to space, so each kind of particle drifts to a top speed of its own.

## What measurements say

- Electrons and light have the same top speed to about 10⁻¹¹ ([Hohensee and others 2008](https://arxiv.org/abs/0809.3442)). A later analysis [goes further](https://arxiv.org/abs/1005.2994). We are about a billion times over.
- If matter were 1.3% slower than light, gamma rays above about 6 MeV would fall apart into matter by themselves in empty space. They cross the universe.
- The Earth also moves. If the truss is at rest with the oldest light, our speed of 370 km/s would turn a 1% gap into a direction effect of about 10⁻⁸. For neutrons the limit is [about 10⁻²⁹](https://arxiv.org/abs/1106.0738).

## Ways out

1. **Ticks that match struts: tried, and it does not work.** See the next section.
2. **Fine tuning.** Give each kind of particle a slightly different speed at the start, chosen to cancel the drift to one part in a billion. That works, and explains nothing.
3. **Another symmetry.** Polchinski names supersymmetry as the only known exception. QTS has none.

## Real ticks

The gap vanishes if time is just another direction of space, as in a four-dimensional cube. Could ticks give QTS that symmetry? Real time enters with the opposite sign, and [Polchinski](https://arxiv.org/abs/1106.6346) made that objection to an earlier proposal of this kind. So we calculated with real ticks: light moves by QTS's leapfrog rule (§61), and matter feels it at each tick. The tick is given as a share of a strut's light-travel time; the rule for light allows at most 0.577.

| Matter rule | Smooth time | Small tick (0.2) | Large tick |
|---|---|---|---|
| r = ¼ | −0.80% | −0.81% | −1.20% (tick 0.577) |
| r = ½ | −1.00% | −1.02% | −1.23% (tick 0.5) |
| r = 1 | −1.27% | −1.28% | −1.34% (tick 0.35) |

**Ticks push the gap the wrong way.** That is the opposite sign at work: a step along a fourth direction of space closes the gap, a step in real time widens it.

There is a second problem. Ticks keep energy only up to whole turns per tick, so with long ticks empty space can make matter and light out of nothing. At this order that is ruled out for ticks below about 0.57 for r = ½, 0.39 for r = 1 and 0.22 for r = 2. Higher orders might allow a slower leak at any tick. We have not calculated it.

## How it was done

First order in the electric charge, α = 1/137. Massless charged matter of Wilson's type on a cubic truss, where r sets how the extra species are removed; light is the field of §84. We compare how the rule for matter changes along time and along space, and do the same for light with one kind of matter. Run it: [`atoms_test.py`](atoms_test.py), and [`atoms_ticks.py`](atoms_ticks.py) for real ticks.

Checks:

- with time and space alike the program gives zero, to better than one part in 10⁶;
- finer grids and smaller cutoffs change the result by about 1% of itself;
- two different methods agree for smooth time: −0.133 and −0.132, in units of the charge squared;
- the formula for ticks matches a small system solved exactly.

## What this does not settle

- QTS's own matter rule, `turnRule` (§109), was not used. Nothing suggests it would do better: changing r moved the number but did not remove it.
- Trusses with diagonals and higher orders were not calculated. Diagonals still do not tie time to space, so there is no known reason for the gap to vanish there.
- Other ways to let matter move in ticks are possible. We used one.
- The gap is the one at the scale of the struts. On the way down to laboratory energies it should shrink somewhat, but not a billion times.
- This is a numerical calculation, not a Lean proof.

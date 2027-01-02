# The atoms test: does everything keep the same top speed?

2 January 2027. **Result: the simplest form of QTS fails.** On a cubic truss with smooth time, matter ends up about 1% slower than light. Measurements allow about one part in 10¹¹. One way out is left open, and it is not proved.

## The question

Put matter and light on a truss with exactly the same top speed. Then let them act on each other, as charged matter does. Do they still have the same top speed afterwards?

[Collins and others](https://arxiv.org/abs/gr-qc/0403053) argued in 2004 that in general they do not, however fine the truss is. §76 found the same in a toy model. Here is the number for a cubic truss.

## What we found

| Time on the truss | Matter minus light |
|---|---|
| Time treated exactly like a fourth direction of space | 0, exactly, by symmetry |
| Smooth time, matter rule r = ½ | −1.0% |
| Smooth time, r = 1 | −1.3% |
| Smooth time, r = 2 | −1.6% |

- **The length of the struts drops out.** Planck-length struts do not help.
- **It is not about direction.** A cube looks the same along its three axes, and that is enough to stop a percent-size effect that depends on direction. What remains there shrinks with the square of the strut length and is far too small to see. An earlier version of our list got this wrong.
- **It is about speed.** Nothing in a cube ties time to space, so each kind of particle drifts to a top speed of its own.

## What measurements say

- Electrons and light have the same top speed to about 10⁻¹¹ ([Hohensee and others 2008](https://arxiv.org/abs/0809.3442)). A later analysis [goes further](https://arxiv.org/abs/1005.2994). We are about a billion times over.
- If matter were 1.3% slower than light, gamma rays above about 6 MeV would fall apart into matter by themselves in empty space. They cross the universe.
- The Earth also moves. If the truss is at rest with the oldest light, our speed of 370 km/s would turn a 1% gap into a direction effect of about 10⁻⁸. For neutrons the limit is [about 10⁻²⁹](https://arxiv.org/abs/1106.0738).

## Ways out

1. **Ticks that match struts.** If time enters exactly like a fourth direction, the effect is zero. But that is the symmetry of a four-dimensional cube, where time is just another direction of space. Real time enters with the opposite sign, and real ticks do not have this symmetry. [Polchinski](https://arxiv.org/abs/1106.6346) made this objection to an earlier proposal of this kind. QTS would need to show why the symmetry should hold anyway.
2. **Fine tuning.** Give each kind of particle a slightly different speed at the start, chosen to cancel the drift to one part in a billion. That works, and explains nothing.
3. **Another symmetry.** Polchinski names supersymmetry as the only known exception. QTS has none.

## How it was done

First order in the electric charge, α = 1/137. Massless charged matter of Wilson's type on a cubic truss, where r sets how the extra species are removed; light is the field of §84. We compare how the rule for matter changes along time and along space, and do the same for light with one kind of matter. Run it: [`atoms_test.py`](atoms_test.py).

Checks:

- with time and space alike the program gives zero, to better than one part in 10⁶;
- finer grids and smaller cutoffs change the result by about 1% of itself;
- as ticks get shorter the answer runs smoothly to the smooth-time one.

## What this does not settle

- QTS's own matter rule, `turnRule` (§109), was not used. Nothing suggests it would do better: changing r moved the number but did not remove it.
- Real ticks, with the true sign of time, were not calculated. Nor were trusses with diagonals, or higher orders.
- The gap is the one at the scale of the struts. On the way down to laboratory energies it should shrink somewhat, but not a billion times.
- This is a numerical calculation, not a Lean proof.

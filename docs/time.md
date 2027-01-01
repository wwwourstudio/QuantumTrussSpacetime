# Time in QTS

Time does several jobs at once. This page takes them apart. Each claim names the Lean theorem that proves it. Most are in §94, `QTSLib/QTS/Origins/Time.lean`.

Much of this is known physics, rebuilt from struts. Lean checks the reasoning. It can't check that space is a truss.

## The short version

| Question | Answer | Theorem |
|---|---|---|
| What does a clock count? | Changes of direction | `time_is_turning` |
| Does light age? | No, because it never turns | `no_turn_no_time` |
| Why do moving clocks run slow? | More of their steps point one way | `moving_clock_slow` |
| Who ages more, the twin who stays or the one who travels? | The one who stays | `twins`, `traveller_younger` |
| Why is matter a clock? | Its wave turns at a rate set by its mass | `matter_counts_time` |
| How fast can a clock beat? | Once in two ticks at most | `fastest_beat` |
| What does "before" mean? | Light can get from one event to the other | `before_iff_light_steps` |
| Is there a shared "now"? | No | `same_time_for_someone` |
| Why do clocks run slow near a mass? | The tick struts are shorter there | `lower_clock_slow` |
| Did time begin? | Yes, if the truss is finite and has no loops in time | `first_moment` |
| Why does time have a direction? | Something has to be forgotten | `arrow_needs_forgetting` |

## 1. What a clock counts

A 45° strut covers as much time as distance, as light does. Chain such struts together, and you can reach any event that a slower traveller could reach.

On one line, take R steps to the right and L steps to the left. A clock carried straight from start to finish shows

> τ = 2√(R·L)

(`there_and_back`). If all the steps go one way, the clock shows nothing. If they balance, it shows the full time R + L.

In any number of dimensions, with step lengths tᵢ and directions nᵢ:

> τ² = ½ Σ tᵢ tⱼ |nᵢ − nⱼ|²

(`time_is_turning`). Only pairs of steps in different directions count. **Time is light changing direction.** The same algebra gives the mass of a group of photons, so a box of light weighs something for the same reason that a clock ticks.

This is a way of counting. It doesn't say that particles really zigzag.

## 2. Slow clocks

- **Motion.** At speed v, in units of light speed, a clock shows √(1 − v²) of the time: `moving_clock_slow`. Lithium ions at a third of light speed agree to 2.3 parts in a billion ([Botermann et al. 2014](https://arxiv.org/abs/1409.7951)).
- **Detours.** Two legs of a trip never show more time than the direct path: `twins`.
- **Gravity.** Deeper in a well, each tick strut is shorter: `lower_clock_slow`. On Earth, one millimetre of height changes a clock by about 1.09 parts in 10¹⁹: `millimetre_of_time`. Clocks have measured a change consistent with this inside a sample one millimetre tall ([Bothwell et al. 2021](https://arxiv.org/abs/2109.12238)).

General relativity predicts the same, so these agree with QTS without singling it out.

## 3. Before, after and now

Observers who move differently disagree about what happens at the same time. They still agree on the order of some events, and those are exactly the pairs joined by 45° steps: `before_iff_light_steps`. For events too far apart for light, someone sees them at the same moment: `same_time_for_someone`.

So order is a fact about the struts. "Now" is a choice made by an observer.

A truss has dates at all exactly when it has no loops in time: `time_iff_acyclic` (§16). A program in the file checks any network for loops: `loopFree` (§64).

## 4. A beginning

A finite truss with no loops in time has a first event, with nothing before it: `first_moment`. It has a last one too: `last_moment`. An endless past would need infinitely many events.

This doesn't say that our universe is finite, or why it began.

## 5. The direction of time

- Waves run backwards as well as forwards. Turn one round, and it returns to its start exactly: `history_recovered` (§62).
- Heat doesn't. Entropy never falls, and a truss with uneven heat never comes back: `second_law`, `no_return` (§62).
- On finitely many states, everything comes round again **exactly when** the rule never merges two states into one: `returns_iff_remembers` (§94). So a lasting arrow needs lost information: `arrow_needs_forgetting`.

The full rule of waves forgets nothing. The arrow appears when we stop keeping track of the details, as we do with heat.

For time travel, and for minds and memory, see [time-travel.md](time-travel.md).

## What is still open

- **Why there is time at all.** The tick is put in. §94 doesn't derive it.
- **Why the universe began so orderly.** The arrow needs a low-entropy start, and nothing here explains one.
- **The hidden frame.** Equal ticks for the whole truss pick out a frame of rest, and nature shows none. The nodes can hide it, but the struts can't (§91, §92). This is the most serious objection to QTS.
- **Curved spacetime.** Gravity's effect on clocks is proved for weak gravity only.

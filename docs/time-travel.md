# Time travel, minds and memory in QTS

Each claim names the Lean theorem that proves it. Time travel is §95 (`QTSLib/QTS/Origins/TimeTravel.lean`). Minds are §96 (`QTSLib/QTS/Origins/Minds.lean`).

Two honest warnings first:

- Nothing here shows that time travel to the past is possible. It shows what it would demand.
- Nothing here explains consciousness. No one has proved what it is, and mathematics alone can't.

## To the future: yes

Pick any factor, say a thousand. There is a speed below light at which a traveller ages a thousand times less than the people at home: `future_is_open`. Only energy stands in the way.

## A message to the past

Suppose a signal could go faster than light for every observer alike. Send it to a friend who is moving away at speed v, and let them answer at once in the same way. With w the speed of the signal, in units of light speed, the answer arrives **before you ask** exactly when

> v > 2w / (1 + w²)

(`reply_before_question`). That is always below light speed, so some friend can always do it: `any_faster_than_light_breaks_time`. Physicists call this the tachyonic antitelephone.

**There is one way out.** If all observers share a single count of ticks, no signal can arrive before it was sent, however fast it is: `one_tick_count_no_loop`. A truss has such a count. That hidden frame is the strongest objection to QTS, and it is also what would keep faster-than-light signals safe.

## What a loop in time demands

Go once round the loop, and the world must come back as it was. A *history* is a state that the trip leaves unchanged.

| Question | Answer | Theorem |
|---|---|---|
| Can I undo my own past? | No history allows it | `grandfather` |
| Can I choose freely on a loop? | Only if there is just one option | `free_choice_needs_no_loop` |
| How many trips are paradoxes? | (n − 1)ⁿ of the nⁿ rules on n states, which tends to 37% | `count_paradoxes`, `share_of_paradoxes` |
| How many histories does a loop have? | **Exactly one on average**, with all rules counted equally | `one_history_on_average` |
| Is there a way out of every paradox? | Yes, if chances may replace certain facts | `chance_heals_loops` |

The last answer is [David Deutsch's](https://en.wikipedia.org/wiki/Quantum_mechanics_of_time_travel) idea of 1991, in its simplest form. Lloyd and colleagues tested a different quantum version on photons that act out a loop ([2010](https://arxiv.org/abs/1005.2219)). No real loop was made.

## What a loop forbids

- **Growth.** Anything that never falls along time can't change on a loop: `nothing_grows_on_a_loop`.
- **Memory.** Learn one new thing and never forget it, and you can't get back to before you knew it: `memory_breaks_loops`.
- **Clashing clocks.** Matter is a wave that beats. On a loop, each wave must come back in step: `loop_keeps_whole_beats`. Two kinds of matter at rest whose beats have an irrational ratio can't share any loop: `two_clocks_close_the_door`.

[Lorenzo Gavassino (2024)](https://arxiv.org/abs/2405.18640) had already shown that memory is wiped and energy levels become discrete on such a loop.

## A prediction: heavy clocks gain

On a truss, a particle at rest beats at 2·arcsin(M/2) per tick, where M is its mass in units set by the tick: `rest_beat`. In smooth time it would beat at M. So

- every clock runs a little fast: `clock_runs_fast`
- one particle of mass a + b beats faster than a and b added together: `heavy_clock_gains`.

Smooth time says they are equal, so this really does tell a truss apart. The gain is about M²/24 of the rate. For a caesium atom and a tick of the Planck time, M is about 10⁻¹⁷, which makes the gain about 4 × 10⁻³⁶. The best clocks reach about 10⁻¹⁹ to 10⁻²¹. So it can't be tested today unless the tick is much longer than the Planck time.

## Minds and memory

These hold for any mind that is made of parts, lives in time and remembers, whether it is a brain or a machine.

- **A moment has width.** News from both ends of a thing of size d can't meet sooner than d/2 later: `moment_has_width`. For a brain 15 cm across with nerve signals at 100 m/s, that is 0.75 milliseconds: `moment_of_a_brain`. Your "now" is a stretch of time.
- **Remembering costs forgetting.** A memory that can always take in something new must wipe what was there: `remembering_forgets`. Only a blank page remembers for free: `blank_page_remembers`.
- **Memory needs one-way time.** In a finite world, whatever can always remember makes some state that never comes back: `memory_makes_an_arrow`.
- **No mind holds itself.** Some pattern of its own answers is always missing from the picture: `no_complete_self_portrait`.
- **A forecast can be broken.** Tell someone with two options what they will choose, and they can do the other: `forecast_can_be_broken`. This is the grandfather paradox again: `forecast_is_a_loop`.

The cost of memory is due to Rolf Landauer (1961) and Charles Bennett, and the self-portrait to Georg Cantor.

## Still open

- Does any loop in time exist? QTS with one clock for the whole truss has none (§16). General relativity allows them on paper.
- Why does it feel like something to be someone? No theorem here touches that.

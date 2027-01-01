/-
  QTS · Minds and memory
  What any observer on a truss must be like: how wide a moment is, what remembering costs, and what no mind can know.
  Section §96 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.TimeTravel

open Real Filter Topology

namespace QTS

/-! ## §96 Minds and memory

**This section does not explain consciousness.** No theorem here says what it is like to be someone, or that a truss
can feel. That is not a statement about struts and numbers, and nobody has a proof. What can be proved is what *any*
mind must obey if it is made of parts, lives in time and remembers.

**A moment has width.** News from both ends of something of size d cannot meet sooner than d/2 later, and exactly
then only halfway (`moment_has_width`, `meeting_point`). So no mind with size has an instant "now": its present is a
stretch of time. For a brain 15 cm across and nerve signals at 100 m/s that is at least 0.75 milliseconds
(`moment_of_a_brain`).

**Remembering costs forgetting.** A memory that can always take in what it sees, whatever it held before, must merge
different pasts (`remembering_forgets`). So on a finite truss some state never comes back
(`memory_makes_an_arrow`): **whatever can always remember lives in a time that runs one way.** A perfect copy that
forgets nothing works only if the page was blank (`blank_page_remembers`).

**No mind holds itself.** A mind cannot carry inside it a picture of each of its own possible yes-or-no answers
(`no_complete_self_portrait`).

**No fortune teller for the contrary.** Someone told the forecast of their own choice can make it false, whatever it
was. That is possible for anyone with at least two options (`forecast_can_be_broken`), and it is the same theorem as
the grandfather paradox of §95: news from your own future is a loop in time (`forecast_is_a_loop`).

**What is known.** The cost of memory is due to Rolf Landauer (1961) and Charles Bennett. The self-portrait is Georg
Cantor's diagonal argument. The forecast argument is old in philosophy. What QTS adds is where they come from: the
same struts, ticks and loops as the rest of time.

**What is assumed.** Signals no faster than light (or than the nerves), finitely many states, and that a mind can be
described by states and a rule. Whether that is all there is to a mind is not assumed and not decided. -/

section Width
variable {E : Type*} [NormedAddCommGroup E]

/-- **A moment has width.** If news from two places reaches one point within a time T, at speed c, the places are at
    most 2cT apart. So parts a distance d apart share nothing sooner than d/(2c). -/
theorem moment_has_width (a b p : E) (c T : ℝ) (ha : ‖p - a‖ ≤ c * T) (hb : ‖p - b‖ ≤ c * T) :
    ‖a - b‖ ≤ 2 * (c * T) := by
  have : a - b = (p - b) - (p - a) := by abel
  rw [this]
  linarith [norm_sub_le (p - b) (p - a)]

/-- Halfway between, the two meet exactly that soon. -/
theorem meeting_point [NormedSpace ℝ E] (a b : E) :
    ‖midpoint ℝ a b - a‖ = ‖a - b‖ / 2 ∧ ‖midpoint ℝ a b - b‖ = ‖a - b‖ / 2 := by
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_midpoint_left, dist_midpoint_right]
  norm_num
  ring

/-- For a brain 15 cm across with signals at 100 m/s, the shortest shared moment is 0.75 milliseconds. -/
theorem moment_of_a_brain (T : ℝ) (h : (0.15 : ℝ) ≤ 2 * (100 * T)) : 0.00075 ≤ T := by linarith

end Width

section Memory
variable {X M : Type*}

/-- **Remembering costs forgetting.** A memory that always ends up holding what was seen, whatever it held before,
    sends two different pasts to the same present. -/
theorem remembering_forgets [Nonempty X] [Nontrivial M] (learn : X × M → X × M) (note : X → M)
    (h : ∀ x m, learn (x, m) = (x, note x)) : ¬ Function.Injective learn := by
  intro hi
  obtain ⟨m, m', hm⟩ := exists_pair_ne M
  obtain ⟨x⟩ := ‹Nonempty X›
  exact hm (Prod.ext_iff.mp (hi ((h x m).trans (h x m').symm))).2

/-- **Memory makes an arrow.** In a finite world with such a memory, some state never comes back. -/
theorem memory_makes_an_arrow [Finite X] [Finite M] [Nonempty X] [Nontrivial M] (learn : X × M → X × M)
    (note : X → M) (h : ∀ x m, learn (x, m) = (x, note x)) :
    ∃ s, ∀ n, 0 < n → learn^[n] s ≠ s := by
  by_contra hc
  push Not at hc
  exact remembering_forgets learn note h ((returns_iff_remembers learn).mp hc)

/-- **A blank page remembers for free.** Adding the note to what is there forgets nothing, and gives the note itself
    exactly when the page was blank. -/
theorem blank_page_remembers [AddGroup M] (note : X → M) :
    Function.Injective (fun s : X × M => (s.1, s.2 + note s.1)) ∧ ∀ x m, m + note x = note x ↔ m = 0 := by
  refine ⟨?_, fun x m => by simp⟩
  rintro ⟨x, m⟩ ⟨y, n⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simpa using h

end Memory

section Limits
variable {S : Type*}

/-- **No mind holds itself.** If every inner state is a picture of a pattern of yes-or-no answers to all inner states,
    some pattern is missing. -/
theorem no_complete_self_portrait (picture : S → S → Bool) : ∃ answer : S → Bool, ∀ s, picture s ≠ answer :=
  ⟨fun s => !picture s s, fun s h => by have := congrFun h s; simp at this⟩

/-- **A forecast can be broken.** Anyone with at least two options has a way of acting that makes every forecast
    told to them false. -/
theorem forecast_can_be_broken [Nontrivial S] : ∃ act : S → S, ∀ told, act told ≠ told := by
  choose act h using fun s : S => exists_ne s
  exact ⟨act, h⟩

/-- **A forecast is a loop in time.** Every way of acting leaves room for a true forecast, told in advance, exactly
    when there is only one option. This is `free_choice_needs_no_loop` of §95, read for news in place of travellers. -/
theorem forecast_is_a_loop [Nonempty S] :
    (∀ act : S → S, ∃ told, act told = told) ↔ Subsingleton S := free_choice_needs_no_loop

end Limits

end QTS

/-
  QTS · FadingStruts
  A rule that keeps Einstein's symmetry cannot have struts that fade.
  Section §92 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.HiddenSymmetry

open Real Filter Topology

namespace QTS

/-! ## §92 Fading struts do not help

§91 left a way out: keep the symmetry with infinitely many struts at each node, whose weights fade with
distance. This section closes it. If the weights of a rule can be added up at all, however slowly they fade,
and the rule looks the same after the boost, then every strut with an extent in time has weight zero
(`fading_rule_picks_a_frame`). So **a linear rule with fixed weights that keeps the symmetry has weights
whose sizes add up to infinity** (`symmetric_rule_diverges`).

The reason is simple. The boost carries each strut to infinitely many others, and all of them must have the
same weight. Weights that are equal infinitely often cannot fade.

**What is left.** The rule must give up one of three things: the symmetry, weights that can be added up, or
weights that are fixed in advance. Causal set theory meets the same
choice. Its wave rules with infinitely many neighbours fail for some basic fields, and Boguñá and Krioukov
(2025) propose a local rule instead, built from distances measured inside the set. Their sets are random, not
a regular truss. Whether such a rule can work for QTS is open. -/

/-- **Fading struts pick a frame too.** If the weights can be added up, and the rule is the same after the
    boost, no strut with an extent in time has any weight. -/
theorem fading_rule_picks_a_frame (w : Node → ℝ) (fades : Summable w)
    (same : ∀ v, w (boost v) = w v) (v : Node) (hv : v 0 ≠ 0) : w v = 0 := by
  by_contra h
  have far : ∀ᶠ u in cofinite, |w u| < |w v| :=
    (tendsto_order.1 (fades.tendsto_cofinite_zero.abs)).2 _ (by simpa using h)
  have few : {u | w u = w v}.Finite :=
    (Filter.eventually_cofinite.mp far).subset fun u (hu : w u = w v) => by simp [hu]
  refine hv (struts_pick_a_frame few.toFinset (fun u hu => ?_) v (by simp)).1
  have hu' : w u = w v := by simpa using hu
  simpa [same] using hu'

/-- **The price of the symmetry.** A rule that keeps it, and has any strut with an extent in time, has
    weights that cannot be added up. -/
theorem symmetric_rule_diverges (w : Node → ℝ) (same : ∀ v, w (boost v) = w v) (v : Node)
    (hv : v 0 ≠ 0) (h : w v ≠ 0) : ¬ Summable w :=
  fun fades => h (fading_rule_picks_a_frame w fades same v hv)

end QTS

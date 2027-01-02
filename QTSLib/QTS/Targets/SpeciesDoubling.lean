/-
  QTS · SpeciesDoubling
  Extra particle species on a cubic truss.
  Sections §74 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.OnePrinciple

open Real Filter Topology

namespace QTS

/-! ## §74 Do the extra species have to appear?

For matter built axis by axis, yes. Let the matter rule along one axis be a real function f of the
phase θ per strut. On a truss f repeats every 2π, and rules with a limited reach make it continuous.
An ordinary particle is a zero of f that is crossed upwards.

* f must then vanish again within the same period: a second particle appears (`second_species`).
* With three axes there are at least eight (`eight_species`).
* No such f satisfies the truss wave rule f² = 4sin²(θ/2) (`no_exact_match`). The half-step matter
  of §59 avoids this only because 2sin(θ/2) repeats every 4π, not 2π. It lives on a truss with twice
  as many nodes, and its extra copies come from there.

**Scope.** This covers rules of the form Σ γᵢ fᵢ(θᵢ). For rules that mix directions, §109 proves the
theorem of Nielsen and Ninomiya for two bands in three dimensions. Wilson's term (§19) is outside
it: it removes the copies by giving up the symmetry that keeps the particle massless. -/

section SpeciesDoubling

theorem second_species (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (cont : Continuous f)
    (per : Function.Periodic f (2 * π)) (zero : f 0 = 0) (up : HasDerivAt f c 0) :
    ∃ θ ∈ Set.Ioo 0 (2 * π), f θ = 0 := by
  have sl := hasDerivAt_iff_tendsto_slope.mp up
  have ev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < slope f 0 x := sl.eventually (lt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev
  obtain ⟨δ, δ0, hδ⟩ := ev
  set e := min (δ / 2) 1 with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 := min_le_right _ _
  have eδ : e < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have pos : 0 < f e := by
    have := hδ (y := e) (by simpa [abs_of_pos e0] using eδ) (by simpa using e0.ne')
    rw [slope_def_field, zero, sub_zero, sub_zero] at this
    exact (div_pos_iff_of_pos_right e0).mp this
  have neg : f (2 * π - e) < 0 := by
    have := hδ (y := -e) (by simpa [abs_of_pos e0] using eδ) (by simpa using e0.ne')
    rw [slope_def_field, zero, sub_zero, sub_zero] at this
    have p : f (2 * π - e) = f (-e) := by rw [← per (-e)]; congr 1; ring
    rw [p]
    rcases div_pos_iff.mp this with h | h
    · linarith [h.2]
    · exact h.1
  have pi3 := Real.pi_gt_three
  obtain ⟨θ, hθ, h0⟩ := intermediate_value_Ioo' (by linarith : e ≤ 2 * π - e) cont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f (2 * π - e)) (f e) from ⟨neg, pos⟩)
  exact ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, h0⟩

/-- Three axes: at least eight distinct zeros in one period. -/
theorem eight_species (f : Fin 3 → ℝ → ℝ) (c : Fin 3 → ℝ) (hc : ∀ i, 0 < c i)
    (cont : ∀ i, Continuous (f i)) (per : ∀ i, Function.Periodic (f i) (2 * π))
    (zero : ∀ i, f i 0 = 0) (up : ∀ i, HasDerivAt (f i) (c i) 0) :
    ∃ Z : (Fin 3 → Bool) → Fin 3 → ℝ, Function.Injective Z ∧
      ∀ b i, Z b i ∈ Set.Ico 0 (2 * π) ∧ f i (Z b i) = 0 := by
  choose θ hθ h0 using fun i => second_species (f i) (c i) (hc i) (cont i) (per i) (zero i) (up i)
  refine ⟨fun b i => if b i then θ i else 0, fun b b' h => ?_, fun b i => ?_⟩
  · funext i
    have hi := congrFun h i
    have := (hθ i).1.ne'
    cases h1 : b i <;> cases h2 : b' i <;> simp_all
  · have := Real.pi_pos
    by_cases h : b i
    · simpa [h] using ⟨⟨(hθ i).1.le, (hθ i).2⟩, h0 i⟩
    · simp [h, zero i, this]

/-- No rule that repeats every 2π matches the truss wave rule exactly. -/
theorem no_exact_match : ¬ ∃ (f : ℝ → ℝ) (c : ℝ), 0 < c ∧ Continuous f ∧
    Function.Periodic f (2 * π) ∧ HasDerivAt f c 0 ∧
      ∀ θ, f θ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
  rintro ⟨f, c, hc, cont, per, up, h⟩
  have z : f 0 = 0 := by simpa using h 0
  obtain ⟨θ, hθ, h0⟩ := second_species f c hc cont per z up
  have s : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have := h θ
  rw [h0] at this
  have : 0 < (2 * Real.sin (θ / 2)) ^ 2 := by positivity
  simp_all

end SpeciesDoubling

end QTS

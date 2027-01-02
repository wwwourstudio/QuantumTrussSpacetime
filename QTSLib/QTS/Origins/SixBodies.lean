/-
  QTS · Six bodies pulling on each other
  What can be said exactly when many bodies pull on each other, tick by tick.
  Section §113 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.HandsCancel

open Real

namespace QTS

/-! ## §113 Six bodies pulling on each other

Two bodies have a formula. For three or more, no general formula in terms of a fixed set of simple functions is known, and
Poincaré showed why the usual road to one is closed. Six bodies are harder still. In QTS time goes in ticks, so the question is
what each tick does.

* **One future.** From any start, for any number of bodies, there is exactly one path, and a computer finds it tick by tick:
  `one_future`.
* **Momentum is kept exactly** at every tick, for any masses: `momentum_kept`.
* **One exact answer.** Six equal bodies in a hexagon pull each one straight to the middle, `hexagon_pull`, and can turn for ever
  like a wheel, `hexagon_turns`, if the ticks are short enough, `hexagon_can_turn`.

What is assumed. Newton's pull (§9b gives its 1/r² from the truss), all bodies in one plane, a constant tick, and the pull taken
at the middle of each step. Where two bodies meet, the pull is set to zero, which is not physics.

What is not shown. This is not a general formula. The turning hexagon is exact but, in a numerical run, not stable: the smallest
nudge grows until the six fly out of step. Nothing here needs space to be a truss: only time in ticks. -/

namespace SixBodies

/-- The pull on body i from all the others, by Newton's law: each pulls along the line between them, as 1/distance². -/
noncomputable def pull {ι : Type*} [Fintype ι] (G : ℝ) (m : ι → ℝ) (q : ι → ℂ) (i : ι) : ℂ :=
  ∑ j, ((G * m j / ‖q j - q i‖ ^ 3 : ℝ) : ℂ) * (q j - q i)

/-- Bodies that move in ticks of length τ: each tick changes the last step by the pull. -/
def Moves {ι : Type*} [Fintype ι] (G τ : ℝ) (m : ι → ℝ) (q : ℕ → ι → ℂ) : Prop :=
  ∀ n i, q (n + 2) i = 2 * q (n + 1) i - q n i + (τ ^ 2 : ℝ) * pull G m (q (n + 1)) i

/-- All the pulls together cancel. -/
theorem pulls_cancel {ι : Type*} [Fintype ι] (G : ℝ) (m : ι → ℝ) (q : ι → ℂ) :
    ∑ i, (m i : ℂ) * pull G m q i = 0 := by
  have e : ∑ i, (m i : ℂ) * pull G m q i = -∑ i, (m i : ℂ) * pull G m q i := by
    simp only [pull, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sub_rev (q i) (q j)]; push_cast; ring
  exact self_eq_neg.mp e

/-- **Momentum is kept exactly**, at every tick, for any number of bodies. -/
theorem momentum_kept {ι : Type*} [Fintype ι] (G τ : ℝ) (m : ι → ℝ) (q : ℕ → ι → ℂ) (h : Moves G τ m q) (n : ℕ) :
    ∑ i, (m i : ℂ) * (q (n + 1) i - q n i) = ∑ i, (m i : ℂ) * (q 1 i - q 0 i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have c := pulls_cancel G m (q (n + 1))
    rw [← ih, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    calc _ = (τ ^ 2 : ℝ) * ∑ i, (m i : ℂ) * pull G m (q (n + 1)) i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [h n i]; ring
      _ = 0 := by rw [c, mul_zero]

/-- **Every start has exactly one future**, and a computer can find it tick by tick. There is no general formula, and none
    is needed to go on. -/
theorem one_future {ι : Type*} [Fintype ι] (G τ : ℝ) (m : ι → ℝ) (a b : ι → ℂ) :
    ∃! q : ℕ → ι → ℂ, Moves G τ m q ∧ q 0 = a ∧ q 1 = b := by
  let next : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ) := fun s =>
    (s.2, fun i => 2 * s.2 i - s.1 i + (τ ^ 2 : ℝ) * pull G m s.2 i)
  have st : ∀ n, (next^[n + 1] (a, b)).1 = (next^[n] (a, b)).2 := fun n => by rw [Function.iterate_succ_apply']
  refine ⟨fun n => (next^[n] (a, b)).1, ⟨fun n i => ?_, rfl, rfl⟩, fun p ⟨hp, p0, p1⟩ => ?_⟩
  · simp only [st]; rw [Function.iterate_succ_apply']
  · have all : ∀ n, (p n, p (n + 1)) = next^[n] (a, b) := fun n => by
      induction n with
      | zero => simp [p0, p1]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← ih]
        exact Prod.ext rfl (funext fun i => hp n i)
    funext n; rw [← all n]

/-- Turn all the bodies together, and the pulls turn with them. -/
theorem pull_turns {ι : Type*} [Fintype ι] (G : ℝ) (m : ι → ℝ) (q : ι → ℂ) (u : ℂ) (hu : ‖u‖ = 1) (i : ι) :
    pull G m (fun j => u * q j) i = u * pull G m q i := by
  simp only [pull, Finset.mul_sum, ← mul_sub, norm_mul, hu, one_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The corners of a hexagon with sides of length 1. -/
noncomputable def corner (k : Fin 6) : ℂ :=
  ⟨![1, 1 / 2, -1 / 2, -1, -1 / 2, 1 / 2] k, ![0, 1 / 2, 1 / 2, 0, -1 / 2, -1 / 2] k * √3⟩

/-- How far apart two corners are: 1, √3 or 2. -/
theorem corner_far (i j : Fin 6) : ‖corner j - corner i‖ = ![0, 1, √3, 2, √3, 1] (j - i) := by
  have s : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have p : (0 : ℝ) ≤ ![0, 1, √3, 2, √3, 1] (j - i) := by
    generalize j - i = k; fin_cases k <;> simp
  rw [← sq_eq_sq₀ (norm_nonneg _) p, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  fin_cases i <;> fin_cases j <;> simp [corner] <;> ring_nf <;> norm_num [s]

/-- How strongly a hexagon of six equal bodies pulls each corner inward. -/
noncomputable def grip : ℝ := 5 / 4 + 1 / √3

/-- **Six equal bodies in a hexagon pull each one straight to the middle**, all equally hard. -/
theorem hexagon_pull (G M R : ℝ) (hR : 0 < R) (i : Fin 6) :
    pull G (fun _ => M) (fun j => R * corner j) i = -((G * M * grip / R ^ 3 : ℝ) : ℂ) * (R * corner i) := by
  have s : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 : √3 ≠ 0 := by positivity
  have c1 : (√3)⁻¹ = √3 / 3 := by field_simp; nlinarith [s]
  have base : ∑ j, (((‖corner j - corner i‖ ^ 3)⁻¹ : ℝ) : ℂ) * (corner j - corner i) = -(grip : ℂ) * corner i := by
    simp only [corner_far, grip, one_div, c1]
    have c3' : ((√3 : ℂ) ^ 3) = ((3 * √3 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]; congr 1; rw [pow_succ, s]
    apply Complex.ext
    · fin_cases i <;> simp [Fin.sum_univ_six, corner, c3'] <;> ring_nf <;> norm_num [s] <;> ring_nf
    · fin_cases i <;> simp [Fin.sum_univ_six, corner, c3'] <;> ring_nf <;> norm_num [s] <;> ring_nf
  calc _ = ((G * M / R ^ 3 : ℝ) : ℂ) * R * ∑ j, (((‖corner j - corner i‖ ^ 3)⁻¹ : ℝ) : ℂ) * (corner j - corner i) := by
          rw [pull, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow, div_mul_eq_div_div,
            div_eq_mul_inv (G * M / R ^ 3)]
          push_cast; ring
    _ = _ := by rw [base]; push_cast; ring

/-- **An exact answer to one six-body problem.** Six equal bodies in a hexagon turn for ever like a wheel, the same at every
    tick, if each tick turns them by θ with 2 − 2 cos θ = τ² · G M · grip / R³. -/
theorem hexagon_turns (G M R τ θ : ℝ) (hR : 0 < R) (rate : 2 - 2 * cos θ = τ ^ 2 * (G * M * grip / R ^ 3)) :
    Moves G τ (fun _ : Fin 6 => M) fun n j => Complex.exp (θ * Complex.I) ^ n * (R * corner j) := by
  intro n i
  have u : ‖Complex.exp (θ * Complex.I) ^ (n + 1)‖ = 1 := by rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  simp only
  rw [pull_turns _ _ _ _ u, hexagon_pull G M R hR]
  have w : Complex.exp (θ * Complex.I) ^ 2 + 1 = 2 * cos θ * Complex.exp (θ * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  have r : ((τ ^ 2 : ℝ) : ℂ) * ((G * M * grip / R ^ 3 : ℝ) : ℂ) = 2 - 2 * (cos θ : ℂ) := by
    rw [← Complex.ofReal_mul, ← rate]; push_cast; ring
  linear_combination (Complex.exp (θ * Complex.I) ^ n * (R * corner i)) * w
    + (Complex.exp (θ * Complex.I) ^ (n + 1) * (R * corner i)) * r

/-- Such a turn exists whenever the ticks are short enough. -/
theorem hexagon_can_turn (G M R τ : ℝ) (hG : 0 ≤ G) (hM : 0 ≤ M) (hR : 0 < R)
    (short : τ ^ 2 * (G * M * grip / R ^ 3) ≤ 4) :
    ∃ θ, 2 - 2 * cos θ = τ ^ 2 * (G * M * grip / R ^ 3) := by
  have g : 0 ≤ grip := by unfold grip; positivity
  have p : 0 ≤ τ ^ 2 * (G * M * grip / R ^ 3) := by positivity
  refine ⟨arccos (1 - τ ^ 2 * (G * M * grip / R ^ 3) / 2), ?_⟩
  rw [cos_arccos (by linarith) (by linarith)]; ring

end SixBodies

end QTS

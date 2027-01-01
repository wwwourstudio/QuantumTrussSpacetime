/-
  QTS · ShortRange
  A leaking truss carries short-range forces; a solver with a proved error bound.
  Sections §63 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.ArrowOfTime

open Real Filter Topology

namespace QTS

/-! ## §63 Short-range forces, and a solver that knows its error

Gravity on the truss reaches any distance (§40), because flux that enters a node must leave it. Let
each node instead lose flux at a rate m times its potential:

  Σ_y w x y (φ x − φ y) + m φ x = b x.

* The field then falls by at least the factor q = W/(W + m) with every strut crossed, W being the
  largest total weight at a node. So it dies exponentially, whatever the truss's shape
  (`short_range`).
* On a chain it is exactly e^(−κj), with m = 2 cosh κ − 2 (`yukawa_chain`). This is the lattice form
  of Yukawa's force, of range 1/κ struts.
* The same leak gives waves a lowest frequency (`rest_frequency`), which is a rest mass: ħω₀ = Mc².
  For ranges much longer than a strut, range and mass are then tied by the standard relation
  range = ħ/(Mc), used here and not proved. For the charged pion that is 1.41 × 10⁻¹⁵ m
  (`pion_range`), about the distance between neighbours in an atomic nucleus.

**What is assumed.** The leak is an input. The truss does not say which fields leak or how much, and
the pion's mass is measured, not derived.

**The solver.** Setting every node to the average its neighbours and load ask for, again and again,
converges to the field from any start, and n rounds leave at most qⁿ of the starting error
(`relax_error`). -/

section Leak
variable {V : Type*} [Fintype V]

/-- One round of the solver: every node balances its neighbours, its load b and its leak m. -/
def relax {R : Type*} [Field R] (w : V → V → R) (m : R) (b φ : V → R) (x : V) : R :=
  (b x + ∑ y, w x y * φ y) / (m + ∑ y, w x y)

/-- The states the solver leaves alone are exactly the fields of the leaking truss. -/
theorem relax_fixed_iff (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (m : ℝ) (hm : 0 < m)
    (b φ : V → ℝ) :
    relax w m b φ = φ ↔ ∀ x, ∑ y, w x y * (φ x - φ y) + m * φ x = b x := by
  rw [funext_iff]
  refine forall_congr' fun x => ?_
  have hd : 0 < m + ∑ y, w x y := add_pos_of_pos_of_nonneg hm (Finset.sum_nonneg fun y _ => hw x y)
  unfold relax
  rw [div_eq_iff hd.ne']
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  constructor <;> intro h <;> linarith

theorem leak_ratio (W m s : ℝ) (hm : 0 < m) (hs : 0 ≤ s) (h : s ≤ W) :
    s / (m + s) ≤ W / (W + m) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- One round shrinks the largest difference between two states by q = W/(W + m). -/
theorem relax_contracts (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (m W : ℝ) (hm : 0 < m)
    (hW : ∀ x, ∑ y, w x y ≤ W) (b φ ψ : V → ℝ) (D : ℝ) (hD : ∀ y, |φ y - ψ y| ≤ D) (x : V) :
    |relax w m b φ x - relax w m b ψ x| ≤ W / (W + m) * D := by
  have hs : 0 ≤ ∑ y, w x y := Finset.sum_nonneg fun y _ => hw x y
  have hd : 0 < m + ∑ y, w x y := by linarith
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD x)
  have e : relax w m b φ x - relax w m b ψ x
      = (∑ y, w x y * (φ y - ψ y)) / (m + ∑ y, w x y) := by
    unfold relax
    rw [← sub_div]; congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [e, abs_div, abs_of_pos hd]
  calc |∑ y, w x y * (φ y - ψ y)| / (m + ∑ y, w x y)
      ≤ (∑ y, w x y) * D / (m + ∑ y, w x y) := by
        refine div_le_div_of_nonneg_right ?_ hd.le
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw x y)]
        exact mul_le_mul_of_nonneg_left (hD y) (hw x y)
    _ = (∑ y, w x y) / (m + ∑ y, w x y) * D := by ring
    _ ≤ W / (W + m) * D := mul_le_mul_of_nonneg_right (leak_ratio W m _ hm hs (hW x)) hD0

/-- Error bound: after n rounds from any start ψ, at most qⁿ of the starting error is left. -/
theorem relax_error (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (m W : ℝ) (hm : 0 < m)
    (hW : ∀ x, ∑ y, w x y ≤ W) (b φ ψ : V → ℝ) (hφ : relax w m b φ = φ) (D : ℝ)
    (hD : ∀ y, |ψ y - φ y| ≤ D) (n : ℕ) (x : V) :
    |(relax w m b)^[n] ψ x - φ x| ≤ (W / (W + m)) ^ n * D := by
  induction n generalizing x with
  | zero => simpa using hD x
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have h := relax_contracts w hw m W hm hW b _ φ _ ih x
    rw [hφ] at h
    rw [mul_assoc]; exact h

/-- Short range. Where no load lies within n struts, the field is at most qⁿ⁺¹ of its largest
    value. -/
theorem short_range (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (m W : ℝ) (hm : 0 < m)
    (hW : ∀ x, ∑ y, w x y ≤ W) (b φ : V → ℝ) (hφ : relax w m b φ = φ) (B : ℝ)
    (hB : ∀ y, |φ y| ≤ B) (n : ℕ) (x : V)
    (hb : ∀ y, Within (fun x y => w x y ≠ 0) n x y → b y = 0) :
    |φ x| ≤ (W / (W + m)) ^ (n + 1) * B := by
  have step : ∀ (x : V) (D : ℝ), 0 ≤ D → b x = 0 → (∀ y, w x y ≠ 0 → |φ y| ≤ D) →
      |φ x| ≤ W / (W + m) * D := by
    intro x D hD hbx hy
    have hs : 0 ≤ ∑ y, w x y := Finset.sum_nonneg fun y _ => hw x y
    have hd : 0 < m + ∑ y, w x y := by linarith
    have e : φ x = (∑ y, w x y * φ y) / (m + ∑ y, w x y) := by
      have := congrFun hφ x
      unfold relax at this
      rw [hbx, zero_add] at this
      exact this.symm
    rw [e, abs_div, abs_of_pos hd]
    calc |∑ y, w x y * φ y| / (m + ∑ y, w x y)
        ≤ (∑ y, w x y) * D / (m + ∑ y, w x y) := by
          refine div_le_div_of_nonneg_right ?_ hd.le
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (hw x y)]
          by_cases h : w x y = 0
          · rw [h, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hy y h) (hw x y)
      _ = (∑ y, w x y) / (m + ∑ y, w x y) * D := by ring
      _ ≤ W / (W + m) * D := mul_le_mul_of_nonneg_right (leak_ratio W m _ hm hs (hW x)) hD
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun y _ => hw x y).trans (hW x)
  have hq : 0 ≤ W / (W + m) := by positivity
  induction n generalizing x with
  | zero =>
    rw [zero_add, pow_one]
    exact step x B hB0 (hb x rfl) fun y _ => hB y
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact step x _ (by positivity) (hb x (Within.self _ _ x)) fun y hy =>
      ih y fun z hz => hb z (Or.inr ⟨y, hy, hz⟩)

end Leak

section Yukawa

/-- On a chain the leaking field is exactly exponential, away from the load. -/
theorem yukawa_chain (κ m j : ℝ) (hm : m = 2 * Real.cosh κ - 2) :
    Real.exp (-κ * (j + 1)) + Real.exp (-κ * (j - 1)) - 2 * Real.exp (-κ * j)
      = m * Real.exp (-κ * j) := by
  rw [hm, Real.cosh_eq, show -κ * (j + 1) = -κ * j + -κ by ring,
    show -κ * (j - 1) = -κ * j + κ by ring, Real.exp_add, Real.exp_add]
  ring

/-- With a leak, every wave has at least the rest frequency: ω² = ω₀² + 4s sin²(ka/2) ≥ ω₀², with
    equality only for the uniform wave (0 ≤ ka ≤ π). -/
theorem rest_frequency (ω ω₀ s k a : ℝ) (hs : 0 < s) (h0 : 0 ≤ k * a) (h1 : k * a ≤ π)
    (h : ω ^ 2 = ω₀ ^ 2 + 4 * s * Real.sin (k * a / 2) ^ 2) :
    ω₀ ^ 2 ≤ ω ^ 2 ∧ (ω ^ 2 = ω₀ ^ 2 ↔ k * a = 0) := by
  refine ⟨by rw [h]; nlinarith [sq_nonneg (Real.sin (k * a / 2))], fun he => ?_, fun he => ?_⟩
  · by_contra hn
    have hp : 0 < k * a := lt_of_le_of_ne h0 (Ne.symm hn)
    have : 0 < Real.sin (k * a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [Real.pi_pos])
    have : 0 < 4 * s * Real.sin (k * a / 2) ^ 2 := by positivity
    linarith
  · rw [h, he]; simp

/-- Range ħ/(Mc) of a force carried by the charged pion, Mc² = 139.570 MeV. -/
theorem pion_range (M : ℝ) (hM : M * SI.c ^ 2 = 139.570e6 * 1.602176634e-19) :
    1.41e-15 < SI.ħ / (M * SI.c) ∧ SI.ħ / (M * SI.c) < 1.42e-15 := by
  have hc : SI.c ≠ 0 := by norm_num [SI]
  have e : M * SI.c = 139.570e6 * 1.602176634e-19 / SI.c := by
    rw [eq_div_iff hc, ← hM]; ring
  rw [e]
  constructor
  · norm_num [SI]
  · norm_num [SI]

end Yukawa

/-! **Runs.** A unit load at node 0 of a ring of 12, struts of weight 1 and leak 1, so q = 2/3. -/

/-- The solver after n rounds from zero. -/
def leakyRing (N : ℕ) (m : ℚ) (n : ℕ) : List ℚ :=
  (runArr (relax (ringStruts N 1) m fun i => if i.val = 0 then 1 else 0) n
    (Vector.replicate N 0)).toList

-- A node n struts away is untouched until round n + 1 (§61).
#guard leakyRing 12 1 3 = [11 / 27, 1 / 9, 1 / 27, 0, 0, 0, 0, 0, 0, 0, 1 / 27, 1 / 9]
-- After 40 rounds, two more change no node by as much as one part in a million.
#guard ((leakyRing 12 1 40).zip (leakyRing 12 1 42)).all fun p => |p.1 - p.2| < 1 / 10 ^ 6

end QTS

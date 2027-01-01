/-
  QTS · OnePrinciple
  The wave rule, Poisson's law and the leaking field from one strut energy.
  Sections §67 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.TicksAndCosmicRays

open Real Filter Topology

namespace QTS

/-! ## §67 One principle behind the field rules

Earlier sections assumed separately the wave rule (§3, §61), Poisson's law (§9b) and the leaking
field (§63). Here all three follow from one statement about energy. Let each strut store energy
½w(φ y − φ x)², each node store ½mφ², and a load b couple as bφ.

* **Fields at rest.** A field has least energy iff Lφ = mφ + b (`least_energy_iff`). With m = 0 and
  b = 4πGρ this is Poisson's law (`poisson_from_energy`), so Gauss's law follows from energy alone
  (`gauss_from_energy`). With m > 0 it is the leaking field of §63.
* **Fields in motion.** Give each node unit inertia and let time tick. The action is stationary iff
  the next state is the one the wave rule gives (`stationary_iff_tick`).

**What is still assumed.** That struts store energy quadratically, that nature makes the action
stationary, and that mass loads the truss with strength 4πG. Newton's constant and the masses are
measured. Three assumptions have become one; none of this shows that space is a truss. -/

section Principle
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Energy of a field: struts, leak and load. -/
noncomputable def fieldEnergy (w : V → V → ℝ) (m : ℝ) (b φ : V → ℝ) : ℝ :=
  strutEnergy w φ / 2 + m / 2 * ∑ x, φ x ^ 2 + ∑ x, b x * φ x

omit [DecidableEq V] in
theorem lap_add_smul (w : V → V → ℝ) (φ η : V → ℝ) (t : ℝ) (x : V) :
    lap w (fun y => φ y + t * η y) x = lap w φ x + t * lap w η x := by
  unfold lap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
theorem lap_selfadjoint (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (φ η : V → ℝ) :
    ∑ x, φ x * lap w η x = ∑ x, η x * lap w φ x := by
  have e : ∀ f g : V → ℝ, ∑ x, f x * lap w g x
      = ∑ x, ∑ y, w x y * (f x * g y) - ∑ x, ∑ y, w x y * (f x * g x) := fun f g => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold lap
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, e]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs y x]; ring
  · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
/-- Energy of a displaced field: exact to second order. -/
theorem fieldEnergy_shift (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (m : ℝ) (b φ η : V → ℝ)
    (t : ℝ) : fieldEnergy w m b (fun x => φ x + t * η x) = fieldEnergy w m b φ
      + t * ∑ x, η x * (m * φ x + b x - lap w φ x)
      + t ^ 2 * (strutEnergy w η / 2 + m / 2 * ∑ x, η x ^ 2) := by
  have E : ∀ f : V → ℝ, strutEnergy w f = -∑ x, f x * lap w f x := fun f => by
    rw [sum_mul_lap w hs f]; ring
  have sa := lap_selfadjoint w hs φ η
  unfold fieldEnergy
  rw [E, E, E]
  simp only [lap_add_smul, mul_add, add_mul, add_sq, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have a1 : ∑ x, φ x * (t * lap w η x) = t * ∑ x, η x * lap w φ x := by
    rw [← sa, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a2 : ∑ x, t * η x * lap w φ x = t * ∑ x, η x * lap w φ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a3 : ∑ x, t * η x * (t * lap w η x) = t ^ 2 * ∑ x, η x * lap w η x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a4 : ∑ x, 2 * φ x * (t * η x) = 2 * t * ∑ x, η x * φ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a5 : ∑ x, (t * η x) ^ 2 = t ^ 2 * ∑ x, η x ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a6 : ∑ x, b x * (t * η x) = t * ∑ x, η x * b x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have a7 : ∑ x, η x * (m * φ x) = m * ∑ x, η x * φ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [a1, a2, a3, a4, a5, a6, a7]; ring

/-- A linear term that vanishes against every push vanishes at every node. -/
theorem vanishes_of_pushes (r : V → ℝ) (h : ∀ η : V → ℝ, ∑ x, η x * r x = 0) (x : V) :
    r x = 0 := by
  simpa using h fun y => if y = x then 1 else 0

/-- Least energy is the field equation: no more and no less. -/
theorem least_energy_iff (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (m : ℝ) (hm : 0 ≤ m) (b φ : V → ℝ) :
    (∀ ψ, fieldEnergy w m b φ ≤ fieldEnergy w m b ψ) ↔ ∀ x, lap w φ x = m * φ x + b x := by
  have Q : ∀ η : V → ℝ, 0 ≤ strutEnergy w η / 2 + m / 2 * ∑ x, η x ^ 2 := fun η => by
    have := strutEnergy_nonneg w hw η
    have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg (η x)
    positivity
  constructor
  · intro h x
    have : m * φ x + b x - lap w φ x = 0 := by
      refine vanishes_of_pushes (fun x => m * φ x + b x - lap w φ x) (fun η => ?_) x
      set g := ∑ x, η x * (m * φ x + b x - lap w φ x) with hg
      set q := strutEnergy w η / 2 + m / 2 * ∑ x, η x ^ 2 with hq
      have ht : ∀ t : ℝ, 0 ≤ t * g + t ^ 2 * q := fun t => by
        have := h fun x => φ x + t * η x
        rw [fieldEnergy_shift w hs m b φ η t, ← hg, ← hq] at this; linarith
      have hq0 : 0 ≤ q := Q η
      have h1 := ht (-g / (q + 1))
      have hp : 0 < q + 1 := by linarith
      have e : -g / (q + 1) * g + (-g / (q + 1)) ^ 2 * q = -(g ^ 2 / (q + 1) ^ 2) := by
        field_simp; ring
      rw [e] at h1
      have h2 : g ^ 2 / (q + 1) ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
      rcases div_eq_zero_iff.mp h2 with h3 | h3
      · exact pow_eq_zero_iff two_ne_zero |>.mp h3
      · exact absurd h3 (by positivity)
    linarith
  · intro h ψ
    have e : ψ = fun x => φ x + 1 * (ψ x - φ x) := by funext x; ring
    rw [e, fieldEnergy_shift w hs m b φ _ 1]
    have z : ∑ x, (ψ x - φ x) * (m * φ x + b x - lap w φ x) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [h x]; ring
    rw [z]
    have := Q fun x => ψ x - φ x
    linarith

/-- Poisson's law is least energy. -/
theorem poisson_from_energy (G : ℝ) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, 0 ≤ w x y) (φ ρ : V → ℝ) :
    (∀ ψ, fieldEnergy w 0 (fun x => 4 * π * G * ρ x) φ
        ≤ fieldEnergy w 0 (fun x => 4 * π * G * ρ x) ψ) ↔
      ∀ x, lap w φ x = 4 * π * G * ρ x := by
  rw [least_energy_iff w hs hw 0 le_rfl]
  simp

/-- Gauss's law with Poisson's law no longer assumed. -/
theorem gauss_from_energy (G : ℝ) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, 0 ≤ w x y) (φ ρ : V → ℝ)
    (least : ∀ ψ, fieldEnergy w 0 (fun x => 4 * π * G * ρ x) φ
      ≤ fieldEnergy w 0 (fun x => 4 * π * G * ρ x) ψ) (A : Finset V) :
    boundaryFlux w φ A = 4 * π * G * ∑ x ∈ A, ρ x :=
  gauss_law G w hs φ ρ ((poisson_from_energy G w hs hw φ ρ).mp least) A

/-- The part of the action that involves the present state q, between previous state p and next
    state r: kinetic energy of both ticks less the field energy. -/
noncomputable def tickAction (w : V → V → ℝ) (m : ℝ) (b p r q : V → ℝ) : ℝ :=
  (∑ x, (q x - p x) ^ 2) / 2 + (∑ x, (r x - q x) ^ 2) / 2 - fieldEnergy w m b q

/-- The action is stationary exactly when the next state obeys the wave rule, with leak m and load
    b. For m = 0 and b = 0 this is `waveTick`. -/
theorem stationary_iff_tick (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (m : ℝ)
    (b p q r : V → ℝ) :
    (∀ η : V → ℝ, HasDerivAt (fun t : ℝ => tickAction w m b p r fun x => q x + t * η x) 0 0) ↔
      ∀ x, r x = 2 * q x - p x + lap w q x - m * q x - b x := by
  have shift : ∀ (η : V → ℝ) (t : ℝ), tickAction w m b p r (fun x => q x + t * η x)
      = tickAction w m b p r q
        + t * ∑ x, η x * (2 * q x - p x + lap w q x - m * q x - b x - r x)
        + t ^ 2 * (∑ x, η x ^ 2 - (strutEnergy w η / 2 + m / 2 * ∑ x, η x ^ 2)) := by
    intro η t
    unfold tickAction
    rw [fieldEnergy_shift w hs]
    have k1 : ∑ x, (q x + t * η x - p x) ^ 2 = ∑ x, (q x - p x) ^ 2
        + 2 * t * ∑ x, η x * (q x - p x) + t ^ 2 * ∑ x, η x ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have k2 : ∑ x, (r x - (q x + t * η x)) ^ 2 = ∑ x, (r x - q x) ^ 2
        - 2 * t * ∑ x, η x * (r x - q x) + t ^ 2 * ∑ x, η x ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have k3 : ∑ x, η x * (2 * q x - p x + lap w q x - m * q x - b x - r x)
        = ∑ x, η x * (q x - p x) - ∑ x, η x * (r x - q x)
          - ∑ x, η x * (m * q x + b x - lap w q x) := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [k1, k2, k3]; ring
  have der : ∀ η : V → ℝ, HasDerivAt
      (fun t : ℝ => tickAction w m b p r fun x => q x + t * η x)
      (∑ x, η x * (2 * q x - p x + lap w q x - m * q x - b x - r x)) 0 := by
    intro η
    simp only [shift η]
    refine ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).congr_deriv ?_
    simp
  constructor
  · intro h x
    have := vanishes_of_pushes (fun x => 2 * q x - p x + lap w q x - m * q x - b x - r x)
      (fun η => (der η).unique (h η)) x
    linarith
  · intro h η
    have z : ∑ x, η x * (2 * q x - p x + lap w q x - m * q x - b x - r x) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [h x]; ring
    have := der η
    rwa [z] at this

end Principle

end QTS

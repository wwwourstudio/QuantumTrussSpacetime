/-
  QTS · BellTest
  A classical truss with local rules cannot explain entanglement.
  Sections §72 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.OnePrinciple

open Real Filter Topology

namespace QTS

/-! ## §72 Can a classical truss explain entanglement?

No. Take any truss whose nodes hold ordinary, definite states and change by a local rule. Alice sets
a switch at node u and reads node x; Bob sets v and reads y. If Bob's switch is more than n links
from Alice's reading and Alice's from Bob's, then after n ticks the Bell–CHSH number is at most 2
(`classical_truss_bell`). Quantum theory reaches 2√2 (`chsh_quantum`, §53), and experiments with
distant detectors exceed 2.

So at least one assumption fails (`bell_escape`). Either a short path of links joins each side's
switch to the other's reading, or nodes do not hold definite states: the truss is quantum, as in §25
and §44. QTS takes the second way. The first is the literal reading of "entangled struts are
bridges", but a usable link would also let Alice signal to Bob, which quantum theory forbids.

Also assumed: the switch settings are independent of the truss's starting state. -/

section BellTest
variable {V α Λ : Type*} [DecidableEq V] [Fintype Λ]

/-- Reading x after n ticks, when switches u and v were set to a and b. -/
def reading (F : (V → α) → V → α) (n : ℕ) (s : V → α) (u v x : V) (a b : α) : α :=
  F^[n] (Function.update (Function.update s u a) v b) x

/-- A switch more than n links away cannot affect the reading. -/
theorem far_switch (link : V → V → Prop) (F : (V → α) → V → α) (hF : IsLocal link F) (n : ℕ)
    (s : V → α) (u v x : V) (far : ¬ Within link n x v) (a b b' : α) :
    reading F n s u v x a b = reading F n s u v x a b' := by
  refine speed_limit link F hF n _ _ x fun y hy => ?_
  have : y ≠ v := fun e => far (e ▸ hy)
  simp [Function.update_of_ne this]

theorem far_switch' (link : V → V → Prop) (F : (V → α) → V → α) (hF : IsLocal link F) (n : ℕ)
    (s : V → α) (u v y : V) (far : ¬ Within link n y u) (a a' b : α) :
    reading F n s u v y a b = reading F n s u v y a' b := by
  refine speed_limit link F hF n _ _ y fun z hz => ?_
  have : z ≠ u := fun e => far (e ▸ hz)
  by_cases hv : z = v
  · subst hv; simp
  · simp [Function.update_of_ne hv, Function.update_of_ne this]

/-- The Bell–CHSH number of a truss: starting state s l has probability p l; f and g turn a node's
    state into an answer ±1. -/
noncomputable def chshTruss (F : (V → α) → V → α) (n : ℕ) (p : Λ → ℝ) (s : Λ → V → α) (u v x y : V)
    (a a' b b' : α) (f g : α → ℝ) : ℝ :=
  let E := fun c d => ∑ l, p l * (f (reading F n (s l) u v x c d) * g (reading F n (s l) u v y c d))
  E a b + E a b' + E a' b - E a' b'

/-- Local rules and definite states keep the Bell–CHSH number at or below 2. -/
theorem classical_truss_bell (link : V → V → Prop) (F : (V → α) → V → α) (hF : IsLocal link F)
    (n : ℕ) (p : Λ → ℝ) (hp : ∀ l, 0 ≤ p l) (h1 : ∑ l, p l = 1) (s : Λ → V → α) (u v x y : V)
    (a a' b b' : α) (f g : α → ℝ) (hf : ∀ c, f c = 1 ∨ f c = -1) (hg : ∀ c, g c = 1 ∨ g c = -1)
    (farB : ¬ Within link n x v) (farA : ¬ Within link n y u) :
    |chshTruss F n p s u v x y a a' b b' f g| ≤ 2 := by
  have h := chsh_classical p (fun l => f (reading F n (s l) u v x a b))
    (fun l => f (reading F n (s l) u v x a' b)) (fun l => g (reading F n (s l) u v y a b))
    (fun l => g (reading F n (s l) u v y a b')) hp h1 (fun _ => hf _) (fun _ => hf _)
    (fun _ => hg _) (fun _ => hg _)
  refine le_of_eq_of_le (congrArg _ ?_) h
  unfold chshTruss
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [far_switch link F hF n (s l) u v x farB a b' b, far_switch link F hF n (s l) u v x farB a' b' b,
    far_switch' link F hF n (s l) u v y farA a' a b, far_switch' link F hF n (s l) u v y farA a' a b']
  ring

/-- If a truss of definite states with local rules beats 2, some switch is within reach. -/
theorem bell_escape (link : V → V → Prop) (F : (V → α) → V → α) (hF : IsLocal link F)
    (n : ℕ) (p : Λ → ℝ) (hp : ∀ l, 0 ≤ p l) (h1 : ∑ l, p l = 1) (s : Λ → V → α) (u v x y : V)
    (a a' b b' : α) (f g : α → ℝ) (hf : ∀ c, f c = 1 ∨ f c = -1) (hg : ∀ c, g c = 1 ∨ g c = -1)
    (beats : 2 < |chshTruss F n p s u v x y a a' b b' f g|) :
    Within link n x v ∨ Within link n y u := by
  by_contra h
  push Not at h
  exact absurd (classical_truss_bell link F hF n p hp h1 s u v x y a a' b b' f g hf hg h.1 h.2)
    (not_le.mpr beats)

end BellTest

end QTS

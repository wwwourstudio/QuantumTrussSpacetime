/-
  QTS · LinearGravity
  Weak gravity: Einstein's linear equations forced by relabelling, and Newton from them.
  Sections §69 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.OnePrinciple

open Real Filter Topology

namespace QTS

/-! ## §69 Towards general relativity: the weak-field equations

§67 gave one number per node, which is Newton's gravity. Suppose instead that small changes of
strut lengths form a symmetric tensor h, as lengths do. Ask for the field rule of h. A wave has
momentum vector p; on the truss its components are (2/a)sin(kᵢa/2), and the results hold for every p.
The most general rule with two differences has five numbers a, b, c, d, e (`Rule`, `Rule.op`).

* **Relabelling nodes changes nothing physical.** It alters h by pᵢξⱼ + pⱼξᵢ. If that is never
  felt, then b = −a, d = a and e = −c (`relabelling_forces`).
* **The rule comes from an energy**, so it is symmetric, which gives c = d (`energy_symmetric`).

One number is left, the strength of gravity. What remains is exactly the linear Einstein equation
(`einstein_forced`). Two results follow. Matter must be conserved, since the left side always is
(`source_conserved`). For a body at rest the equation gives Newton's law (`newton_from_einstein`),
and light feels twice the pull, the bending of §37, now without taking the lapse from relativity
(`light_feels_double`).

**What is assumed.** A tensor field on the truss; no effect of relabelling; an energy with two
differences; and the same speed c in space and time directions (the signature η).

§77–§81 trace each of these to something more basic.

**What is missing.** The full equations are not linear. In the continuum, gravity's own energy must
act as a source, and repeating that step is known to build up Einstein's theory. Published studies of
triangulated space (Regge calculus) conclude that it converges to that theory. This section does not
prove it. -/

section LinearGravity

/-- Signature: time −1, space +1. -/
noncomputable def sgn : Fin 4 → ℝ := ![-1, 1, 1, 1]

noncomputable def eta (i j : Fin 4) : ℝ := if i = j then sgn i else 0

noncomputable def mdot (u v : Fin 4 → ℝ) : ℝ := ∑ i, sgn i * u i * v i

noncomputable def mtrace (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ i, sgn i * h i i

noncomputable def mdiv (p : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (j : Fin 4) : ℝ := ∑ i, sgn i * p i * h i j

/-- Full contraction of two tensors. -/
noncomputable def pair (h g : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, sgn i * sgn j * h i j * g i j

/-- The five numbers of the most general two-difference rule for a symmetric tensor. -/
structure Rule where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

noncomputable def Rule.op (r : Rule) (p : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  r.a * mdot p p * h i j + r.b * (p i * mdiv p h j + p j * mdiv p h i)
    + r.c * eta i j * mdot p (mdiv p h) + r.d * (p i * p j) * mtrace h
    + r.e * eta i j * mdot p p * mtrace h

/-- The change of h when nodes are relabelled by ξ. -/
def relabel (p ξ : Fin 4 → ℝ) (i j : Fin 4) : ℝ := p i * ξ j + p j * ξ i

/-- Einstein's linear operator: a = 1/2, b = −1/2, c = d = 1/2, e = −1/2. -/
noncomputable def einstein : Rule := ⟨1 / 2, -1 / 2, 1 / 2, 1 / 2, -1 / 2⟩

theorem relabelling_forces (r : Rule) (h : ∀ p ξ i j, r.op p (relabel p ξ) i j = 0) :
    r.b = -r.a ∧ r.d = r.a ∧ r.e = -r.c := by
  have h1 := h ![0, 1, 0, 0] ![0, 0, 1, 0] 1 2
  have h2 := h ![0, 1, 0, 0] ![0, 1, 0, 0] 2 2
  have h3 := h ![0, 1, 0, 0] ![0, 1, 0, 0] 1 1
  simp [Rule.op, relabel, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem energy_symmetric (r : Rule)
    (h : ∀ p f g, (∀ i j, f i j = f j i) → (∀ i j, g i j = g j i) →
      pair f (r.op p g) = pair g (r.op p f)) : r.c = r.d := by
  have h1 := h ![0, 1, 0, 0] (fun i j => if i = 1 ∧ j = 1 then 1 else 0)
    (fun i j => if i = 2 ∧ j = 2 then 1 else 0)
    (fun i j => by simp only [and_comm]) (fun i j => by simp only [and_comm])
  simp [pair, Rule.op, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four] at h1
  linarith

/-- Relabelling and energy leave one number free: the rule is Einstein's linear operator times a
    strength. -/
theorem einstein_forced (r : Rule) (h : ∀ p ξ i j, r.op p (relabel p ξ) i j = 0)
    (s : ∀ p f g, (∀ i j, f i j = f j i) → (∀ i j, g i j = g j i) →
      pair f (r.op p g) = pair g (r.op p f)) (p : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ)
    (i j : Fin 4) : r.op p f i j = 2 * r.a * einstein.op p f i j := by
  obtain ⟨hb, hd, he⟩ := relabelling_forces r h
  have hc := energy_symmetric r s
  simp only [Rule.op, einstein, hb, hd, he, hc]
  ring

/-- The converse: Einstein's linear operator does not feel relabelling. -/
theorem einstein_relabel (p ξ : Fin 4 → ℝ) (i j : Fin 4) :
    einstein.op p (relabel p ξ) i j = 0 := by
  have t : mtrace (relabel p ξ) = 2 * mdot p ξ := by
    simp only [mtrace, relabel, mdot, Fin.sum_univ_four]; ring
  have v : ∀ j, mdiv p (relabel p ξ) j = mdot p p * ξ j + p j * mdot p ξ := fun j => by
    simp only [mdiv, relabel, mdot, Fin.sum_univ_four]; ring
  have dd : mdot p (mdiv p (relabel p ξ)) = 2 * mdot p p * mdot p ξ := by
    simp only [mdot, v, Fin.sum_univ_four]; ring
  simp only [Rule.op, einstein, t, v, dd, relabel]
  ring

/-- Matter must be conserved: whatever h is, Einstein's operator has no divergence. -/
theorem source_conserved (κ : ℝ) (p : Fin 4 → ℝ) (h T : Fin 4 → Fin 4 → ℝ) (hκ : κ ≠ 0)
    (sym : ∀ i j, h i j = h j i) (field : ∀ i j, einstein.op p h i j = κ * T i j) (j : Fin 4) :
    mdiv p T j = 0 := by
  have e : κ * mdiv p T j = mdiv p (einstein.op p h) j := by
    simp only [mdiv, field, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have z : mdiv p (einstein.op p h) j = 0 := by
    have s1 := sym 0 1; have s2 := sym 0 2; have s3 := sym 0 3
    have s4 := sym 1 2; have s5 := sym 1 3; have s6 := sym 2 3
    fin_cases j <;>
      simp [mdiv, Rule.op, einstein, mdot, mtrace, eta, sgn, Fin.sum_univ_four, s1, s2, s3, s4,
        s5, s6] <;> ring
  rw [z] at e
  exact (mul_eq_zero.mp e).resolve_left hκ

/-- The field of a body at rest: every diagonal entry is −2φ (units c = 1). -/
def restField (φ : ℝ) (i j : Fin 4) : ℝ := if i = j then -2 * φ else 0

/-- Newton's law from Einstein's linear equation: with −k²φ = 4πGρ, the rest field solves the
    equation whose only source is the mass density ρ, in every component. -/
theorem newton_from_einstein (G ρ φ k₁ k₂ k₃ : ℝ)
    (poisson : -(k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) * φ = 4 * π * G * ρ) (i j : Fin 4) :
    einstein.op ![0, k₁, k₂, k₃] (restField φ) i j
      = 8 * π * G * (if i = 0 ∧ j = 0 then ρ else 0) := by
  have e : 8 * π * G * ρ = -2 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) * φ := by linarith
  fin_cases i <;> fin_cases j <;>
    simp [Rule.op, einstein, restField, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four] <;>
    linarith

/-- Slow matter feels h₀₀. Light moving along direction 3 feels h₀₀ + h₃₃, which is twice as
    much. -/
theorem light_feels_double (φ : ℝ) :
    restField φ 0 0 + restField φ 3 3 = 2 * restField φ 0 0 := by
  simp [restField]; ring

end LinearGravity

end QTS

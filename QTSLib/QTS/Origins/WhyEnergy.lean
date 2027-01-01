/-
  QTS · WhyEnergy
  No free work from a closed cycle means there is an energy.
  Section §79 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.WhyRelabelling

open Real Filter Topology

namespace QTS

/-! ## §79 Why does the rule come from an energy?

§69 assumed it. Here it follows from a plainer fact: **you cannot get free work by pushing struts
round a closed cycle.** For forces that grow in proportion to the displacement, the work done round
any triangle of changes is zero exactly when the response is symmetric (`no_free_work_iff`).
Engineers know this as Betti's reciprocity. An energy then exists, and the work depends only on the
start and the end (`energy_exists`).

So the third assumption of §69 becomes the absence of perpetual motion (`einstein_no_free_work`).

**What is assumed instead.** The response is proportional to small changes, and a slow closed cycle
yields no net work. -/

section Values
variable {M N P : Type*} [AddCommMonoid M] [Module ℝ M] [AddCommMonoid N] [Module ℝ N]
  [AddCommGroup P] [Module ℝ P]

/-- Value of a sum, difference, multiple and zero of linear maps. Stated here so that the file does
    not depend on Mathlib's names for them, which differ between versions. -/
theorem on_add (f g : M →ₗ[ℝ] N) (x : M) : (f + g) x = f x + g x := rfl
theorem on_sub (f g : M →ₗ[ℝ] P) (x : M) : (f - g) x = f x - g x := rfl
theorem on_smul (c : ℝ) (f : M →ₗ[ℝ] N) (x : M) : (c • f) x = c • f x := rfl
theorem on_zero (x : M) : (0 : M →ₗ[ℝ] N) x = 0 := rfl

end Values

section WhyEnergy
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Work done on the truss along the straight path from u to v, when state x pushes back against the
    change w with B x w. -/
noncomputable def work (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) : ℝ :=
  ∫ t in (0 : ℝ)..1, B (u + t • (v - u)) (v - u)

theorem work_eq (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) :
    work B u v = (B u v - B u u + B v v - B v u) / 2 := by
  have e : (fun t : ℝ => B (u + t • (v - u)) (v - u))
      = fun t => B u (v - u) + t * B (v - u) (v - u) := by
    funext t; simp
  unfold work
  rw [e, intervalIntegral.integral_add (by simp) (by
    exact (continuous_id.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
  simp only [map_sub, on_sub, smul_eq_mul]
  ring

/-- Work round a triangle from rest: half the failure of reciprocity. -/
theorem work_triangle (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f g : V) :
    work B 0 f + work B f g + work B g 0 = (B f g - B g f) / 2 := by
  simp only [work_eq, map_zero, on_zero]; ring

theorem no_free_work_iff (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    (∀ u v w, work B u v + work B v w + work B w u = 0) ↔ ∀ f g, B f g = B g f := by
  constructor
  · intro h f g
    have := h 0 f g
    rw [work_triangle] at this; linarith
  · intro h u v w
    simp only [work_eq, h v u, h w v, h u w]; ring

/-- Then an energy exists: the work depends only on where the path starts and ends. -/
theorem energy_exists (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h : ∀ u v w, work B u v + work B v w + work B w u = 0) (u v : V) :
    work B u v = B v v / 2 - B u u / 2 := by
  rw [work_eq, (no_free_work_iff B).mp h v u]; ring

end WhyEnergy

section GravityWork

/-- The push of the field g against the change f, for a rule of §69. -/
noncomputable def Rule.push (r : Rule) (p : Fin 4 → ℝ) :
    (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun g f => pair f (r.op p g))
    (fun g g' f => by
      simp only [pair, Rule.op, mdot, mdiv, mtrace, Pi.add_apply, Fin.sum_univ_four]; ring)
    (fun c g f => by
      simp only [pair, Rule.op, mdot, mdiv, mtrace, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_four]; ring)
    (fun g f f' => by simp only [pair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c g f => by
      simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

/-- Einstein's linear equations from relabelling and the absence of free work. -/
theorem einstein_no_free_work (r : Rule) (hb : r.Blind)
    (cycle : ∀ p f g, (∀ i j, f i j = f j i) → (∀ i j, g i j = g j i) →
      work (r.push p) 0 f + work (r.push p) f g + work (r.push p) g 0 = 0) (p f i j) :
    r.op p f i j = 2 * r.a * einstein.op p f i j := by
  refine einstein_forced r hb (fun p f g hf hg => ?_) p f i j
  have := cycle p f g hf hg
  rw [work_triangle] at this
  have e : ∀ x y, r.push p x y = pair y (r.op p x) := fun x y => rfl
  rw [e, e] at this; linarith

end GravityWork

end QTS

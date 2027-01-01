/-
  QTS · WhyRelabelling
  Moving nodes, misfit, and conservation of matter.
  Section §78 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.LengthsToTensor

open Real Filter Topology

namespace QTS

/-! ## §78 Why does relabelling change nothing?

§69 assumed it. Here it is traced to two deeper statements, either of which is enough.

**Route 1: energy lives in misfit.** Moving the nodes of a flat truss changes strut lengths by
exactly the relabelling pattern pᵢξⱼ + pⱼξᵢ (`moving_nodes`). The members still fit together flat, so
the misfit, which is the curvature, is zero (`moving_nodes_no_misfit`). The converse holds too: no
misfit means the nodes were only moved (`no_misfit_is_moving`). So a rule ignores relabelling
exactly when it responds to misfit alone (`blind_iff_misfit`). That is QTS's own picture of
curvature (§2): strain that members cannot close flat.

**Route 2: matter is conserved.** If the field always demands a conserved source, two of the five
numbers of §69 follow directly (`conserved_forces`). For a rule that comes from an energy,
conservation and relabelling are the same statement (`blind_iff_conserved`).

So of the three statements "relabelling is not felt", "matter is conserved" and "the rule comes from
an energy", any two give Einstein's linear equations (`einstein_from_conservation`,
`einstein_from_energy_conservation`, and §69).

Relabelling also forbids a leak of the kind in §63, so gravity has no limit to its range
(`gravity_unlimited_range`).

**What is assumed instead.** Struts store no energy when they merely change length along with moved
nodes. Ordinary springs do, so the gravity of QTS is not springs: its energy sits where members do
not fit, as in Regge's geometry. -/

section WhyRelabelling
variable {ι : Type*} [Fintype ι]

/-- A strut e from x to x + e, when the node at y is displaced by t·ζ·(p·y): the first change of its
    squared length is the relabelling pattern applied to e. -/
theorem moving_nodes (p ζ x e : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, (e i + t * (ζ i * ∑ j, p j * (x j + e j)
        - ζ i * ∑ j, p j * x j)) ^ 2)
      (stretch (fun i j => p i * ζ j + p j * ζ i) e) 0 := by
  have h : HasDerivAt (fun t : ℝ => ∑ i, (e i + t * (ζ i * ∑ j, p j * (x j + e j)
      - ζ i * ∑ j, p j * x j)) ^ 2) (∑ i, 2 * e i * (ζ i * ∑ j, p j * e j)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (ζ i * ∑ j, p j * (x j + e j)
      - ζ i * ∑ j, p j * x j)).const_add (e i)).pow 2
    refine this.congr_deriv ?_
    simp [mul_add, Finset.sum_add_distrib]
  refine h.congr_deriv ?_
  have e1 : ∑ i, ∑ j, p i * ζ j * e i * e j = ∑ i, ∑ j, p j * ζ i * e i * e j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [stretch, add_mul, Finset.sum_add_distrib, e1, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring

/-- Misfit of a wave of strut-length changes: the linear Riemann curvature. -/
def misfit (p : ι → ℝ) (h : ι → ι → ℝ) (i j k l : ι) : ℝ :=
  p i * p l * h j k + p j * p k * h i l - p i * p k * h j l - p j * p l * h i k

omit [Fintype ι] in
theorem moving_nodes_no_misfit (p ξ : ι → ℝ) (i j k l : ι) :
    misfit p (fun i j => p i * ξ j + p j * ξ i) i j k l = 0 := by
  unfold misfit; ring

omit [Fintype ι] in
/-- No misfit means the nodes were only moved. -/
theorem no_misfit_is_moving (p : ι → ℝ) (hp : p ≠ 0) (h : ι → ι → ℝ) (sym : ∀ i j, h i j = h j i)
    (flat : ∀ i j k l, misfit p h i j k l = 0) :
    ∃ ξ : ι → ℝ, h = fun i j => p i * ξ j + p j * ξ i := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hp
  simp only [Pi.zero_apply] at hm
  refine ⟨fun j => (h j m - p j * h m m / (2 * p m)) / p m, ?_⟩
  funext i j
  have f := flat i m m j
  unfold misfit at f
  rw [sym m j] at f
  field_simp
  linear_combination 2 * f

omit [Fintype ι] in
/-- A linear rule ignores relabelling exactly when it responds to misfit alone. -/
theorem blind_iff_misfit {W : Type*} [AddCommGroup W] [Module ℝ W] (p : ι → ℝ) (hp : p ≠ 0)
    (K : (ι → ι → ℝ) →ₗ[ℝ] W) :
    (∀ ξ : ι → ℝ, K (fun i j => p i * ξ j + p j * ξ i) = 0) ↔
      ∀ h h' : ι → ι → ℝ, (∀ i j, h i j = h j i) → (∀ i j, h' i j = h' j i) →
        misfit p h = misfit p h' → K h = K h' := by
  constructor
  · intro H h h' s s' e
    obtain ⟨ξ, hξ⟩ := no_misfit_is_moving p hp (h - h')
      (fun i j => by simp [s i j, s' i j]) (fun i j k l => by
        have := congrFun (congrFun (congrFun (congrFun e i) j) k) l
        unfold misfit at this ⊢
        simp only [Pi.sub_apply]; linarith)
    have := H ξ
    rw [← hξ, map_sub] at this
    exact sub_eq_zero.mp this
  · intro H ξ
    rw [← map_zero K]
    refine H _ _ (fun i j => by ring) (fun _ _ => rfl) ?_
    funext i j k l
    rw [moving_nodes_no_misfit]; simp [misfit]

end WhyRelabelling

section Conservation

/-- A rule whose left side never has a divergence, so that only conserved matter can be its
    source. -/
def Rule.Conserves (r : Rule) : Prop :=
  ∀ p h, (∀ i j, h i j = h j i) → ∀ j, mdiv p (r.op p h) j = 0

def Rule.Blind (r : Rule) : Prop := ∀ p ξ i j, r.op p (relabel p ξ) i j = 0

/-- Divergence of any rule's left side. -/
theorem rule_div (r : Rule) (p : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (sym : ∀ i j, h i j = h j i)
    (j : Fin 4) : mdiv p (r.op p h) j = (r.a + r.b) * mdot p p * mdiv p h j
      + (r.b + r.c) * mdot p (mdiv p h) * p j + (r.d + r.e) * mdot p p * mtrace h * p j := by
  have s1 := sym 0 1; have s2 := sym 0 2; have s3 := sym 0 3
  have s4 := sym 1 2; have s5 := sym 1 3; have s6 := sym 2 3
  fin_cases j <;>
    simp [mdiv, Rule.op, mdot, mtrace, eta, sgn, Fin.sum_univ_four, s1, s2, s3, s4, s5, s6] <;> ring

theorem conserved_forces (r : Rule) (h : r.Conserves) :
    r.b = -r.a ∧ r.c = r.a ∧ r.e = -r.d := by
  have h1 := h ![0, 1, 0, 0] (fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0)
    (fun i j => by simp only [and_comm, or_comm]) 2
  have h2 := h ![0, 1, 0, 0] (fun i j => if i = 2 ∧ j = 2 then 1 else 0)
    (fun i j => by simp only [and_comm]) 1
  have h3 := h ![0, 1, 0, 0] (fun i j => if i = 1 ∧ j = 1 then 1 else 0)
    (fun i j => by simp only [and_comm]) 1
  simp [mdiv, Rule.op, mdot, mtrace, eta, sgn, Fin.sum_univ_four] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Relabelling and conserved matter give Einstein's linear equations, with no energy assumed. -/
theorem einstein_from_conservation (r : Rule) (hb : r.Blind) (hc : r.Conserves) (p f i j) :
    r.op p f i j = 2 * r.a * einstein.op p f i j := by
  obtain ⟨b, d, e⟩ := relabelling_forces r hb
  obtain ⟨-, c, -⟩ := conserved_forces r hc
  simp only [Rule.op, einstein, b, c, d, e]; ring

/-- An energy and conserved matter give them too, with no relabelling assumed. -/
theorem einstein_from_energy_conservation (r : Rule) (hc : r.Conserves)
    (s : ∀ p f g, (∀ i j, f i j = f j i) → (∀ i j, g i j = g j i) →
      pair f (r.op p g) = pair g (r.op p f)) (p f i j) :
    r.op p f i j = 2 * r.a * einstein.op p f i j := by
  obtain ⟨b, c, e⟩ := conserved_forces r hc
  have d := energy_symmetric r s
  simp only [Rule.op, einstein, b, e, ← d, c]; ring

/-- For a rule from an energy (c = d), ignoring relabelling and conserving matter are the same. -/
theorem blind_iff_conserved (r : Rule) (hcd : r.c = r.d) : r.Blind ↔ r.Conserves := by
  constructor
  · intro h p f sym j
    obtain ⟨b, d, e⟩ := relabelling_forces r h
    rw [rule_div r p f sym, b, e, hcd, d]; ring
  · intro h p ξ i j
    obtain ⟨b, c, e⟩ := conserved_forces r h
    have : r.op p (relabel p ξ) i j = 2 * r.a * einstein.op p (relabel p ξ) i j := by
      simp only [Rule.op, einstein, b, e, ← hcd, c]; ring
    rw [this, einstein_relabel, mul_zero]

/-- A leak of the field (terms without differences) would be felt under relabelling, so gravity has
    none, and its range has no limit. -/
theorem gravity_unlimited_range (r : Rule) (m₁ m₂ : ℝ)
    (h : ∀ p ξ i j, r.op p (relabel p ξ) i j + m₁ * relabel p ξ i j
      + m₂ * eta i j * mtrace (relabel p ξ) = 0) : m₁ = 0 ∧ m₂ = 0 := by
  have a1 := h ![0, 1, 0, 0] ![0, 0, 1, 0] 1 2
  have a2 := h ![0, 2, 0, 0] ![0, 0, 1, 0] 1 2
  have b1 := h ![0, 1, 0, 0] ![0, 1, 0, 0] 2 2
  have b2 := h ![0, 2, 0, 0] ![0, 1, 0, 0] 2 2
  simp [Rule.op, relabel, mdot, mdiv, mtrace, eta, sgn, Fin.sum_univ_four] at a1 a2 b1 b2
  constructor <;> linarith

end Conservation

end QTS

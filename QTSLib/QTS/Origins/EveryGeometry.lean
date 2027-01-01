/-
  QTS · EveryGeometry
  The rules of §80 exist: one for every geometry, and no two geometries share one.
  Section §83 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.LightStruts

open Real Filter Topology

namespace QTS

/-! ## §83 Do such rules exist?

§80 and §82 speak of any `TrussRule`. If no such rule existed, those theorems would be empty. They
are not: every 4×4 grid is the geometry of some rule (`every_geometry`), and the geometry of a rule
is unique (`geometry_unique`). So the list of §80 is complete, with exactly ten free numbers.
Einstein's rule is on it (`einstein_is_a_rule`), and it gives light struts zero length, as §82 asks
(`einstein_has_light_struts`).

Three earlier structures also lacked an example. Throats and the collapse model have one
(`throat_exists`, `collapse_cap_reached`). The Regge–Newton bridge turns out to hold on every truss
by choice of curvature (`bridge_exists`), so it is a definition there, not a result. -/

section EveryGeometry

theorem vol_add1 (a b p v : V4) (e : Fin 4) : vol (a + b) p v e = vol a p v e + vol b p v e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_add2 (a b u v : V4) (e : Fin 4) : vol u (a + b) v e = vol u a v e + vol u b v e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_add3 (a b u p : V4) (e : Fin 4) : vol u p (a + b) e = vol u p a e + vol u p b e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_smul1 (c : ℝ) (a p v : V4) (e : Fin 4) : vol (c • a) p v e = c * vol a p v e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_smul2 (c : ℝ) (a u v : V4) (e : Fin 4) : vol u (c • a) v e = c * vol u a v e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_smul3 (c : ℝ) (a u p : V4) (e : Fin 4) : vol u p (c • a) e = c * vol u p a e := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_same (u p : V4) (e : Fin 4) : vol u p p e = 0 := by
  fin_cases e <;> simp [vol] <;> ring
theorem vol_swap (u p v : V4) (e : Fin 4) : vol v p u e = -vol u p v e := by
  fin_cases e <;> simp [vol] <;> ring

/-- Two volumes joined by the grid g. -/
def joined (g : Fin 4 → Fin 4 → ℝ) (u u' p p' v v' : V4) : ℝ :=
  ∑ e, ∑ f, g e f * vol u p v e * vol u' p' v' f

private theorem joined_add1 (g : Fin 4 → Fin 4 → ℝ) (a b u' p p' v v' : V4) :
    joined g (a + b) u' p p' v v' = joined g a u' p p' v v' + joined g b u' p p' v v' := by
  simp only [joined, vol_add1, add_mul, mul_add, Finset.sum_add_distrib]
private theorem joined_smul1 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u' p p' v v' : V4) :
    joined g (c • a) u' p p' v v' = c * joined g a u' p p' v v' := by
  simp only [joined, vol_smul1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem joined_add2 (g : Fin 4 → Fin 4 → ℝ) (a b u p p' v v' : V4) :
    joined g u (a + b) p p' v v' = joined g u a p p' v v' + joined g u b p p' v v' := by
  simp only [joined, vol_add1, mul_add, Finset.sum_add_distrib]
private theorem joined_smul2 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u p p' v v' : V4) :
    joined g u (c • a) p p' v v' = c * joined g u a p p' v v' := by
  simp only [joined, vol_smul1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem joined_add3 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p' v v' : V4) :
    joined g u u' (a + b) p' v v' = joined g u u' a p' v v' + joined g u u' b p' v v' := by
  simp only [joined, vol_add2, add_mul, mul_add, Finset.sum_add_distrib]
private theorem joined_smul3 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p' v v' : V4) :
    joined g u u' (c • a) p' v v' = c * joined g u u' a p' v v' := by
  simp only [joined, vol_smul2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem joined_add4 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p v v' : V4) :
    joined g u u' p (a + b) v v' = joined g u u' p a v v' + joined g u u' p b v v' := by
  simp only [joined, vol_add2, mul_add, Finset.sum_add_distrib]
private theorem joined_smul4 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p v v' : V4) :
    joined g u u' p (c • a) v v' = c * joined g u u' p a v v' := by
  simp only [joined, vol_smul2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem joined_add5 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p p' v' : V4) :
    joined g u u' p p' (a + b) v' = joined g u u' p p' a v' + joined g u u' p p' b v' := by
  simp only [joined, vol_add3, add_mul, mul_add, Finset.sum_add_distrib]
private theorem joined_smul5 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p p' v' : V4) :
    joined g u u' p p' (c • a) v' = c * joined g u u' p p' a v' := by
  simp only [joined, vol_smul3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem joined_add6 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p p' v : V4) :
    joined g u u' p p' v (a + b) = joined g u u' p p' v a + joined g u u' p p' v b := by
  simp only [joined, vol_add3, mul_add, Finset.sum_add_distrib]
private theorem joined_smul6 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p p' v : V4) :
    joined g u u' p p' v (c • a) = c * joined g u u' p p' v a := by
  simp only [joined, vol_smul3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The same, not caring which vector of a pair comes first. -/
noncomputable def evened (g : Fin 4 → Fin 4 → ℝ) (u u' p p' v v' : V4) : ℝ :=
  (joined g u u' p p' v v' + joined g u' u p p' v v' + joined g u u' p' p v v'
    + joined g u' u p' p v v' + joined g u u' p p' v' v + joined g u' u p p' v' v
    + joined g u u' p' p v' v + joined g u' u p' p v' v) / 8

private theorem evened_add1 (g : Fin 4 → Fin 4 → ℝ) (a b u' p p' v v' : V4) :
    evened g (a + b) u' p p' v v' = evened g a u' p p' v v' + evened g b u' p p' v v' := by
  simp only [evened, joined_add1, joined_add2]; ring
private theorem evened_smul1 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u' p p' v v' : V4) :
    evened g (c • a) u' p p' v v' = c * evened g a u' p p' v v' := by
  simp only [evened, joined_smul1, joined_smul2]; ring
private theorem evened_add2 (g : Fin 4 → Fin 4 → ℝ) (a b u p p' v v' : V4) :
    evened g u (a + b) p p' v v' = evened g u a p p' v v' + evened g u b p p' v v' := by
  simp only [evened, joined_add2, joined_add1]; ring
private theorem evened_smul2 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u p p' v v' : V4) :
    evened g u (c • a) p p' v v' = c * evened g u a p p' v v' := by
  simp only [evened, joined_smul2, joined_smul1]; ring
private theorem evened_add3 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p' v v' : V4) :
    evened g u u' (a + b) p' v v' = evened g u u' a p' v v' + evened g u u' b p' v v' := by
  simp only [evened, joined_add3, joined_add4]; ring
private theorem evened_smul3 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p' v v' : V4) :
    evened g u u' (c • a) p' v v' = c * evened g u u' a p' v v' := by
  simp only [evened, joined_smul3, joined_smul4]; ring
private theorem evened_add4 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p v v' : V4) :
    evened g u u' p (a + b) v v' = evened g u u' p a v v' + evened g u u' p b v v' := by
  simp only [evened, joined_add4, joined_add3]; ring
private theorem evened_smul4 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p v v' : V4) :
    evened g u u' p (c • a) v v' = c * evened g u u' p a v v' := by
  simp only [evened, joined_smul4, joined_smul3]; ring
private theorem evened_add5 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p p' v' : V4) :
    evened g u u' p p' (a + b) v' = evened g u u' p p' a v' + evened g u u' p p' b v' := by
  simp only [evened, joined_add5, joined_add6]; ring
private theorem evened_smul5 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p p' v' : V4) :
    evened g u u' p p' (c • a) v' = c * evened g u u' p p' a v' := by
  simp only [evened, joined_smul5, joined_smul6]; ring
private theorem evened_add6 (g : Fin 4 → Fin 4 → ℝ) (a b u u' p p' v : V4) :
    evened g u u' p p' v (a + b) = evened g u u' p p' v a + evened g u u' p p' v b := by
  simp only [evened, joined_add6, joined_add5]; ring
private theorem evened_smul6 (g : Fin 4 → Fin 4 → ℝ) (c : ℝ) (a u u' p p' v : V4) :
    evened g u u' p p' v (c • a) = c * evened g u u' p p' v a := by
  simp only [evened, joined_smul6, joined_smul5]; ring

/-- The rule built up two places at a time. -/
noncomputable def layer3 (g : Fin 4 → Fin 4 → ℝ) (u u' p p' : V4) : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (evened g u u' p p') (fun _ _ _ => evened_add5 ..) (fun _ _ _ => evened_smul5 ..)
    (fun _ _ _ => evened_add6 ..) (fun _ _ _ => evened_smul6 ..)

noncomputable def layer2 (g : Fin 4 → Fin 4 → ℝ) (u u' : V4) :
    V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (layer3 g u u')
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => evened_add3 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => evened_smul3 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => evened_add4 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => evened_smul4 ..)

/-- The rule with geometry g. -/
noncomputable def ruleOf (g : Fin 4 → Fin 4 → ℝ) : TrussRule where
  Q := LinearMap.mk₂ ℝ (layer2 g)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => LinearMap.ext₂ fun _ _ => evened_add1 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => LinearMap.ext₂ fun _ _ => evened_smul1 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => LinearMap.ext₂ fun _ _ => evened_add2 ..)
    (fun _ _ _ => LinearMap.ext₂ fun _ _ => LinearMap.ext₂ fun _ _ => evened_smul2 ..)
  s1 u u' p p' v v' := by change evened g u u' p p' v v' = evened g u' u p p' v v'; unfold evened; ring
  s2 p p' u u' v v' := by change evened g u u' p p' v v' = evened g u u' p' p v v'; unfold evened; ring
  s3 v v' u u' p p' := by change evened g u u' p p' v v' = evened g u u' p p' v' v; unfold evened; ring
  energy u u' p p' v v' := by
    have h : ∀ a a' b b' c c', joined g c c' b b' a a' = joined g a a' b b' c c' := by
      intro a a' b b' c c'
      simp only [joined, vol_swap a b c, vol_swap a' b' c', mul_neg, neg_mul, neg_neg]
    change evened g u u' p p' v v' = evened g v v' p p' u u'
    simp only [evened, h u, h u']; ring
  blind u u' p ξ := by
    change evened g u u' p p p ξ = 0
    simp [evened, joined, vol_same]

theorem rule_geometry (g : Fin 4 → Fin 4 → ℝ) (u p v : V4) : (ruleOf g).Q u u p p v v
    = ∑ e, ∑ f, g e f * vol u p v e * vol u p v f := by
  change evened g u u p p v v = _
  unfold evened joined; ring

/-- Every grid is the geometry of some rule. -/
theorem every_geometry (g : Fin 4 → Fin 4 → ℝ) : ∃ R : TrussRule,
    ∀ u p v, R.Q u u p p v v = ∑ e, ∑ f, g e f * vol u p v e * vol u p v f :=
  ⟨ruleOf g, rule_geometry g⟩

/-- A rule has only one geometry: ten numbers, none of them idle. -/
theorem geometry_unique (g k : Fin 4 → Fin 4 → ℝ) (hg : ∀ e f, g e f = g f e)
    (hk : ∀ e f, k e f = k f e)
    (same : ∀ u p v, ∑ e, ∑ f, g e f * vol u p v e * vol u p v f
      = ∑ e, ∑ f, k e f * vol u p v e * vol u p v f) : g = k := by
  have h0 := same ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1]
  have h1 := same ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1]
  have h2 := same ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 0, 1]
  have h3 := same ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 0]
  have h01 := same ![1, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1]
  have h02 := same ![1, 0, 1, 0] ![0, 1, 0, 0] ![0, 0, 0, 1]
  have h03 := same ![1, 0, 0, 1] ![0, 1, 0, 0] ![0, 0, 1, 0]
  have h12 := same ![0, 1, 1, 0] ![1, 0, 0, 0] ![0, 0, 0, 1]
  have h13 := same ![0, 1, 0, 1] ![1, 0, 0, 0] ![0, 0, 1, 0]
  have h23 := same ![0, 0, 1, 1] ![1, 0, 0, 0] ![0, 1, 0, 0]
  simp [Fin.sum_univ_four, vol, hg 1 0, hg 2 0, hg 3 0, hg 2 1, hg 3 1, hg 3 2, hk 1 0, hk 2 0,
    hk 3 0, hk 2 1, hk 3 1, hk 3 2] at h0 h1 h2 h3 h01 h02 h03 h12 h13 h23
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [hg 1 0, hg 2 0, hg 3 0, hg 2 1, hg 3 1, hg 3 2, hk 1 0, hk 2 0, hk 3 0, hk 2 1, hk 3 1,
      hk 3 2] <;> linarith

/-- The geometry of Einstein's rule: one for space, minus one for time. -/
noncomputable def einsteinGrid (e f : Fin 4) : ℝ := if e = f then (if e = 0 then -1 else 1) / 2 else 0

/-- Einstein's linear rule is one of them. -/
theorem einstein_is_a_rule (u p v : V4) : (ruleOf einsteinGrid).Q u u p p v v
    = pair (fun i j => u i * u j) (einstein.op p fun i j => v i * v j) := by
  rw [einstein_volumes, rule_geometry]
  simp [einsteinGrid, Fin.sum_univ_four]
  ring

/-- It gives light struts zero length, so the condition of §82 can be met. -/
theorem einstein_has_light_struts (u p v : V4) (h : IsLightStrut (vol u p v)) :
    (ruleOf einsteinGrid).Q u u p p v v = 0 := by
  rw [einstein_is_a_rule, einstein_volumes]
  simp only [IsLightStrut] at h
  linarith

/-- Throats within the bounds of §43 exist, and the largest with all factors 1 is a Planck length
    wide. -/
theorem throat_exists (K : Consts) : ∃ B : ThroatBounds K, B.r ^ 2 = lp2 K := by
  have hc := K.c_pos
  have hG := K.G_pos
  have hh := K.ħ_pos
  have h2 : 0 < lp2 K := by unfold lp2; positivity
  have hr : 0 < √(lp2 K) := Real.sqrt_pos.mpr h2
  have sq : √(lp2 K) ^ 2 = lp2 K := Real.sq_sqrt h2.le
  refine ⟨⟨√(lp2 K), 1, 1, 1, hr, one_pos, one_pos, one_pos, ?_⟩, sq⟩
  rw [div_le_div_iff₀ hG (by positivity)]
  have : √(lp2 K) * √(lp2 K) = K.ħ * K.G / K.c ^ 3 := Real.mul_self_sqrt h2.le
  have e : 1 * K.c ^ 4 * √(lp2 K) * (1 * √(lp2 K) / K.c)
      = K.c ^ 3 * (√(lp2 K) * √(lp2 K)) := by field_simp
  rw [e, this]
  exact le_of_eq (by field_simp)

/-- Every truss has a Regge–Newton bridge: curvature can always be read off from mass. So the bridge
    is a definition of curvature in the weak-field limit, and not a test of it. -/
theorem bridge_exists {V : Type*} [Fintype V] [DecidableEq V] (T : QTSTruss V) (c : ℝ) :
    Nonempty (ReggeNewtonBridge T c) :=
  ⟨⟨fun A => 8 * π * T.G * T.mass A / c ^ 2, fun _ => rfl⟩⟩

/-- The collapse model of §42 has a member that reaches its density cap, H² = 0. -/
theorem collapse_cap_reached : ∃ M : EffectiveDensityModel, 0 < M.α ∧ M.H2 = 0 :=
  ⟨⟨1, 1, 1, 1, one_pos, one_pos, zero_le_one⟩, one_pos, by simp [EffectiveDensityModel.H2]⟩

end EveryGeometry

end QTS

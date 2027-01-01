/-
  QTS · FreeConstants
  Constants that no rule of the truss can fix.
  Sections §70 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.OnePrinciple

open Real Filter Topology

namespace QTS

/-! ## §70 Which numbers can QTS predict?

QTS takes the strength of gravity, the particle masses and the energy of empty space from
measurement. Could a cleverer proof derive them? No: the rules hold equally well for other values.

* The same struts carrying the same field fit any strength of gravity (`same_truss_any_gravity`), so
  no formula in the struts and the field can give G (`no_formula_for_gravity`).
* Every mass ratio occurs among waves that obey the rule (`any_mass_ratio`).
* Adding a constant energy to empty space changes neither the field at rest nor its motion
  (`vacuum_energy_unfelt`, `vacuum_energy_unfelt_motion`).

What QTS does give is one link. If area comes in units of a² and that unit is the Planck area, then
measuring the strut length fixes G, and measuring G fixes the strut length (`gravity_from_strut`).

To predict more, QTS needs a further rule. These theorems show that none of the present ones can do
it. -/

section FreeConstants
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The truss that carries a given field on given struts when gravity has strength G. -/
noncomputable def trussWith (G : ℝ) (hG : 0 < G) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) : QTSTruss V where
  G := G
  G_pos := hG
  w := w
  w_symm := hs
  w_nonneg := hw
  φ := φ
  ρ := fun x => lap w φ x / (4 * π * G)
  poisson := fun x => by have := Real.pi_pos; field_simp

/-- Same struts, same field, any two strengths of gravity. Only the inferred masses differ. -/
theorem same_truss_any_gravity (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) (G₁ G₂ : ℝ) (h₁ : 0 < G₁) (h₂ : 0 < G₂) :
    ∃ T₁ T₂ : QTSTruss V, T₁.w = T₂.w ∧ T₁.φ = T₂.φ ∧ T₁.G = G₁ ∧ T₂.G = G₂ ∧
      ∀ x, G₁ * T₁.ρ x = G₂ * T₂.ρ x :=
  ⟨trussWith G₁ h₁ w hs hw φ, trussWith G₂ h₂ w hs hw φ, rfl, rfl, rfl, rfl, fun x => by
    have := Real.pi_pos
    simp only [trussWith]; field_simp⟩

/-- No formula in the struts and the field gives the strength of gravity. -/
theorem no_formula_for_gravity :
    ¬ ∃ f : (V → V → ℝ) → (V → ℝ) → ℝ, ∀ T : QTSTruss V, T.G = f T.w T.φ := by
  rintro ⟨f, hf⟩
  have a := hf (trussWith 1 one_pos (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => le_rfl) fun _ => 0)
  have b := hf (trussWith 2 two_pos (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => le_rfl) fun _ => 0)
  simp only [trussWith] at a b
  linarith

/-- Any ratio r of squared masses occurs among two particles that both obey the wave rule in every
    direction. -/
theorem any_mass_ratio {ι : Type*} [Fintype ι] (lam r : ℝ) (hl : 0 ≤ lam)
    (stable : lam * Fintype.card ι < 1) (hr : 0 < r) :
    ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₂ = r * m₁ ∧ ∀ m ∈ ({m₁, m₂} : Set ℝ), ∀ θ : ι → ℝ,
      Real.sin (tickPhase lam m θ / 2) ^ 2 = m / 2 + lam * ∑ i, Real.sin (θ i / 2) ^ 2 := by
  set D := 1 - lam * Fintype.card ι with hD
  have D0 : 0 < D := by linarith
  have b : 0 < D / (1 + r) := by positivity
  have s : D / (1 + r) + r * (D / (1 + r)) = D := by field_simp
  have b2 : 0 < r * (D / (1 + r)) := by positivity
  refine ⟨D / (1 + r), r * (D / (1 + r)), b, rfl, ?_⟩
  rintro m (rfl | rfl) θ
  · exact tickPhase_rule lam _ hl b.le (by linarith) θ
  · exact tickPhase_rule lam _ hl b2.le (by linarith) θ

omit [DecidableEq V] in
/-- A constant energy Λ added to empty space does not change which field is at rest. -/
theorem vacuum_energy_unfelt (w : V → V → ℝ) (m Λ : ℝ) (b φ : V → ℝ) :
    (∀ ψ, fieldEnergy w m b φ + Λ ≤ fieldEnergy w m b ψ + Λ) ↔
      ∀ ψ, fieldEnergy w m b φ ≤ fieldEnergy w m b ψ := by
  simp only [add_le_add_iff_right]

/-- Nor does it change how fields move: the action is stationary for the same histories. -/
theorem vacuum_energy_unfelt_motion (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (m Λ : ℝ)
    (b p q r : V → ℝ) :
    (∀ η : V → ℝ, HasDerivAt
      (fun t : ℝ => tickAction w m b p r (fun x => q x + t * η x) - Λ) 0 0) ↔
      ∀ x, r x = 2 * q x - p x + lap w q x - m * q x - b x := by
  rw [← stationary_iff_tick w hs m b p q r]
  exact forall_congr' fun η => ⟨fun h => by simpa using h.add_const Λ, fun h => h.sub_const Λ⟩

/-- The one link QTS does give: strut area is the Planck area iff G = a²c³/ħ. -/
theorem gravity_from_strut (K : Consts) (a : ℝ) : a ^ 2 = lp2 K ↔ K.G = a ^ 2 * K.c ^ 3 / K.ħ := by
  have h1 := K.ħ_pos
  have h2 := K.c_pos
  unfold lp2
  constructor
  · intro h; rw [h]; field_simp
  · intro h; rw [h]; field_simp

end FreeConstants

end QTS

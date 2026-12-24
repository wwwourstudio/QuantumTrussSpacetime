/-
  QTS · ReggeDynamics
  Regge4 model, equations of motion, discrete Einstein equation.
  Sections §18 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Cosmology.Friedmann

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §18 Regge dynamics in 3+1D: discrete Einstein equations

Gravity that changes over time. The truss is a 3+1D simplicial complex: edge lengths ℓ are
the variables (timelike edges carry evolution between spatial slices), curvature sits on
triangles h (the hinges), and S_Regge = (1/8πG) Σ_h A_h δ_h. The 3D reduction takes hinges =
edges and A_h = ℓ_h.

**Assumed, not proved here:** Schläfli's identity Σ_h A_h ∂δ_h/∂ℓ_k = 0 (Schläfli 1858;
Regge 1961). It is a classical theorem of polyhedral geometry that Mathlib does not yet
have, so it enters as a structure field, not an axiom. -/

structure Regge4 (Ed H : Type*) [Fintype Ed] [Fintype H] [DecidableEq Ed] where
  area : H → (Ed → ℝ) → ℝ
  dArea : H → Ed → (Ed → ℝ) → ℝ
  δ : H → (Ed → ℝ) → ℝ
  dδ : H → Ed → (Ed → ℝ) → ℝ
  hasDerivArea : ∀ h k ℓ,
    HasDerivAt (fun t => area h (Function.update ℓ k (ℓ k + t))) (dArea h k ℓ) 0
  hasDerivδ : ∀ h k ℓ,
    HasDerivAt (fun t => δ h (Function.update ℓ k (ℓ k + t))) (dδ h k ℓ) 0
  schlafli : ∀ k ℓ, ∑ h, area h ℓ * dδ h k ℓ = 0

section ReggeDyn
variable {Ed H : Type*} [Fintype Ed] [Fintype H] [DecidableEq Ed]

noncomputable def Regge4.action (R : Regge4 Ed H) (ℓ : Ed → ℝ) : ℝ :=
  ∑ h, R.area h ℓ * R.δ h ℓ

/-- Regge equation of motion: ∂S/∂ℓ_k = Σ_h (∂A_h/∂ℓ_k) δ_h. Only the area derivatives survive;
    Schläfli cancels every deficit-angle derivative. -/
theorem regge_eom (R : Regge4 Ed H) (ℓ : Ed → ℝ) (k : Ed) :
    HasDerivAt (fun t => R.action (Function.update ℓ k (ℓ k + t)))
      (∑ h, R.dArea h k ℓ * R.δ h ℓ) 0 := by
  unfold Regge4.action
  have hterm : ∀ h ∈ (Finset.univ : Finset H), HasDerivAt
      (fun t => R.area h (Function.update ℓ k (ℓ k + t)) *
        R.δ h (Function.update ℓ k (ℓ k + t)))
      (R.dArea h k ℓ * R.δ h ℓ + R.area h ℓ * R.dδ h k ℓ) 0 := by
    intro h _
    have := (R.hasDerivArea h k ℓ).mul (R.hasDerivδ h k ℓ)
    simp only [add_zero, Function.update_eq_self] at this
    convert this using 1
  have := HasDerivAt.sum hterm
  rw [Finset.sum_add_distrib, R.schlafli k ℓ, add_zero] at this
  convert this using 1; funext t; simp [Finset.sum_apply]

/-- Vacuum: a flat truss (all deficits zero) is a solution, the discrete R_μν = 0. -/
theorem regge_flat_stationary (R : Regge4 Ed H) (ℓ : Ed → ℝ) (hflat : ∀ h, R.δ h ℓ = 0)
    (k : Ed) : HasDerivAt (fun t => R.action (Function.update ℓ k (ℓ k + t))) 0 0 := by
  simpa [hflat] using regge_eom R ℓ k

/-- Einstein equation with matter: S_R/(8πG) + S_m is stationary along edge k iff
    Σ_h (∂A_h/∂ℓ_k) δ_h = −8πG T_k. The matter action S_m is a function of the whole edge
    configuration, varied along the same edge as the geometry; T_k = ∂S_m/∂ℓ_k. -/
theorem regge_einstein (R : Regge4 Ed H) (ℓ : Ed → ℝ) (k : Ed) (G T : ℝ) (hG : 0 < G)
    (Sm : (Ed → ℝ) → ℝ)
    (hm : HasDerivAt (fun t => Sm (Function.update ℓ k (ℓ k + t))) T 0) :
    HasDerivAt (fun t => R.action (Function.update ℓ k (ℓ k + t)) / (8 * π * G) +
      Sm (Function.update ℓ k (ℓ k + t))) 0 0 ↔
      ∑ h, R.dArea h k ℓ * R.δ h ℓ = -(8 * π * G) * T := by
  have hd := ((regge_eom R ℓ k).div_const (8 * π * G)).add hm
  have h8 : 8 * π * G ≠ 0 := by have := Real.pi_pos; positivity
  set X := ∑ h, R.dArea h k ℓ * R.δ h ℓ
  constructor
  · intro hs
    have h0 : X / (8 * π * G) + T = 0 := hd.unique hs
    have : X = -(8 * π * G) * T := by
      field_simp at h0; linarith
    exact this
  · intro he
    have : X / (8 * π * G) + T = 0 := by rw [he]; field_simp; ring
    rwa [this] at hd

end ReggeDyn

end QTS

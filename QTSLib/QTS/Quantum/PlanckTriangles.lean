/-
  QTS · PlanckTriangles
  Quantized areas, area operator, bounded path integral.
  Sections §22 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Corrections.CorrectedClaims

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §22 Planck triangles: the bridge to quantum gravity

In 3+1D curvature lives on triangles. Quantize their areas in Planck units, A_h = n_h ℓ_p²
(n_h ∈ ℕ). Because ℓ_p² = ħG/c³, the Regge action over ħ is then a pure number,
Σ n_h δ_h/(8π): ħ is absorbed into counting triangles. Geometry is a quantum state |n⟩, area
is a Hermitian operator with gap ℓ_p², and the sum over histories is a finite sum of unit
phases. Area and deficit angle are conjugate (S = Σ A δ/(8πG)); classical Regge solutions
(§18) are the stationary points of the phase. Compare loop quantum gravity and spin foams. -/

/-- With Planck triangles, S_Regge/ħ = Σ n_h δ_h/(8π): dimensionless, no free ħ. -/
theorem planck_triangle_action {H : Type*} [Fintype H] (n : H → ℕ) (δ : H → ℝ) :
    K.c ^ 3 / (8 * π * K.G) * (∑ h, (n h : ℝ) * lp2 K * δ h) / K.ħ =
      ∑ h, (n h : ℝ) * δ h / (8 * π) := by
  have := K.c_pos; have := K.G_pos; have := K.ħ_pos; have := Real.pi_pos
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold lp2; field_simp

/-- Area gap: every nonzero Planck triangle has area ≥ ℓ_p². Nothing is smaller. -/
theorem area_gap (n : ℕ) (hn : n ≠ 0) : lp2 K ≤ n * lp2 K := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  nlinarith [lp2_pos K]

/-- Area operator on one triangle with labels n = 0, …, N−1: Â|n⟩ = n ℓ_p² |n⟩. -/
noncomputable def areaOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j => (((j : ℕ) : ℝ) * lp2 K : ℂ)

theorem areaOp_hermitian (N : ℕ) : (areaOp K N).IsHermitian := by
  unfold areaOp Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext j; simp

open Matrix in
/-- Each label state is an area eigenstate with eigenvalue n ℓ_p². -/
theorem areaOp_eigen (N : ℕ) (j : Fin N) :
    areaOp K N *ᵥ Pi.single j 1 = (((j : ℕ) : ℝ) * lp2 K : ℂ) • Pi.single j 1 := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [areaOp, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply]
  · simp [areaOp, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, hij]

/-- On a finite truss the sum over Planck-triangle histories is finite and bounded by the
    number of histories: each contributes a unit phase e^{iS/ħ}, and no triangle is smaller
    than ℓ_p², so there is no ultraviolet divergence. -/
theorem path_integral_bounded {Hist : Type*} [Fintype Hist] (S : Hist → ℝ) :
    ‖∑ x, Complex.exp (S x * Complex.I)‖ ≤ Fintype.card Hist := by
  calc ‖∑ x, Complex.exp (S x * Complex.I)‖
      ≤ ∑ x, ‖Complex.exp (S x * Complex.I)‖ := norm_sum_le _ _
    _ = Fintype.card Hist := by simp [Complex.norm_exp_ofReal_mul_I]

end QTS

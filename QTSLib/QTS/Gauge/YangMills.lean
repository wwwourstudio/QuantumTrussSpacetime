/-
  QTS · YangMills
  Wilson action bounded; Metropolis detailed balance.
  Sections §33 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Calibration.PlanckCalibration

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §33 Yang–Mills on the truss: bounded action and correct sampling

Two facts that lattice Monte Carlo sampling rests on. (1) For any unitary link product U, Re tr U ≤ N, so every
Wilson-action term β(1 − Re tr U/N) is ≥ 0: the action is bounded below. (2) Metropolis with
a symmetric proposal satisfies detailed balance, so it samples e^{−S}. -/

open Matrix in
/-- Each diagonal entry of a unitary matrix has modulus ≤ 1 (columns are unit vectors). -/
theorem unitary_diag_le {N : Type*} [Fintype N] [DecidableEq N] (U : Matrix N N ℂ)
    (hU : Uᴴ * U = 1) (i : N) : ‖U i i‖ ≤ 1 := by
  have h := congrFun (congrFun hU i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have hc : ∀ k, star (U k i) * U k i = ((‖U k i‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]; rfl
  simp only [hc] at h
  have hsum : ∑ k, ‖U k i‖ ^ 2 = 1 := by exact_mod_cast h
  have hle : ‖U i i‖ ^ 2 ≤ 1 := hsum ▸
    Finset.single_le_sum (f := fun k => ‖U k i‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i i)]

open Matrix in
/-- Wilson-action bound: Re tr U ≤ N for every unitary U. -/
theorem wilson_trace_bound {N : Type*} [Fintype N] [DecidableEq N] (U : Matrix N N ℂ)
    (hU : Uᴴ * U = 1) : (U.trace).re ≤ Fintype.card N := by
  calc (U.trace).re ≤ ‖U.trace‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖U i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : N, (1 : ℝ) := Finset.sum_le_sum fun i _ => unitary_diag_le U hU i
    _ = Fintype.card N := by simp

open Matrix in
/-- Hence each plaquette's Wilson action β(1 − Re tr U/N) is nonnegative. -/
theorem wilson_action_nonneg {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (U : Matrix N N ℂ) (hU : Uᴴ * U = 1) (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ β * (1 - (U.trace).re / Fintype.card N) := by
  have hN : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  have := wilson_trace_bound U hU
  have : (U.trace).re / Fintype.card N ≤ 1 := by rw [div_le_one hN]; exact this
  nlinarith

/-- Metropolis detailed balance: with symmetric proposal q and acceptance min(1, π_y/π_x),
    the flow x → y equals the flow y → x, so e^{−S} is the stationary distribution. -/
theorem metropolis_detailed_balance (πx πy q : ℝ) (hx : 0 < πx) (hy : 0 < πy) :
    πx * q * min 1 (πy / πx) = πy * q * min 1 (πx / πy) := by
  have h1 : πx * min 1 (πy / πx) = min πx πy := by
    rw [mul_min_of_nonneg _ _ hx.le, mul_one, mul_div_cancel₀ _ hx.ne']
  have h2 : πy * min 1 (πx / πy) = min πy πx := by
    rw [mul_min_of_nonneg _ _ hy.le, mul_one, mul_div_cancel₀ _ hy.ne']
  calc πx * q * min 1 (πy / πx) = q * (πx * min 1 (πy / πx)) := by ring
    _ = q * (πy * min 1 (πx / πy)) := by rw [h1, h2, min_comm]
    _ = πy * q * min 1 (πx / πy) := by ring

end QTS

/-
  QTS · FieldEnergy
  Gravitational binding energy of a truss; mass bounded by entropy and binding energy.
  Sections §45 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Quantum.QuantumTrussModel

open Real Filter Topology

namespace QTS

/-! ## §45 Field energy: gravity binds

Each strut stores energy w(Δφ)². Summing by parts, the gravitational self-energy ½Σρφ of any
truss is minus that stored energy, so it is never positive: gravity on a truss binds. The mass
distribution fixes the field on every strut. Cauchy–Schwarz on the struts crossing ∂A then bounds
the mass in A by its cut weight and the binding energy, with no potential-difference constant D
as in `mass_le_entropy`. As there, "entropy" means the cut weight of §9. -/

section FieldEnergy
variable {V : Type*} [Fintype V]

/-- Energy stored in the struts; the double sum counts each strut twice. -/
noncomputable def strutEnergy (w : V → V → ℝ) (φ : V → ℝ) : ℝ :=
  (∑ x, ∑ y, w x y * (φ y - φ x) ^ 2) / 2

theorem strutEnergy_nonneg (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) :
    0 ≤ strutEnergy w φ :=
  div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hw x y) (sq_nonneg _)) zero_le_two

/-- Summation by parts: Σ φ·Lφ = −(strut energy). -/
theorem sum_mul_lap (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (φ : V → ℝ) :
    ∑ x, φ x * lap w φ x = -strutEnergy w φ := by
  have h1 : ∑ x, φ x * lap w φ x = ∑ x, ∑ y, φ x * (w x y * (φ y - φ x)) := by
    simp only [lap, Finset.mul_sum]
  have h2 : ∑ x, ∑ y, φ x * (w x y * (φ y - φ x)) = ∑ x, ∑ y, φ y * (w x y * (φ x - φ y)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hw y x]
  have h3 : ∑ x, ∑ y, φ x * (w x y * (φ y - φ x)) + ∑ x, ∑ y, φ y * (w x y * (φ x - φ y))
      = -∑ x, ∑ y, w x y * (φ y - φ x) ^ 2 := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  unfold strutEnergy; rw [h1]; linarith

/-- Superposition: the Laplacian of a difference of potentials is the difference. -/
theorem lap_sub (w : V → V → ℝ) (φ ψ : V → ℝ) (x : V) :
    lap w (fun z => φ z - ψ z) x = lap w φ x - lap w ψ x := by
  unfold lap; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Mass determines gravity: two potentials with the same source give the same pull on every
    strut. -/
theorem field_unique (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (φ ψ : V → ℝ) (h : ∀ x, lap w φ x = lap w ψ x) (x y : V) :
    w x y * (φ y - φ x) = w x y * (ψ y - ψ x) := by
  have h0 := sum_mul_lap w hs (fun z => φ z - ψ z)
  simp only [lap_sub, h, sub_self, mul_zero, Finset.sum_const_zero] at h0
  have hE : ∑ x, ∑ y, w x y * ((φ y - ψ y) - (φ x - ψ x)) ^ 2 = 0 := by
    unfold strutEnergy at h0; linarith
  have hterm : ∀ a b, 0 ≤ w a b * ((φ b - ψ b) - (φ a - ψ a)) ^ 2 := fun a b =>
    mul_nonneg (hw a b) (sq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => hterm a b)).mp hE x (Finset.mem_univ x)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm x b)).mp h1 y (Finset.mem_univ y)
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rw [h3]; ring
  · have := pow_eq_zero_iff (two_ne_zero) |>.mp h3
    have e : φ y - φ x = ψ y - ψ x := by linarith
    rw [e]

/-- No gravity trap in empty space (discrete Earnshaw): at a massless joint tied to another
    joint, the potential is never a strict minimum over the joints it is tied to. -/
theorem no_vacuum_trap (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) (x : V)
    (hvac : lap w φ x = 0) (htied : ∃ y, y ≠ x ∧ 0 < w x y) :
    ¬ ∀ y, y ≠ x → 0 < w x y → φ x < φ y := by
  intro hmin
  obtain ⟨y, hy, hwy⟩ := htied
  have hpos : 0 < lap w φ x := by
    unfold lap
    refine Finset.sum_pos' (fun z _ => ?_) ⟨y, Finset.mem_univ y, ?_⟩
    · by_cases hz : z = x
      · subst hz; simp
      · rcases (hw x z).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_nonneg h0.le (sub_nonneg.mpr (hmin z hz h0).le)
    · exact mul_pos hwy (sub_pos.mpr (hmin y hy hwy))
  linarith

variable [DecidableEq V]

/-- The struts crossing ∂A hold at most the whole strut energy. -/
theorem crossing_energy_le (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (φ : V → ℝ) (A : Finset V) :
    ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * (φ y - φ x) ^ 2 ≤ strutEnergy w φ := by
  have hn : ∀ (B C : Finset V), 0 ≤ ∑ x ∈ B, ∑ y ∈ C, w x y * (φ y - φ x) ^ 2 := fun B C =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hw x y) (sq_nonneg _)
  have hsw : ∑ x ∈ Aᶜ, ∑ y ∈ A, w x y * (φ y - φ x) ^ 2
      = ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * (φ y - φ x) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs y x]; ring
  have htot : ∑ x, ∑ y, w x y * (φ y - φ x) ^ 2
      = (∑ x ∈ A, ∑ y ∈ A, w x y * (φ y - φ x) ^ 2
          + ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * (φ y - φ x) ^ 2)
        + (∑ x ∈ Aᶜ, ∑ y ∈ A, w x y * (φ y - φ x) ^ 2
          + ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, w x y * (φ y - φ x) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_sum_compl A]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => (Finset.sum_add_sum_compl A _).symm
  unfold strutEnergy
  rw [htot, hsw]
  linarith [hn A A, hn Aᶜ Aᶜ]

/-- Cauchy–Schwarz across a cut: flux² ≤ (cut weight) × (strut energy). -/
theorem flux_sq_le (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (φ : V → ℝ) (A : Finset V) :
    boundaryFlux w φ A ^ 2 ≤ cutEntropy w A * strutEnergy w φ := by
  have hcs : boundaryFlux w φ A ^ 2 ≤
      cutEntropy w A * ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * (φ y - φ x) ^ 2 := by
    rw [cut_eq]; unfold boundaryFlux
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => hw _ _)
      (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _)) (fun p _ => le_of_eq (by ring))
  exact hcs.trans (mul_le_mul_of_nonneg_left (crossing_energy_le w hs hw φ A) (cut_nonneg w hw A))

namespace QTSTruss
variable (T : QTSTruss V)

/-- Gravitational self-energy ½Σρφ. It does not depend on the zero of φ, as total mass is 0. -/
noncomputable def selfEnergy : ℝ := (∑ x, T.ρ x * T.φ x) / 2

theorem selfEnergy_eq : T.selfEnergy = -strutEnergy T.w T.φ / (8 * π * T.G) := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  have h := sum_mul_lap T.w T.w_symm T.φ
  simp only [T.poisson] at h
  have e : ∑ x, T.φ x * (4 * π * T.G * T.ρ x) = 4 * π * T.G * ∑ x, T.ρ x * T.φ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e] at h
  unfold selfEnergy
  rw [← h]; field_simp; ring

/-- Gravity binds: the self-energy of every truss is ≤ 0. -/
theorem gravity_binds : T.selfEnergy ≤ 0 := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  rw [T.selfEnergy_eq]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (strutEnergy_nonneg T.w T.w_nonneg T.φ)) (by positivity)

/-- Mass, entropy and binding energy: M(A)² ≤ S(A)·|W| / (2πG) for every region A, where
    W ≤ 0 is the self-energy and S the cut weight. -/
theorem mass_sq_le_entropy_binding (A : Finset V) :
    T.mass A ^ 2 ≤ T.entropy A * (-T.selfEnergy) / (2 * π * T.G) := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  have h := flux_sq_le T.w T.w_symm T.w_nonneg T.φ A
  rw [T.gauss A] at h
  have e : strutEnergy T.w T.φ = 8 * π * T.G * (-T.selfEnergy) := by
    rw [T.selfEnergy_eq]; field_simp
  rw [e] at h
  rw [le_div_iff₀ (by positivity)]
  have h8 : 0 < 8 * π * T.G := by positivity
  refine le_of_mul_le_mul_left ?_ h8
  unfold entropy
  nlinarith [h]

end QTSTruss

/-- The bound is sharp: the two-joint truss of §28 attains equality. -/
theorem twoJoint_saturates :
    twoJoint.mass {0} ^ 2 = twoJoint.entropy {0} * (-twoJoint.selfEnergy) / (2 * π * twoJoint.G) := by
  have := Real.pi_pos
  have hc : (Finset.univ.filter fun x : Fin 2 => ¬x = 0).card = 1 := by decide
  simp [hc, QTSTruss.mass, QTSTruss.entropy, QTSTruss.selfEnergy, twoJoint, cutEntropy,
    Fin.sum_univ_two]
  field_simp; norm_num

end FieldEnergy

end QTS

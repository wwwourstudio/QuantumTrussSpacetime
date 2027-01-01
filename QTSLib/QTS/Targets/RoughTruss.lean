/-
  QTS · RoughTruss
  Waves and momentum on a truss that is not perfectly regular.
  Sections §75 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.OnePrinciple

open Real Filter Topology

namespace QTS

/-! ## §75 Waves and momentum on an uneven truss

**One odd node.** On a chain let one node be heavier by a fraction ε. A wave of phase κ per strut is
partly reflected. The exact solution is `defect_wave`, the reflected share is β²/(1 + β²) with
β = ε tan(κ/2) (`reflected_share`), at most ε²tan²(κ/2), and nothing is lost (`shares_add_up`). Long
waves barely notice, which is why space can look smooth.

**Momentum.** On a ring of struts with stiffness wⱼ, momentum changes at the rate
½ Σ (wⱼ₋₁ − wⱼ)dⱼdⱼ₋₁, where dⱼ is the stretch of strut j (`momentum_rate`). It is conserved for
every motion exactly when all struts are equal (`momentum_iff_even`): the truss form of Noether's
theorem. -/

section Defect

/-- Reflected amplitude. -/
noncomputable def reflAmp (β : ℝ) : ℂ := Complex.I * β / (1 - Complex.I * β)

/-- Wave arriving from the left, with its reflection, and the wave passed on. -/
noncomputable def defectWave (β : ℝ) (z : ℂ) (j : ℤ) : ℂ :=
  if j ≤ 0 then z ^ j + reflAmp β * z ^ (-j) else (1 + reflAmp β) * z ^ j

theorem defect_left (β : ℝ) (z : ℂ) {j : ℤ} (h : j ≤ 0) :
    defectWave β z j = z ^ j + reflAmp β * z ^ (-j) := by simp [defectWave, h]

theorem defect_right (β : ℝ) (z : ℂ) {j : ℤ} (h : ¬ j ≤ 0) :
    defectWave β z j = (1 + reflAmp β) * z ^ j := by simp only [defectWave, h, ite_false]

theorem one_sub_ne (β : ℝ) : (1 : ℂ) - Complex.I * β ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- The wave solves the chain's rule at every node, with node 0 heavier by a fraction ε. -/
theorem defect_wave (ε κ : ℝ) (hc : Real.cos (κ / 2) ≠ 0) (j : ℤ) :
    let u := defectWave (ε * Real.tan (κ / 2)) (Complex.exp (κ * Complex.I))
    u (j + 1) + u (j - 1) - 2 * u j
      = -(((2 * Real.sin (κ / 2)) ^ 2 * (1 + if j = 0 then ε else 0) : ℝ) : ℂ) * u j := by
  intro u
  set z := Complex.exp (κ * Complex.I) with hz
  have z0 : z ≠ 0 := Complex.exp_ne_zero _
  set s := Real.sin (κ / 2) with hs
  set c := Real.cos (κ / 2) with hcd
  have sc : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (κ / 2)
  have zh : z = ((c : ℂ) + s * Complex.I) ^ 2 := by
    rw [hz, hs, hcd, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have zi : z⁻¹ = ((c : ℂ) - s * Complex.I) ^ 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [zh, ← mul_pow]
    have : ((c : ℂ) + s * Complex.I) * (c - s * Complex.I) = 1 := by
      linear_combination sc - (s : ℂ) ^ 2 * Complex.I_sq
    rw [this, one_pow]
  have sum : z + z⁻¹ = 2 - 4 * (s : ℂ) ^ 2 := by
    rw [zi, zh]; linear_combination 2 * sc + 2 * (s : ℂ) ^ 2 * Complex.I_sq
  have dif : z - z⁻¹ = 4 * s * c * Complex.I := by rw [zi, zh]; ring
  have wave : ∀ k : ℤ, z ^ (k + 1) + z ^ (k - 1) - 2 * z ^ k = -(4 * (s : ℂ) ^ 2) * z ^ k := by
    intro k
    rw [zpow_add_one₀ z0, zpow_sub_one₀ z0]; linear_combination z ^ k * sum
  rcases lt_trichotomy j 0 with h | h | h
  · have e : u (j + 1) = z ^ (j + 1) + reflAmp (ε * Real.tan (κ / 2)) * z ^ (-(j + 1)) :=
      defect_left _ _ (by omega)
    have e1 : u (j - 1) = z ^ (j - 1) + reflAmp (ε * Real.tan (κ / 2)) * z ^ (-(j - 1)) :=
      defect_left _ _ (by omega)
    have e2 : u j = z ^ j + reflAmp (ε * Real.tan (κ / 2)) * z ^ (-j) :=
      defect_left _ _ h.le
    rw [e, e1, e2, show (if j = 0 then ε else 0) = 0 by simp [h.ne], show -(j + 1) = -j - 1 by ring, show -(j - 1) = -j + 1 by ring]
    push_cast
    linear_combination wave j + reflAmp (ε * Real.tan (κ / 2)) * wave (-j)
  · subst h
    have e : u (0 + 1) = (1 + reflAmp (ε * Real.tan (κ / 2))) * z :=
      (defect_right _ _ (by omega)).trans (by simp [hz])
    have e1 : u (0 - 1) = z⁻¹ + reflAmp (ε * Real.tan (κ / 2)) * z :=
      (defect_left _ _ (by omega)).trans (by simp [hz])
    have e2 : u 0 = 1 + reflAmp (ε * Real.tan (κ / 2)) :=
      (defect_left _ _ le_rfl).trans (by simp)
    rw [e, e1, e2, show (if (0 : ℤ) = 0 then ε else 0) = ε by simp]
    have t : ((ε * Real.tan (κ / 2) : ℝ) : ℂ) * c = ε * s := by
      have : (c : ℂ) ≠ 0 := by exact_mod_cast hc
      rw [Real.tan_eq_sin_div_cos, ← hs, ← hcd]; push_cast; field_simp
    set β := ε * Real.tan (κ / 2)
    have nz := one_sub_ne β
    have T : (1 + reflAmp β) * (1 - Complex.I * β) = 1 := by unfold reflAmp; field_simp; ring
    have R : reflAmp β = (1 + reflAmp β) * (Complex.I * β) := by unfold reflAmp; field_simp; ring
    have zz : z = 1 - 2 * (s : ℂ) ^ 2 + 2 * s * c * Complex.I := by linear_combination (sum + dif) / 2
    have zz' : z⁻¹ = 1 - 2 * (s : ℂ) ^ 2 - 2 * s * c * Complex.I := by
      linear_combination (sum - dif) / 2
    rw [zz', zz]
    push_cast
    linear_combination (4 * (s : ℂ) * c * Complex.I) * R
      + (4 * (s : ℂ) * (1 + reflAmp β) * Complex.I ^ 2) * t
      + (4 * (ε : ℂ) * (s : ℂ) ^ 2 * (1 + reflAmp β)) * Complex.I_sq
  · have e : u (j + 1) = (1 + reflAmp (ε * Real.tan (κ / 2))) * z ^ (j + 1) :=
      defect_right _ _ (by omega)
    have e2 : u j = (1 + reflAmp (ε * Real.tan (κ / 2))) * z ^ j :=
      defect_right _ _ (by omega)
    have e1 : u (j - 1) = (1 + reflAmp (ε * Real.tan (κ / 2))) * z ^ (j - 1) := by
      rcases (show j = 1 ∨ 1 < j by omega) with h1 | h1
      · subst h1; simp [u, defectWave]
      · exact defect_right _ _ (by omega)
    rw [e, e1, e2, show (if j = 0 then ε else 0) = 0 by simp [h.ne']]
    push_cast
    linear_combination (1 + reflAmp (ε * Real.tan (κ / 2))) * wave j

/-- Share of the energy reflected by the odd node. -/
theorem reflected_share (β : ℝ) : Complex.normSq (reflAmp β) = β ^ 2 / (1 + β ^ 2) := by
  unfold reflAmp
  rw [map_div₀, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

theorem reflected_small (ε κ : ℝ) :
    Complex.normSq (reflAmp (ε * Real.tan (κ / 2))) ≤ ε ^ 2 * Real.tan (κ / 2) ^ 2 := by
  rw [reflected_share, ← mul_pow, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((ε * Real.tan (κ / 2)) ^ 2), sq_nonneg (ε * Real.tan (κ / 2))]

/-- Reflected and passed shares add up to one. -/
theorem shares_add_up (β : ℝ) : Complex.normSq (reflAmp β) + Complex.normSq (1 + reflAmp β) = 1 := by
  have e : 1 + reflAmp β = 1 / (1 - Complex.I * β) := by
    have := one_sub_ne β
    unfold reflAmp; field_simp; ring
  rw [reflected_share, e, map_div₀, Complex.normSq_apply, Complex.normSq_apply]
  simp
  field_simp
  ring

end Defect

section Momentum
variable {N : ℕ} [NeZero N]

/-- Acceleration of node j on a ring whose strut j joins j to j + 1 with stiffness w j. -/
def ringForce (w q : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  w j * (q (j + 1) - q j) - w (j - 1) * (q j - q (j - 1))

/-- Momentum carried by the field along the ring. -/
noncomputable def ringMomentum (q v : ZMod N → ℝ) : ℝ := -∑ j, v j * ((q (j + 1) - q (j - 1)) / 2)

theorem ring_shift (f : ZMod N → ℝ) : ∑ j, f (j - 1) = ∑ j, f j :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) f

/-- The rate at which uneven struts change the momentum. -/
noncomputable def unevenPush (w q : ZMod N → ℝ) : ℝ :=
  ∑ j, (w (j - 1) - w j) * (q (j + 1) - q j) * (q j - q (j - 1)) / 2

theorem momentum_rate (w : ZMod N → ℝ) (q v : ℝ → ZMod N → ℝ) (t : ℝ)
    (hq : ∀ j, HasDerivAt (fun s => q s j) (v t j) t)
    (hv : ∀ j, HasDerivAt (fun s => v s j) (ringForce w (q t) j) t) :
    HasDerivAt (fun s => ringMomentum (q s) (v s)) (unevenPush w (q t)) t := by
  have h : HasDerivAt (fun s => ringMomentum (q s) (v s))
      (-∑ j, (ringForce w (q t) j * ((q t (j + 1) - q t (j - 1)) / 2)
        + v t j * ((v t (j + 1) - v t (j - 1)) / 2))) t := by
    unfold ringMomentum
    exact (HasDerivAt.fun_sum fun j _ =>
      (hv j).mul (((hq (j + 1)).sub (hq (j - 1))).div_const 2)).neg
  refine h.congr_deriv ?_
  have k1 : ∑ j, v t j * v t (j + 1) = ∑ j, v t j * v t (j - 1) := by
    rw [← ring_shift fun j => v t j * v t (j + 1)]
    exact Finset.sum_congr rfl fun j _ => by rw [sub_add_cancel]; ring
  have k2 : ∑ j, w (j - 1) * (q t j - q t (j - 1)) ^ 2 = ∑ j, w j * (q t (j + 1) - q t j) ^ 2 := by
    rw [← ring_shift fun j => w j * (q t (j + 1) - q t j) ^ 2]
    exact Finset.sum_congr rfl fun j _ => by rw [sub_add_cancel]
  have e : ∀ j, ringForce w (q t) j * ((q t (j + 1) - q t (j - 1)) / 2)
        + v t j * ((v t (j + 1) - v t (j - 1)) / 2)
      = (w j * (q t (j + 1) - q t j) ^ 2 - w (j - 1) * (q t j - q t (j - 1)) ^ 2) / 2
        - (w (j - 1) - w j) * (q t (j + 1) - q t j) * (q t j - q t (j - 1)) / 2
        + (v t j * v t (j + 1) - v t j * v t (j - 1)) / 2 := fun j => by
    unfold ringForce; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, k1, k2]
  unfold unevenPush
  rw [← Finset.sum_div]; ring

/-- Momentum is conserved for every shape of the field exactly when all struts are equal. -/
theorem momentum_iff_even (hN : 3 ≤ N) (w : ZMod N → ℝ) :
    (∀ q, unevenPush w q = 0) ↔ ∀ j, w j = w (j - 1) := by
  constructor
  · intro h m
    have : Fact (1 < N) := ⟨by omega⟩
    have one0 : (1 : ZMod N) ≠ 0 := one_ne_zero
    have two0 : (1 : ZMod N) + 1 ≠ 0 := by
      intro e
      have : ((2 : ℕ) : ZMod N) = 0 := by push_cast; rw [← e]; norm_num
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd two_pos this) (by omega)
    have hq := h (fun j => if j = m then 1 else 0)
    unfold unevenPush at hq
    rw [Finset.sum_eq_single m] at hq
    · have a : m + 1 ≠ m := by simp
      have b : m - 1 ≠ m := by simp
      simp only [a, b, ite_false, ite_true] at hq
      linarith
    · intro j _ hj
      by_cases h1 : j + 1 = m
      · have : j - 1 ≠ m := by
          intro e
          apply two0
          have : j + 1 = j - 1 := h1.trans e.symm
          linear_combination this
        simp [hj, this]
      · simp [hj, h1]
    · simp
  · intro h q
    unfold unevenPush
    exact Finset.sum_eq_zero fun j _ => by rw [h j]; ring

end Momentum

end QTS

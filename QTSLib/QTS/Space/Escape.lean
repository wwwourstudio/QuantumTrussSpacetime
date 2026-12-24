/-
  QTS · Escape
  Binding energy bounded by nested cuts; when a mass can be escaped.
  Sections §48 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.OrbitsAndHoles

open Real Filter Topology

namespace QTS

/-! ## §48 Nested cuts and escape

Surround a mass by surfaces that share no strut. Each one costs energy M²/S, and the costs add:
|W| ≥ 2πG Σ_i M(A_i)²/S(A_i). In electrical networks this is the Nash–Williams inequality; here
flux is gravity and conductance is cut weight.

For shells the same sum decides escape. The climb out of an isolated mass costs 4πGM Σ 1/w n, so
finite energy reaches every shell iff Σ 1/w n converges (`escape_iff`). Area-law cuts, w ∝ r²,
allow escape. If rotation curves stayed flat for ever through w ∝ r (§46), nothing could escape. -/

section NestedCuts
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Cauchy–Schwarz on one cut, keeping only the energy of the crossing struts. -/
theorem flux_sq_le_crossing (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ)
    (A : Finset V) : boundaryFlux w φ A ^ 2 ≤
      cutEntropy w A * cutEntropy (fun x y => w x y * (φ y - φ x) ^ 2) A := by
  rw [cut_eq, cut_eq]; unfold boundaryFlux
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => hw _ _)
    (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _)) (fun p _ => le_of_eq (by ring))

/-- Cuts that share no strut hold at most the whole strut energy between them. -/
theorem disjoint_cuts_energy_le (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, 0 ≤ w x y) (φ : V → ℝ) (A : ι → Finset V)
    (hdis : ∀ i j, i ≠ j → ∀ x y, ¬(x ∈ A i ↔ y ∈ A i) → ¬(x ∈ A j ↔ y ∈ A j) → w x y = 0) :
    ∑ i, cutEntropy (fun x y => w x y * (φ y - φ x) ^ 2) (A i) ≤ strutEnergy w φ := by
  classical
  set f : V → V → ℝ := fun x y => w x y * (φ y - φ x) ^ 2 with hf
  have hfs : ∀ x y, f x y = f y x := fun x y => by simp only [hf]; rw [hs x y]; ring
  have hf0 : ∀ x y, 0 ≤ f x y := fun x y => mul_nonneg (hw x y) (sq_nonneg _)
  have hpt : ∀ x y, ∑ i, (if ¬(x ∈ A i ↔ y ∈ A i) then f x y else 0) ≤ f x y := by
    intro x y
    by_cases hex : ∃ i, ¬(x ∈ A i ↔ y ∈ A i)
    · obtain ⟨i, hi⟩ := hex
      by_cases hwz : w x y = 0
      · have : f x y = 0 := by simp only [hf]; rw [hwz, zero_mul]
        simp [this]
      · rw [Finset.sum_eq_single i]
        · rw [ite_eq_left hi]
        · intro j _ hji
          exact ite_eq_right fun hj => hwz (hdis i j hji.symm x y hi hj)
        · intro h; exact absurd (Finset.mem_univ i) h
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right (not_not.mpr (hex i))]
      exact hf0 x y
  have h2 : ∀ i, 2 * cutEntropy f (A i) =
      ∑ x, ∑ y, (if ¬(x ∈ A i ↔ y ∈ A i) then f x y else 0) := by
    intro i
    have h := cut_compl f hfs (A i)
    have : 2 * cutEntropy f (A i) = cutEntropy f (A i) + cutEntropy f (A i)ᶜ := by
      rw [h]; ring
    rw [this]; unfold cutEntropy
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ A i <;> by_cases hy : y ∈ A i <;> simp [hx, hy]
  have h3 : 2 * ∑ i, cutEntropy f (A i) ≤ ∑ x, ∑ y, f x y := by
    rw [Finset.mul_sum]; simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun y _ => hpt x y
  unfold strutEnergy; linarith

/-- Nested-surface bound: for regions whose boundaries share no strut,
    Σ_i M(A_i)²/S(A_i) ≤ |W|/(2πG). One region gives `mass_sq_le_entropy_binding`. -/
theorem QTSTruss.nested_binding (T : QTSTruss V) (A : ι → Finset V)
    (hdis : ∀ i j, i ≠ j → ∀ x y, ¬(x ∈ A i ↔ y ∈ A i) → ¬(x ∈ A j ↔ y ∈ A j) → T.w x y = 0) :
    ∑ i, T.mass (A i) ^ 2 / T.entropy (A i) ≤ -T.selfEnergy / (2 * π * T.G) := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  have h1 : ∀ i, (4 * π * T.G) ^ 2 * (T.mass (A i) ^ 2 / T.entropy (A i)) ≤
      cutEntropy (fun x y => T.w x y * (T.φ y - T.φ x) ^ 2) (A i) := by
    intro i
    have h := flux_sq_le_crossing T.w T.w_nonneg T.φ (A i)
    rw [T.gauss, mul_pow] at h
    rw [← mul_div_assoc]
    refine div_le_of_le_mul₀ (cut_nonneg _ T.w_nonneg _)
      (cut_nonneg _ (fun x y => mul_nonneg (T.w_nonneg x y) (sq_nonneg _)) _) ?_
    unfold QTSTruss.entropy; linarith
  have h2 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i).trans
    (disjoint_cuts_energy_le T.w T.w_symm T.w_nonneg T.φ A hdis)
  rw [← Finset.mul_sum] at h2
  have e : strutEnergy T.w T.φ = 8 * π * T.G * (-T.selfEnergy) := by
    rw [T.selfEnergy_eq]; field_simp
  rw [e] at h2
  rw [le_div_iff₀ (by positivity)]
  have h8 : 0 < 8 * π * T.G := by positivity
  refine le_of_mul_le_mul_left ?_ h8
  linarith

end NestedCuts

namespace ShellTruss
variable (T : ShellTruss)

/-- Outside the mass, climbing m shells from shell N costs 4πGM Σ 1/w. -/
theorem climb (N : ℕ) (hvac : ∀ i, N < i → T.m i = 0) (m : ℕ) :
    T.φ (N + m) - T.φ N =
      4 * π * T.G * T.enclosed N * ∑ k ∈ Finset.range m, 1 / T.w (k + N) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hg := T.shell_gauss (N + m)
    rw [T.enclosed_const N hvac (N + m) (by omega)] at hg
    have hw := (T.w_pos (m + N)).ne'
    rw [Finset.sum_range_succ, mul_add, ← ih, ← hg, add_comm m N, ← add_assoc]
    rw [add_comm m N] at hw
    field_simp; ring

/-- Escape is possible if a finite potential energy per unit mass reaches every outer shell. -/
def Escapable (N : ℕ) : Prop := ∃ E, ∀ m, T.φ (N + m) - T.φ N ≤ E

/-- Escape criterion: an isolated mass can be escaped iff Σ 1/w n converges. -/
theorem escape_iff (N : ℕ) (hM : 0 < T.enclosed N) (hvac : ∀ i, N < i → T.m i = 0) :
    T.Escapable N ↔ Summable fun n => 1 / T.w n := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  have hc : 0 < 4 * π * T.G * T.enclosed N := by positivity
  have h0 : ∀ k, 0 ≤ 1 / T.w (k + N) := fun k => (one_div_pos.mpr (T.w_pos _)).le
  rw [← summable_nat_add_iff N]
  constructor
  · rintro ⟨E, hE⟩
    refine summable_of_sum_range_le (c := E / (4 * π * T.G * T.enclosed N)) h0 fun m => ?_
    rw [le_div_iff₀ hc, mul_comm, ← T.climb N hvac m]; exact hE m
  · intro hs
    refine ⟨4 * π * T.G * T.enclosed N * ∑' k, 1 / T.w (k + N), fun m => ?_⟩
    rw [T.climb N hvac m]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun k _ => h0 k) hc.le

/-- If orbital speeds outside a mass stayed constant for ever on equally spaced shells, nothing
    could escape it. So a truss with flat rotation curves from w ∝ r must stop being flat, or
    end, before escape is possible. -/
theorem flat_rotation_no_escape (N : ℕ) (hM : 0 < T.enclosed N)
    (hvac : ∀ i, N < i → T.m i = 0) (hr : ∀ n, T.r n = (n + 1) * T.a)
    (hflat : ∀ n ≥ N, T.orbitalSpeedSq n = T.orbitalSpeedSq N) : ¬ T.Escapable N := by
  rw [T.escape_iff N hM hvac]
  intro hs
  have hκ := (T.flat_rotation_iff N hM hvac).mp hflat
  have hq : 0 < T.w N / T.r N := div_pos (T.w_pos N) (T.r_pos N)
  have ha := T.a_pos
  have hs1 := ((summable_nat_add_iff N).mpr hs).mul_left (T.w N / T.r N * T.a)
  have e : (fun k : ℕ => T.w N / T.r N * T.a * (1 / T.w (k + N))) =
      fun k : ℕ => 1 / ((k + (N + 1) : ℕ) : ℝ) := by
    funext k
    have h1 := hκ (k + N) (by omega)
    have hrk := T.r_pos (k + N); have hwk := T.w_pos (k + N)
    rw [← h1, hr (k + N)]
    push_cast
    have : (0 : ℝ) < k + N + 1 := by positivity
    field_simp; ring
  rw [e] at hs1
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) (N + 1)).mp hs1)

/-- With area-law cuts, w = κ(n+1)², escape is possible. -/
theorem area_law_escape (N : ℕ) (hM : 0 < T.enclosed N) (hvac : ∀ i, N < i → T.m i = 0)
    (κ : ℝ) (hw : ∀ n, T.w n = κ * (n + 1) ^ 2) : T.Escapable N := by
  rw [T.escape_iff N hM hvac]
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine (h.mul_left κ⁻¹).congr fun n => ?_
  rw [hw n]; push_cast; rw [one_div, one_div, mul_inv]

end ShellTruss

end QTS

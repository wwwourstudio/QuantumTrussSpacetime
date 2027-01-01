/-
  QTS · PriceOfNegativeEnergy
  How negative energy can get on a truss, who pays for it, and what entanglement changes.
  Section §93 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.FadingStruts

open Real Filter Topology

namespace QTS

/-! ## §93 The price of negative energy

§57 showed that negative energy exists on a truss. Here is what it costs.

**A floor for the gap.** In smooth space the energy between two walls falls without limit as they close. On a
truss it cannot: −πħ√s/(16N) bounds a gap of N links (`gap_price`), so no gap, however narrow, holds less than
−πħ√s/16 (`gap_floor`).

**A floor for every node.** The energy of a node is a sum of squares, so it is never below zero. Measured from
the vacuum it can therefore sink by at most the vacuum's own share (`node_floor`). Smooth space has no such
floor, because there that share is infinite.

**Someone pays.** If the truss as a whole is not below its vacuum, whatever one region is short, the rest
has in surplus (`debt_is_covered`).

**News is worth energy.** Shift one node by any amount you like, chosen from any news about the rest of the
truss. The energy released is at most the mean square force on that node over twice its stiffness
(`kick_floor`). The same shift every time gains nothing if the mean force is zero (`no_news_no_gain`).
A shift in proportion to a message gains exactly (message–force correlation)² over twice the mean square
message times the stiffness (`news_price`). This is quantum energy teleportation (Hotta 2008), in the
part where a position is measured and another node is shifted.

**Entanglement makes struts cheap.** Fitting a new strut between two nodes never releases energy
(`new_strut_costs`). Its price falls as the two ends move together, and it is free exactly when they always
agree (`free_strut_iff`). Cutting a strut releases that same energy and no more.

**A wormhole's bill.** An exotic energy −c⁴r/G, spread over n nodes that each go at most κ Planck energies
below the vacuum, needs r ≤ κ·n·ℓ_P (`wormhole_bill`). That is at least one such node for every Planck length
of radius. The floor does not forbid a wormhole; it counts what one needs. Nothing here says how to bring
nodes to the floor.

**What is assumed.** Expectation values are averages over positions, which all commute, so they can be treated
as ordinary random numbers; here they take finitely many values. The estimate c⁴r/G is the one of §6. -/

section Gap

/-- **The most negative energy of a gap**: −πħ√s/(16N) at worst for N links. The long-gap value is
    −πħ√s/(24N) (`casimir_limit`). -/
theorem gap_price (ħ s : ℝ) (hħ : 0 ≤ ħ) (N : ℕ) (hN : 0 < N) :
    -(π * (ħ * √s) / (16 * N)) ≤ casimirEnergy ħ s N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  rw [casimir_eq ħ s N hN]
  set h := π / (4 * (N : ℝ)) with hh
  have h0 : 0 < h := by positivity
  have h1 : h ≤ 1 := by rw [hh, div_le_one₀ (by positivity)]; linarith [Real.pi_lt_four]
  have hs : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three])
  have key : -(h / 2) ≤ Real.cos h / Real.sin h - 1 / h := by
    rw [div_sub_div _ _ hs.ne' h0.ne', le_div_iff₀ (mul_pos hs h0)]
    have a := mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x := h)) h0.le
    have b := mul_le_mul_of_nonneg_right (Real.sin_le h0.le) (show 0 ≤ 1 - h ^ 2 / 2 by nlinarith)
    linarith
  have e : -(π * (ħ * √s) / (16 * N)) = ħ * √s / 2 * -(h / 2) := by rw [hh]; field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- **No gap goes below this floor**, however narrow. -/
theorem gap_floor (ħ s : ℝ) (hħ : 0 ≤ ħ) (N : ℕ) (hN : 0 < N) :
    -(π * (ħ * √s) / 16) ≤ casimirEnergy ħ s N := by
  refine le_trans (neg_le_neg ?_) (gap_price ħ s hħ N hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

end Gap

section States

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **A floor for every node.** A node's energy is a sum of squares |p|² + Σ|Dₖ|². In any state it lies below
    its vacuum value by at most that value. -/
theorem node_floor {κ : Type*} [Fintype κ] (p : H →ₗ[ℝ] H) (D : κ → H →ₗ[ℝ] H) (ψ vac : H) :
    -(‖p vac‖ ^ 2 + ∑ k, ‖D k vac‖ ^ 2)
      ≤ (‖p ψ‖ ^ 2 + ∑ k, ‖D k ψ‖ ^ 2) - (‖p vac‖ ^ 2 + ∑ k, ‖D k vac‖ ^ 2) := by
  have : 0 ≤ ‖p ψ‖ ^ 2 + ∑ k, ‖D k ψ‖ ^ 2 := by positivity
  linarith

/-- **Someone pays.** If the whole truss is not below its vacuum, what a region R lacks is covered by the
    surplus of the rest. -/
theorem debt_is_covered {V : Type*} [Fintype V] [DecidableEq V] (e vac : V → ℝ)
    (whole : ∑ x, vac x ≤ ∑ x, e x) (R : Finset V) :
    ∑ x ∈ R, (vac x - e x) ≤ ∑ x ∈ Rᶜ, (e x - vac x) := by
  rw [← Finset.sum_add_sum_compl R vac, ← Finset.sum_add_sum_compl R e] at whole
  simp only [Finset.sum_sub_distrib]; linarith

end States

section Kicks

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

/-- Energy stored in the struts for displacements q and stiffness K. -/
noncomputable def stored (K : V → V → ℝ) (q : V → ℝ) : ℝ := (∑ x, ∑ y, K x y * q x * q y) / 2

/-- Force needed to hold node b. -/
def pull (K : V → V → ℝ) (b : V) (q : V → ℝ) : ℝ := ∑ y, K b y * q y

/-- Shifting node b by t costs t × force + ½ stiffness × t². -/
theorem kick (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (q : V → ℝ) (b : V) (t : ℝ) :
    stored K (q + Pi.single b t) - stored K q = t * pull K b q + K b b * t ^ 2 / 2 := by
  have e : ∑ x, ∑ y, K x y * (q + Pi.single b t : V → ℝ) x * (q + Pi.single b t : V → ℝ) y
      = ∑ x, ∑ y, K x y * q x * q y + t * (∑ x, K x b * q x) + t * (∑ y, K b y * q y)
        + K b b * t ^ 2 := by
    have s1 : ∀ x y, K x y * (q + Pi.single b t : V → ℝ) x * (q + Pi.single b t : V → ℝ) y
        = K x y * q x * q y + (K x y * q x) * (Pi.single b t : V → ℝ) y
          + (Pi.single b t : V → ℝ) x * (K x y * q y)
          + (Pi.single b t : V → ℝ) x * (K x y * (Pi.single b t : V → ℝ) y) := by
      intro x y; simp only [Pi.add_apply]; ring
    have h3 : ∑ x, ∑ y, (Pi.single b t : V → ℝ) x * (K x y * q y) = t * ∑ y, K b y * q y := by
      rw [Finset.sum_comm]; simp [Pi.single_apply, Finset.mul_sum]
    simp only [s1, Finset.sum_add_distrib, h3]
    simp only [Pi.single_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      reduceIte, ← Finset.sum_mul]
    ring
  have s : ∑ x, K x b * q x = ∑ y, K b y * q y := Finset.sum_congr rfl fun x _ => by rw [sym]
  rw [stored, stored, e, s, pull]; ring

/-- **The most energy any shift of one node can release**, on average, even when the shift is chosen from
    perfect news of the whole truss: mean square force over twice the stiffness. -/
theorem kick_floor (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (b : V) (stiff : 0 < K b b)
    (P : Ω → ℝ) (hP : ∀ i, 0 ≤ P i) (q : Ω → V → ℝ) (t : Ω → ℝ) :
    -((∑ i, P i * pull K b (q i) ^ 2) / (2 * K b b))
      ≤ ∑ i, P i * (stored K (q i + Pi.single b (t i)) - stored K (q i)) := by
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [kick K sym, mul_div_assoc, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (hP i)
  rw [neg_le_iff_add_nonneg]
  have : t i * pull K b (q i) + K b b * t i ^ 2 / 2 + pull K b (q i) ^ 2 / (2 * K b b)
      = (K b b * t i + pull K b (q i)) ^ 2 / (2 * K b b) := by field_simp; ring
  rw [this]; positivity

/-- **The price of news.** For a shift θ × message m, the mean energy change is a parabola in θ. Its lowest
    point is −(mean of m × force)² / (2 × mean m² × stiffness). -/
theorem news_price (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (b : V) (stiff : 0 < K b b)
    (P : Ω → ℝ) (q : Ω → V → ℝ) (m : Ω → ℝ) (hm : 0 < ∑ i, P i * m i ^ 2) :
    IsLeast (Set.range fun θ : ℝ => ∑ i, P i * (stored K (q i + Pi.single b (θ * m i)) - stored K (q i)))
      (-((∑ i, P i * (m i * pull K b (q i))) ^ 2 / (2 * (∑ i, P i * m i ^ 2) * K b b))) := by
  set C := ∑ i, P i * (m i * pull K b (q i)) with hC
  set M := ∑ i, P i * m i ^ 2 with hM
  have e : ∀ θ : ℝ, ∑ i, P i * (stored K (q i + Pi.single b (θ * m i)) - stored K (q i))
      = θ * C + K b b * M * θ ^ 2 / 2 := by
    intro θ
    rw [hC, hM, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [kick K sym]; ring
  constructor
  · refine ⟨-C / (K b b * M), ?_⟩
    simp only [e]; field_simp; ring
  · rintro _ ⟨θ, rfl⟩
    simp only [e]
    rw [neg_le_iff_add_nonneg]
    have : θ * C + K b b * M * θ ^ 2 / 2 + C ^ 2 / (2 * M * K b b)
        = (K b b * M * θ + C) ^ 2 / (2 * M * K b b) := by field_simp; ring
    rw [this]; positivity

/-- **No news, no gain.** The same shift every time costs energy if the mean force is zero. -/
theorem no_news_no_gain (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (b : V) (stiff : 0 ≤ K b b)
    (P : Ω → ℝ) (hP : ∀ i, 0 ≤ P i) (q : Ω → V → ℝ) (still : ∑ i, P i * pull K b (q i) = 0) (t : ℝ) :
    0 ≤ ∑ i, P i * (stored K (q i + Pi.single b t) - stored K (q i)) := by
  have e : ∑ i, P i * (stored K (q i + Pi.single b t) - stored K (q i))
      = t * ∑ i, P i * pull K b (q i) + ∑ i, P i * (K b b * t ^ 2 / 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [kick K sym]; ring
  rw [e, still, mul_zero, zero_add]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (by positivity)

end Kicks

section Struts

variable {Ω : Type*} [Fintype Ω]

/-- Mean energy of a strut of weight w between two nodes with displacements a and b. -/
noncomputable def strutCost (w : ℝ) (P a b : Ω → ℝ) : ℝ := ∑ i, P i * (w * (a i - b i) ^ 2 / 2)

/-- The price of a strut falls as the correlation of its two ends rises. -/
theorem strut_cost_eq (w : ℝ) (P a b : Ω → ℝ) :
    strutCost w P a b
      = w / 2 * (∑ i, P i * a i ^ 2 + ∑ i, P i * b i ^ 2 - 2 * ∑ i, P i * (a i * b i)) := by
  rw [strutCost, Finset.mul_sum _ _ (2 : ℝ), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A new strut never releases energy.** -/
theorem new_strut_costs (w : ℝ) (hw : 0 ≤ w) (P a b : Ω → ℝ) (hP : ∀ i, 0 ≤ P i) :
    0 ≤ strutCost w P a b :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (by positivity)

/-- **A strut is free exactly when its two ends always agree.** -/
theorem free_strut_iff (w : ℝ) (hw : 0 < w) (P a b : Ω → ℝ) (hP : ∀ i, 0 < P i) :
    strutCost w P a b = 0 ↔ a = b := by
  rw [strutCost, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hP i).le (by positivity)]
  constructor
  · intro h; funext i
    have := h i (Finset.mem_univ i)
    have hp := (hP i).ne'
    have : (a i - b i) ^ 2 = 0 := by simpa [hp, hw.ne'] using this
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  · rintro rfl i _; simp

end Struts

/-- **A wormhole's bill.** Exotic energy −c⁴r/G, held by n nodes that each go at most κ Planck energies below
    the vacuum, needs at least r/(κℓ_P) nodes. -/
theorem wormhole_bill (K : Consts) (r κ : ℝ) (n : ℕ) (e : Fin n → ℝ) (floor : ∀ i, -(κ * Ep K) ≤ e i)
    (need : ∑ i, e i ≤ -(K.c ^ 4 * r / K.G)) : r ≤ κ * n * lp K := by
  have hc := K.c_pos; have hG := K.G_pos
  have low : -(n * (κ * Ep K)) ≤ ∑ i, e i := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => floor i
    simpa using this
  have h : K.c ^ 4 / K.G * r ≤ K.c ^ 4 / K.G * (κ * n * lp K) := by
    have e1 : n * (κ * Ep K) = K.c ^ 4 / K.G * (κ * n * lp K) := by unfold Ep; ring
    have e2 : K.c ^ 4 * r / K.G = K.c ^ 4 / K.G * r := by ring
    linarith
  exact le_of_mul_le_mul_left h (by positivity)

/-- **Two black holes' worth.** The exotic energy c⁴r/G of a wormhole is exactly twice the energy Mc² of a
    black hole of the same radius, r = 2GM/c². -/
theorem bill_is_two_black_holes (K : Consts) (M r : ℝ) (hole : r = 2 * K.G * M / K.c ^ 2) :
    K.c ^ 4 * r / K.G = 2 * (M * K.c ^ 2) := by
  have hc := K.c_pos.ne'; have hG := K.G_pos.ne'
  rw [hole]; field_simp

end QTS

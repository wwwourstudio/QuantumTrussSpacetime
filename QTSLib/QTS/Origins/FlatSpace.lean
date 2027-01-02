/-
  QTS · Flat space closes up
  Blocks that go once round a triangle in flat spacetime leave nothing missing.
  Section §105 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.HeavyPairs

open Real

namespace QTS

/-! ## §105 Flat space closes up

* Corners that go once round a point turn by 2π in an ordinary plane, and by 0 in a plane that holds time: `turns_close`,
  `boosts_close_around`. Going round means only that they cover the plane and do not overlap.
* A block's angle is the turn seen in the plane across the triangle: `angle_is_turn`.
* So a flat truss has no curvature: `flat_truss_has_no_curvature` with time, `flat_space_has_no_curvature` without.
  `flat_ring` is an example with nothing left to assume.

What is assumed. The blocks around the triangle do not overlap and fill the space round a point of it (`Surrounds`), and each
block is real. The converse, that nothing missing means flat, is not proved. -/

namespace SpacetimeGravity.FlatSpace
open FullGravity Filter Topology

section Plane

/-- The side of A on which B lies: positive when B is less than half a turn on from A. -/
def side (A B : ℝ × ℝ) : ℝ := A.1 * B.2 - A.2 * B.1

/-- How two directions of the plane meet. With σ = 1 the plane is ordinary, with σ = −1 it holds time. -/
def meet (σ : ℝ) (A B : ℝ × ℝ) : ℝ := A.1 * B.1 + σ * (A.2 * B.2)

/-- The open corner between two directions. -/
def Inside (A B p : ℝ × ℝ) : Prop := ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ p = s • A + t • B

/-- The closed corner between two directions. -/
def Within (A B p : ℝ × ℝ) : Prop := ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ p = s • A + t • B

/-- Corners that go once round a point: each is thinner than half a turn and not flat, no two overlap, and together
    they cover the plane. No order, and no sum of angles, is assumed. -/
structure OnceRound {ι : Type*} (A B : ι → ℝ × ℝ) : Prop where
  thick : ∀ i, side (A i) (B i) ≠ 0
  apart : ∀ i j, i ≠ j → ∀ p, Inside (A i) (B i) p → ¬ Inside (A j) (B j) p
  cover : ∀ p, ∃ i, Within (A i) (B i) p

theorem inside_iff {A B : ℝ × ℝ} (h : 0 < side A B) (p : ℝ × ℝ) : Inside A B p ↔ 0 < side A p ∧ 0 < side p B := by
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    have e1 : side A (s • A + t • B) = t * side A B := by simp [side]; ring
    have e2 : side (s • A + t • B) B = s * side A B := by simp [side]; ring
    rw [e1, e2]; exact ⟨mul_pos ht h, mul_pos hs h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨side p B / side A B, side A p / side A B, div_pos h2 h, div_pos h1 h, ?_⟩
    have := h.ne'
    ext <;> simp <;> field_simp <;> simp [side] <;> ring

theorem within_iff {A B : ℝ × ℝ} (h : 0 < side A B) (p : ℝ × ℝ) : Within A B p ↔ 0 ≤ side A p ∧ 0 ≤ side p B := by
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    have e1 : side A (s • A + t • B) = t * side A B := by simp [side]; ring
    have e2 : side (s • A + t • B) B = s * side A B := by simp [side]; ring
    rw [e1, e2]; exact ⟨mul_nonneg ht h.le, mul_nonneg hs h.le⟩
  · rintro ⟨h1, h2⟩
    refine ⟨side p B / side A B, side A p / side A B, div_nonneg h2 h.le, div_nonneg h1 h.le, ?_⟩
    have := h.ne'
    ext <;> simp <;> field_simp <;> simp [side] <;> ring

theorem side_swap (A B : ℝ × ℝ) : side B A = -side A B := by simp [side]; ring

theorem meet_swap (σ : ℝ) (A B : ℝ × ℝ) : meet σ B A = meet σ A B := by simp [meet]; ring

theorem inside_swap (A B p : ℝ × ℝ) : Inside B A p ↔ Inside A B p :=
  ⟨fun ⟨s, t, hs, ht, e⟩ => ⟨t, s, ht, hs, by rw [e, add_comm]⟩,
    fun ⟨s, t, hs, ht, e⟩ => ⟨t, s, ht, hs, by rw [e, add_comm]⟩⟩

theorem within_swap (A B p : ℝ × ℝ) : Within B A p ↔ Within A B p :=
  ⟨fun ⟨s, t, hs, ht, e⟩ => ⟨t, s, ht, hs, by rw [e, add_comm]⟩,
    fun ⟨s, t, hs, ht, e⟩ => ⟨t, s, ht, hs, by rw [e, add_comm]⟩⟩

/-- Corners once round a point can all be read the same way round. -/
theorem OnceRound.oriented {ι : Type*} {A B : ι → ℝ × ℝ} (h : OnceRound A B) :
    ∃ A' B' : ι → ℝ × ℝ, OnceRound A' B' ∧ (∀ i, 0 < side (A' i) (B' i)) ∧
      ∀ i, (A' i = A i ∧ B' i = B i) ∨ (A' i = B i ∧ B' i = A i) := by
  classical
  let A' : ι → ℝ × ℝ := fun i => if 0 < side (A i) (B i) then A i else B i
  let B' : ι → ℝ × ℝ := fun i => if 0 < side (A i) (B i) then B i else A i
  have c : ∀ i, (A' i = A i ∧ B' i = B i) ∨ (A' i = B i ∧ B' i = A i) := fun i => by
    by_cases p : 0 < side (A i) (B i) <;> simp [A', B', p]
  have hi : ∀ i p, Inside (A' i) (B' i) p ↔ Inside (A i) (B i) p := fun i p => by
    rcases c i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exact inside_swap _ _ _
  have hw : ∀ i p, Within (A' i) (B' i) p ↔ Within (A i) (B i) p := fun i p => by
    rcases c i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exact within_swap _ _ _
  have pos : ∀ i, 0 < side (A' i) (B' i) := fun i => by
    by_cases p : 0 < side (A i) (B i)
    · simp [A', B', p]
    · have := lt_of_le_of_ne (not_lt.mp p) (h.thick i)
      simp only [A', B', p, ite_false]; rw [side_swap]; linarith
  refine ⟨A', B', ⟨fun i => (pos i).ne', fun i j ij p => ?_, fun p => ?_⟩, pos, c⟩
  · rw [hi, hi]; exact h.apart i j ij p
  · obtain ⟨i, e⟩ := h.cover p
    exact ⟨i, (hw i p).mpr e⟩

/-- Every direction of the plane has an angle. -/
theorem has_angle (A : ℝ × ℝ) (h : A ≠ 0) : ∃ r θ : ℝ, 0 < r ∧ A = (r * cos θ, r * sin θ) := by
  refine ⟨‖(⟨A.1, A.2⟩ : ℂ)‖, Complex.arg ⟨A.1, A.2⟩, norm_pos_iff.mpr fun e => h ?_, ?_⟩
  · have := Complex.ext_iff.mp e
    exact Prod.ext this.1 this.2
  · rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

/-- **The library's `turn` is the ordinary angle of the plane.** Two directions at angles α and β, less than half a
    turn apart, turn by β − α. -/
theorem turn_is_angle (r s α β : ℝ) (hr : 0 < r) (hs : 0 < s) (h0 : α < β) (h1 : β < α + π) :
    turn (meet 1 (r * cos α, r * sin α) (r * cos α, r * sin α) * meet 1 (s * cos β, s * sin β) (s * cos β, s * sin β))
      (-meet 1 (r * cos α, r * sin α) (s * cos β, s * sin β)) = β - α := by
  have e1 : meet 1 (r * cos α, r * sin α) (r * cos α, r * sin α) *
      meet 1 (s * cos β, s * sin β) (s * cos β, s * sin β) = (r * s) ^ 2 := by
    have a := Real.sin_sq_add_cos_sq α
    have b := Real.sin_sq_add_cos_sq β
    have : ∀ t x : ℝ, t * cos x * (t * cos x) + 1 * (t * sin x * (t * sin x)) = t ^ 2 * (sin x ^ 2 + cos x ^ 2) :=
      fun t x => by ring
    simp only [meet, this, a, b]; ring
  have e2 : meet 1 (r * cos α, r * sin α) (s * cos β, s * sin β) = r * s * cos (β - α) := by
    simp only [meet, Real.cos_sub]; ring
  have rs := mul_pos hr hs
  have sp : 0 < sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have lt : (-(r * s * cos (β - α))) ^ 2 < (r * s) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (β - α)
    have : cos (β - α) ^ 2 < 1 := by nlinarith
    have := mul_lt_mul_of_pos_left this (pow_pos rs 2)
    linarith [this, mul_pow (r * s) (cos (β - α)) 2, neg_sq (r * s * cos (β - α))]
  rw [e1, e2, turn, ite_eq_right (not_lt.mpr (sq_nonneg _)), ite_eq_left lt, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq rs.le, neg_div, mul_div_cancel_left₀ _ rs.ne', Real.arcsin_neg, ← sub_eq_add_neg,
    ← Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_cos (by linarith) (by linarith)]

/-- **Turns in order.** Directions at angles θ₀ < θ₁ < … < θₙ = θ₀ + 2π, each less than half a turn from the next,
    turn by a full turn in all. -/
theorem turns_close_in_order (n : ℕ) (θ r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (up : ∀ i < n, θ i < θ (i + 1))
    (half : ∀ i < n, θ (i + 1) < θ i + π) (round : θ n = θ 0 + 2 * π) :
    let P : ℕ → ℝ × ℝ := fun i => (r i * cos (θ i), r i * sin (θ i))
    ∑ i ∈ Finset.range n, turn (meet 1 (P i) (P i) * meet 1 (P (i + 1)) (P (i + 1))) (-meet 1 (P i) (P (i + 1)))
      = 2 * π := by
  intro P
  rw [Finset.sum_congr rfl fun i hi => turn_is_angle (r i) (r (i + 1)) (θ i) (θ (i + 1)) (hr _) (hr _)
    (up i (Finset.mem_range.mp hi)) (half i (Finset.mem_range.mp hi)), Finset.sum_range_sub, round]
  ring

/-- How much of the circle a corner covers: its angle. The open corner and the closed one cover the same. -/
theorem corner_covers (A B : ℝ × ℝ) (h : 0 < side A B) (S : ℝ × ℝ → Prop) [DecidablePred S]
    (h1 : ∀ p, Inside A B p → S p) (h2 : ∀ p, S p → Within A B p) :
    IntervalIntegrable (fun t => if S (cos t, sin t) then (1 : ℝ) else 0) MeasureTheory.volume (-π) π ∧
    ∫ t in (-π)..π, (if S (cos t, sin t) then (1 : ℝ) else 0)
      = turn (meet 1 A A * meet 1 B B) (-meet 1 A B) := by
  have A0 : A ≠ 0 := fun e => by simp [e, side] at h
  have B0 : B ≠ 0 := fun e => by simp [e, side] at h
  obtain ⟨r, α, hr, rfl⟩ := has_angle A A0
  obtain ⟨s, β₀, hs, rfl⟩ := has_angle B B0
  obtain ⟨β, hβ, e1, e2⟩ : ∃ β ∈ Set.Ico α (α + 2 * π), cos β = cos β₀ ∧ sin β = sin β₀ := by
    refine ⟨toIcoMod Real.two_pi_pos α β₀, toIcoMod_mem_Ico _ _ _, ?_, ?_⟩ <;>
      rw [toIcoMod, zsmul_eq_mul]
    · exact Real.cos_sub_int_mul_two_pi _ _
    · exact Real.sin_sub_int_mul_two_pi _ _
  clear A0 B0
  rw [← e1, ← e2] at h ⊢
  rw [← e1, ← e2] at h1 h2
  have rs := mul_pos hr hs
  have e : ∀ r s α β : ℝ, side (r * cos α, r * sin α) (s * cos β, s * sin β) = r * s * sin (β - α) := fun _ _ _ _ => by
    simp only [side, Real.sin_sub]; ring
  have sp : 0 < sin (β - α) := by rw [e] at h; exact pos_of_mul_pos_right h rs.le
  have up : α < β := by
    rcases hβ.1.eq_or_lt with q | q
    · rw [q] at sp; simp at sp
    · exact q
  have lt : β < α + π := by
    by_contra q
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := β - α - π) (by linarith) (by linarith [hβ.2])
    rw [Real.sin_sub_pi] at this; linarith
  rw [turn_is_angle r s α β hr hs up lt]
  set f : ℝ → ℝ := fun t => if S (cos t, sin t) then (1 : ℝ) else 0 with hf
  have per : Function.Periodic f (2 * π) := fun t => by simp only [hf, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have e3 : ∀ t, side (r * cos α, r * sin α) (cos t, sin t) = r * sin (t - α) := fun t => by
    simpa using e r 1 α t
  have e4 : ∀ t, side (cos t, sin t) (s * cos β, s * sin β) = s * sin (β - t) := fun t => by
    simpa using e 1 s t β
  have one : ∀ t ∈ Set.Ioo α β, f t = 1 := fun t ht => by
    refine ite_eq_left (h1 _ ((inside_iff h _).mpr ?_))
    rw [e3, e4]
    exact ⟨mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])),
      mul_pos hs (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1]))⟩
  have zero : ∀ t ∈ Set.Ioo β (α + 2 * π), f t = 0 := fun t ht => by
    refine ite_eq_right fun q => ?_
    have q := (within_iff h _).mp (h2 _ q)
    rw [e3, e4] at q
    have q1 := nonneg_of_mul_nonneg_right q.1 hr
    have q2 := nonneg_of_mul_nonneg_right q.2 hs
    have t1 : t ≤ α + π := by
      by_contra c
      have := Real.sin_pos_of_pos_of_lt_pi (x := t - α - π) (by linarith) (by linarith [ht.2])
      rw [Real.sin_sub_pi] at this; linarith
    have := Real.sin_pos_of_pos_of_lt_pi (x := t - β) (by linarith [ht.1]) (by linarith [ht.1])
    have n : sin (β - t) = -sin (t - β) := by rw [← Real.sin_neg]; congr 1; ring
    linarith
  have i1 : IntervalIntegrable f MeasureTheory.volume α β :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr_uIoo fun t ht => by
      rw [Set.uIoo_of_le up.le] at ht; exact (one t ht).symm
  have up2 : β ≤ α + 2 * π := by linarith [hβ.2]
  have i2 : IntervalIntegrable f MeasureTheory.volume β (α + 2 * π) :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun t ht => by
      rw [Set.uIoo_of_le up2] at ht; exact (zero t ht).symm
  constructor
  · exact per.intervalIntegrable Real.two_pi_pos.ne' (i1.trans i2) _ _
  · have sh := per.intervalIntegral_add_eq (-π) α
    rw [show -π + 2 * π = π by ring] at sh
    have j1 : ∫ t in α..β, f t = ∫ _ in α..β, (1 : ℝ) := intervalIntegral.integral_congr_uIoo fun t ht => by
      rw [Set.uIoo_of_le up.le] at ht; exact one t ht
    have j2 : ∫ t in β..(α + 2 * π), f t = ∫ _ in β..(α + 2 * π), (0 : ℝ) :=
      intervalIntegral.integral_congr_uIoo fun t ht => by rw [Set.uIoo_of_le up2] at ht; exact zero t ht
    rw [sh, ← intervalIntegral.integral_add_adjacent_intervals i1 i2, j1, j2]
    simp

/-- **Angles once round a point add up to a full turn.** Corners that cover the plane without overlap have angles,
    by the library's own formula, that add up to exactly 2π. -/
theorem turns_close {ι : Type*} [Fintype ι] (A B : ι → ℝ × ℝ) (h : OnceRound A B) :
    ∑ i, turn (meet 1 (A i) (A i) * meet 1 (B i) (B i)) (-meet 1 (A i) (B i)) = 2 * π := by
  classical
  obtain ⟨A', B', h', pos, c⟩ := h.oriented
  have same : ∀ i, turn (meet 1 (A i) (A i) * meet 1 (B i) (B i)) (-meet 1 (A i) (B i))
      = turn (meet 1 (A' i) (A' i) * meet 1 (B' i) (B' i)) (-meet 1 (A' i) (B' i)) := fun i => by
    rcases c i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    rw [mul_comm, meet_swap _ (A i) (B i)]
  rw [Finset.sum_congr rfl fun i _ => same i]
  have io : ∀ A B p, Inside A B p → Within A B p := fun _ _ _ ⟨s, t, hs, ht, e⟩ => ⟨s, t, hs.le, ht.le, e⟩
  have o := fun i => corner_covers _ _ (pos i) (fun p => Inside (A' i) (B' i) p) (fun _ h => h) (io _ _)
  have k := fun i => corner_covers _ _ (pos i) (fun p => Within (A' i) (B' i) p) (io _ _) (fun _ h => h)
  have full : ∫ _ in (-π)..π, (1 : ℝ) = 2 * π := by simp; ring
  have le : (-π) ≤ π := by linarith [Real.pi_pos]
  apply le_antisymm
  · rw [← Finset.sum_congr rfl fun i _ => (o i).2, ← intervalIntegral.integral_finsetSum fun i _ => (o i).1, ← full]
    refine intervalIntegral.integral_mono_on le (by
        have := IntervalIntegrable.sum Finset.univ fun i _ => (o i).1
        rwa [Finset.sum_fn] at this)
      intervalIntegrable_const fun t _ => ?_
    by_cases e : ∃ i, Inside (A' i) (B' i) (cos t, sin t)
    · obtain ⟨i, hi⟩ := e
      rw [Finset.sum_eq_single i (fun j _ ne => ite_eq_right (h'.apart i j ne.symm _ hi)) (by simp)]
      simp [hi]
    · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun q => e ⟨i, q⟩]; norm_num
  · rw [← Finset.sum_congr rfl fun i _ => (k i).2, ← intervalIntegral.integral_finsetSum fun i _ => (k i).1, ← full]
    refine intervalIntegral.integral_mono_on le intervalIntegrable_const
      (by
        have := IntervalIntegrable.sum Finset.univ fun i _ => (k i).1
        rwa [Finset.sum_fn] at this) fun t _ => ?_
    obtain ⟨i, hi⟩ := h'.cover (cos t, sin t)
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i))
    · simp [hi]
    · split_ifs <;> norm_num

/-- Going once round, where one corner ends another starts. This is proved, not assumed. -/
theorem next_corner {ι : Type*} [Finite ι] (A B : ι → ℝ × ℝ) (h : OnceRound A B) (pos : ∀ i, 0 < side (A i) (B i))
    (i : ι) : ∃ j, ∃ c : ℝ, 0 < c ∧ B i = c • A j := by
  obtain ⟨j, hj⟩ : ∃ j, ∃ᶠ t in 𝓝[>] (0 : ℝ), Within (A j) (B j) (B i - t • A i) := by
    by_contra n
    push Not at n
    obtain ⟨t, ht⟩ := (eventually_all.mpr n).exists
    obtain ⟨j, e⟩ := h.cover (B i - t • A i)
    exact ht j e
  have hj' : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 ≤ side (A j) (B i - t • A i) ∧ 0 ≤ side (B i - t • A i) (B j) :=
    (hj.and_eventually self_mem_nhdsWithin).mono fun t ht => ⟨ht.2, (within_iff (pos j) _).mp ht.1⟩
  have lim : ∀ f : ℝ → ℝ, Continuous f → (∃ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f t) → 0 ≤ f 0 := fun f cf fr => by
    by_contra n
    have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < 0 :=
      (cf.continuousAt.eventually_lt continuousAt_const (not_le.mp n)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, a, b⟩ := (fr.and_eventually ev).exists
    linarith
  have a1 : 0 ≤ side (A j) (B i) := by
    simpa using lim (fun t => side (A j) (B i - t • A i)) (by unfold side; fun_prop) (hj'.mono fun t ht => ht.2.1)
  have a2 : 0 ≤ side (B i) (B j) := by
    simpa using lim (fun t => side (B i - t • A i) (B j)) (by unfold side; fun_prop) (hj'.mono fun t ht => ht.2.2)
  have pi := pos i
  have pj := pos j
  rcases a1.eq_or_lt with z | p
  · -- the end of i lies on the start of j
    obtain ⟨s, t, hs, ht, e⟩ := (within_iff pj (B i)).mpr ⟨a1, a2⟩
    have t0 : t = 0 := by
      have : side (A j) (B i) = t * side (A j) (B j) := by rw [e]; simp [side]; ring
      rw [← z] at this
      exact (mul_eq_zero.mp this.symm).resolve_right pj.ne'
    rw [t0, zero_smul, add_zero] at e
    refine ⟨j, s, hs.lt_of_ne fun q => ?_, e⟩
    rw [e, ← q] at pi; simp [side] at pi
  · exfalso
    rcases a2.eq_or_lt with z | q
    · obtain ⟨s, t, hs, ht, e⟩ := (within_iff pj (B i)).mpr ⟨a1, a2⟩
      have s0 : s = 0 := by
        have : side (B i) (B j) = s * side (A j) (B j) := by rw [e]; simp [side]; ring
        rw [← z] at this
        exact (mul_eq_zero.mp this.symm).resolve_right pj.ne'
      rw [s0, zero_smul, zero_add] at e
      obtain ⟨r, r0, _, r2⟩ := hj'.exists
      have e1 : side (A i) (B i) = t * side (A i) (B j) := by rw [e]; simp [side]; ring
      have e2 : side (B i - r • A i) (B j) = -(r * side (A i) (B j)) := by rw [e]; simp [side]; ring
      have : 0 < side (A i) (B j) := pos_of_mul_pos_right (e1 ▸ pi) ht
      have := mul_pos r0 this
      linarith
    · have ne : i ≠ j := fun e => by subst e; simp [side, mul_comm] at q
      have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < side (A j) (B i + t • A i) ∧ 0 < side (B i + t • A i) (B j) := by
        refine (eventually_mem_nhdsWithin).and (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
        have c1 : Continuous fun t : ℝ => side (A j) (B i + t • A i) := by unfold side; fun_prop
        have c2 : Continuous fun t : ℝ => side (B i + t • A i) (B j) := by unfold side; fun_prop
        exact (continuousAt_const.eventually_lt c1.continuousAt (by simpa using p)).and
          (continuousAt_const.eventually_lt c2.continuousAt (by simpa using q))
      obtain ⟨t, t0, h1, h2⟩ := ev.exists
      exact h.apart i j ne _ ⟨t, 1, t0, one_pos, by rw [one_smul, add_comm]⟩ ((inside_iff pj _).mpr ⟨h1, h2⟩)

/-- Two corners that end along the same direction are the same corner. -/
theorem same_end {ι : Type*} (A B : ι → ℝ × ℝ) (h : OnceRound A B) (pos : ∀ i, 0 < side (A i) (B i))
    (i j : ι) (c : ℝ) (hc : 0 < c) (e : B i = c • B j) : i = j := by
  by_contra ne
  have pj := pos j
  have p1 : 0 < side (A j) (B i) := by
    have : side (A j) (B i) = c * side (A j) (B j) := by rw [e]; simp [side]; ring
    rw [this]; exact mul_pos hc pj
  have p2 : 0 < side (A i) (B j) := by
    have : side (A i) (B i) = c * side (A i) (B j) := by rw [e]; simp [side]; ring
    exact pos_of_mul_pos_right (this ▸ pos i) hc.le
  have c1 : Continuous fun t : ℝ => side (A j) (B i + t • A i) := by unfold side; fun_prop
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < side (A j) (B i + t • A i) :=
    eventually_mem_nhdsWithin.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (continuousAt_const.eventually_lt c1.continuousAt (by simpa using p1)))
  obtain ⟨t, t0, h1⟩ := ev.exists
  refine h.apart i j ne _ ⟨t, 1, t0, one_pos, by rw [one_smul, add_comm]⟩ ((inside_iff pj _).mpr ⟨h1, ?_⟩)
  have : side (B i + t • A i) (B j) = t * side (A i) (B j) := by rw [e]; simp [side]; ring
  rw [this]; exact mul_pos t0 p2

/-- **Boosts once round a point add up to nothing.** The same corners in a plane that holds time: if they cover it
    without overlap, and no edge lies along light, their boosts cancel. -/
theorem boosts_close_around {ι : Type*} [Fintype ι] (A B : ι → ℝ × ℝ) (h : OnceRound A B)
    (hA : ∀ i, meet (-1) (A i) (A i) ≠ 0) (hB : ∀ i, meet (-1) (B i) (B i) ≠ 0) :
    ∑ i, turn (meet (-1) (A i) (A i) * meet (-1) (B i) (B i)) (meet (-1) (A i) (B i)) = 0 := by
  obtain ⟨A', B', h', pos, c⟩ := h.oriented
  have same : ∀ i, turn (meet (-1) (A i) (A i) * meet (-1) (B i) (B i)) (meet (-1) (A i) (B i))
      = turn (meet (-1) (A' i) (A' i) * meet (-1) (B' i) (B' i)) (meet (-1) (A' i) (B' i)) := fun i => by
    rcases c i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    rw [mul_comm, meet_swap _ (A i) (B i)]
  have hA' : ∀ i, meet (-1) (A' i) (A' i) ≠ 0 := fun i => by
    rcases c i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a]
    exacts [hA i, hB i]
  have hB' : ∀ i, meet (-1) (B' i) (B' i) ≠ 0 := fun i => by
    rcases c i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
    exacts [hB i, hA i]
  let L : ℝ × ℝ → ℝ := fun P => log |(P.1 + P.2) / (P.1 - P.2)| / 2
  have split : ∀ P : ℝ × ℝ, meet (-1) P P = (P.1 + P.2) * (P.1 - P.2) := fun P => by simp only [meet]; ring
  have each : ∀ i, turn (meet (-1) (A' i) (A' i) * meet (-1) (B' i) (B' i)) (meet (-1) (A' i) (B' i))
      = L (B' i) - L (A' i) := fun i => by
    have a := hA' i
    have b := hB' i
    rw [split] at a b
    have w := pos i
    simp only [side] at w
    rw [← boost_is_difference _ _ _ _ (left_ne_zero_of_mul a) (right_ne_zero_of_mul a) (left_ne_zero_of_mul b)
      (right_ne_zero_of_mul b) (by nlinarith), split, split]
    congr 1
    simp only [meet]; ring
  choose σ r hr e using next_corner A' B' h' pos
  have inj : Function.Injective σ := fun i j ij => by
    refine same_end A' B' h' pos i j (r i / r j) (div_pos (hr i) (hr j)) ?_
    rw [e i, e j, ij, smul_smul, div_mul_cancel₀ _ (hr j).ne']
  have L_ray : ∀ i, L (B' i) = L (A' (σ i)) := fun i => by
    simp only [L]
    rw [e i, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, ← mul_add, ← mul_sub,
      mul_div_mul_left _ _ (hr i).ne']
  rw [Finset.sum_congr rfl fun i _ => (same i).trans (each i), Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i _ => L_ray i, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj)) fun i => L (A' i)

end Plane

section Shadow

/-- The flat form of spacetime: `e` holds the sign of each direction. -/
def form (e x y : Fin 4 → ℝ) : ℝ := ∑ i, e i * x i * y i

/-- One direction of time and three of space. -/
def oneTime : Fin 4 → ℝ := ![-1, 1, 1, 1]

theorem form_symm (e x y : Fin 4 → ℝ) : form e x y = form e y x :=
  Finset.sum_congr rfl fun _ _ => by ring

theorem form_add (e x y z : Fin 4 → ℝ) : form e x (y + z) = form e x y + form e x z := by
  simp only [form, ← Finset.sum_add_distrib, Pi.add_apply]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem form_sub (e x y z : Fin 4 → ℝ) : form e x (y - z) = form e x y - form e x z := by
  simp only [form, ← Finset.sum_sub_distrib, Pi.sub_apply]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem form_smul (e x y : Fin 4 → ℝ) (r : ℝ) : form e x (r • y) = r * form e x y := by
  simp only [form, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem form_sum {ι : Type*} (S : Finset ι) (e x : Fin 4 → ℝ) (g : ι → ℝ) (y : ι → Fin 4 → ℝ) :
    form e x (∑ c ∈ S, g c • y c) = ∑ c ∈ S, g c * form e x (y c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [form]
  | insert a S h ih => rw [Finset.sum_insert h, Finset.sum_insert h, form_add, form_smul, ih]

theorem form_gap (e x y : Fin 4 → ℝ) : form e (x - y) (x - y) = form e x x + form e y y - 2 * form e x y := by
  rw [form_sub, form_symm e (x - y) x, form_symm e (x - y) y, form_sub, form_sub, form_symm e y x]; ring

/-- The table of a block at positions x, applied to a list of weights. -/
theorem table_weights (e : Fin 4 → ℝ) (x : Fin 5 → Fin 4 → ℝ) (s : Fin 5 → Fin 5 → ℝ)
    (hs : ∀ a b, s a b = form e (x a - x b) (x a - x b)) (g : Fin 5 → ℝ) (g0 : ℝ) (z : ∑ c, g c = 0) :
    (table s).mulVec (Fin.cons (g0 + ∑ c, g c * form e (x c) (x c) / 2) g) =
      Fin.cons 0 (fun d => g0 + form e (x d) (∑ c, g c • x c)) := by
  ext i
  refine Fin.cases ?_ (fun d => ?_) i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 5), table, z]
  · have : ∀ c, -s d c / 2 * g c = g c * form e (x d) (x c) - g c * form e (x c) (x c) / 2
        - form e (x d) (x d) / 2 * g c := fun c => by rw [hs, form_gap]; ring
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 5), table, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ, Fin.cons_zero, Fin.cons_succ, this, Finset.sum_sub_distrib, ← Finset.mul_sum, z, form_sum]
    ring

/-- Weights on the corners: their sum and the point they give. -/
def weigh (x : Fin 5 → Fin 4 → ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ × (Fin 4 → ℝ) where
  toFun g := (∑ c, g c, ∑ c, g c • x c)
  map_add' g h := by simp [Finset.sum_add_distrib, add_smul]
  map_smul' r g := by simp [Finset.mul_sum, Finset.smul_sum, mul_smul]

/-- A block with volume has corners that reach everywhere, each point in one way. -/
theorem weigh_bijective (e : Fin 4 → ℝ) (x : Fin 5 → Fin 4 → ℝ) (s : Fin 5 → Fin 5 → ℝ)
    (hs : ∀ a b, s a b = form e (x a - x b) (x a - x b)) (hd : (table s).det ≠ 0) :
    Function.Bijective (weigh x) := by
  have inj : Function.Injective (weigh x) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h1 : ∑ c, g c = 0 := congrArg Prod.fst hg
    have h2 : ∑ c, g c • x c = 0 := congrArg Prod.snd hg
    have t := table_weights e x s hs g 0 h1
    rw [h2] at t
    have z : (Fin.cons 0 (fun d => 0 + form e (x d) 0) : Fin 6 → ℝ) = 0 := by
      ext i; refine Fin.cases ?_ (fun d => ?_) i <;> simp [form]
    have := Matrix.eq_zero_of_mulVec_eq_zero hd (t.trans z)
    ext c
    simpa using congrFun this c.succ
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp inj⟩

/-- A wall read from positions: weights that give the direction square to wall a are the wall's minors. -/
theorem wall_from_normal (e : Fin 4 → ℝ) (x : Fin 5 → Fin 4 → ℝ) (s : Fin 5 → Fin 5 → ℝ)
    (hs : ∀ a b, s a b = form e (x a - x b) (x a - x b)) (a : Fin 5) (g : Fin 5 → ℝ) (κ : ℝ) (z : ∑ c, g c = 0)
    (hn : ∀ d, κ + form e (x d) (∑ c, g c • x c) = if d = a then 1 else 0) (c : Fin 5) :
    wall s c a = (table s).det * g c := by
  have t := table_weights e x s hs g κ z
  have r : (Fin.cons 0 (fun d => κ + form e (x d) (∑ c, g c • x c)) : Fin 6 → ℝ) = Pi.single a.succ 1 := by
    ext i
    refine Fin.cases ?_ (fun d => ?_) i
    · simp [(Fin.succ_ne_zero a).symm]
    · simp [hn, Pi.single_apply]
  rw [r] at t
  have k := congrArg (fun v => (table s).adjugate.mulVec v c.succ) t
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    Fin.cons_succ, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply] at k
  rw [wall, k]

/-- Two unit directions of spacetime, square to each other. The second is in space (σ = 1) or in time (σ = −1). -/
structure Frame (e : Fin 4 → ℝ) (σ : ℝ) (e₁ e₂ : Fin 4 → ℝ) : Prop where
  first : form e e₁ e₁ = 1
  second : form e e₂ e₂ = σ
  square : form e e₁ e₂ = 0

/-- The shadow of an arrow on the plane of two directions. -/
def shadow (e : Fin 4 → ℝ) (σ : ℝ) (e₁ e₂ v : Fin 4 → ℝ) : ℝ × ℝ := (form e e₁ v, σ * form e e₂ v)

theorem shadow_plane {e : Fin 4 → ℝ} {σ : ℝ} {e₁ e₂ : Fin 4 → ℝ} (f : Frame e σ e₁ e₂) (hσ : σ * σ = 1)
    (p : ℝ × ℝ) : shadow e σ e₁ e₂ (p.1 • e₁ + p.2 • e₂) = p := by
  ext
  · simp [shadow, form_add, form_smul, f.first, f.square]
  · simp only [shadow, form_add, form_smul, f.second, form_symm e e₂ e₁, f.square]
    linear_combination p.2 * hσ

theorem shadow_weights {ι : Type*} [Fintype ι] (e : Fin 4 → ℝ) (σ : ℝ) (e₁ e₂ : Fin 4 → ℝ) (x : ι → Fin 4 → ℝ)
    (o : Fin 4 → ℝ) (g : ι → ℝ) :
    shadow e σ e₁ e₂ (∑ c, g c • x c - (∑ c, g c) • o) = ∑ c, g c • shadow e σ e₁ e₂ (x c - o) := by
  have : ∑ c, g c • x c - (∑ c, g c) • o = ∑ c, g c • (x c - o) := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [this]
  ext
  · simp [shadow, form_sum, Prod.fst_sum]
  · simp only [shadow, form_sum, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Corners a and b of a block stand off a triangle that the plane sees end on, as the single point o. -/
def EndOn (e : Fin 4 → ℝ) (σ : ℝ) (e₁ e₂ : Fin 4 → ℝ) (x : Fin 5 → Fin 4 → ℝ) (o : Fin 4 → ℝ) (a b : Fin 5) : Prop :=
  ∀ d, d ≠ a → d ≠ b → shadow e σ e₁ e₂ (x d - o) = 0

theorem EndOn.sum {e : Fin 4 → ℝ} {σ : ℝ} {e₁ e₂ : Fin 4 → ℝ} {x : Fin 5 → Fin 4 → ℝ} {o : Fin 4 → ℝ} {a b : Fin 5}
    (h : EndOn e σ e₁ e₂ x o a b) (hab : a ≠ b) (g : Fin 5 → ℝ) :
    shadow e σ e₁ e₂ (∑ c, g c • x c - (∑ c, g c) • o) =
      g a • shadow e σ e₁ e₂ (x a - o) + g b • shadow e σ e₁ e₂ (x b - o) := by
  rw [shadow_weights]
  exact Finset.sum_eq_add a b hab (fun d _ hd => by rw [h d hd.1 hd.2, smul_zero]) (by simp) (by simp)

/-- Every direction of the plane is a mix of the two shadows. -/
theorem reach {e : Fin 4 → ℝ} {σ : ℝ} {e₁ e₂ : Fin 4 → ℝ} (f : Frame e σ e₁ e₂) (hσ : σ * σ = 1)
    {x : Fin 5 → Fin 4 → ℝ} {o : Fin 4 → ℝ} {a b : Fin 5} (h : EndOn e σ e₁ e₂ x o a b) (hab : a ≠ b)
    (bi : Function.Bijective (weigh x)) (p : ℝ × ℝ) :
    ∃ g : Fin 5 → ℝ, ∑ c, g c = 0 ∧ ∑ c, g c • x c = p.1 • e₁ + p.2 • e₂ ∧
      p = g a • shadow e σ e₁ e₂ (x a - o) + g b • shadow e σ e₁ e₂ (x b - o) := by
  obtain ⟨g, hg⟩ := bi.2 (0, p.1 • e₁ + p.2 • e₂)
  have h1 : ∑ c, g c = 0 := congrArg Prod.fst hg
  have h2 : ∑ c, g c • x c = p.1 • e₁ + p.2 • e₂ := congrArg Prod.snd hg
  refine ⟨g, h1, h2, ?_⟩
  rw [← h.sum hab g, h1, h2, zero_smul, sub_zero, shadow_plane f hσ]

theorem shadows_thick {e : Fin 4 → ℝ} {σ : ℝ} {e₁ e₂ : Fin 4 → ℝ} (f : Frame e σ e₁ e₂) (hσ : σ * σ = 1)
    {x : Fin 5 → Fin 4 → ℝ} {o : Fin 4 → ℝ} {a b : Fin 5} (h : EndOn e σ e₁ e₂ x o a b) (hab : a ≠ b)
    (bi : Function.Bijective (weigh x)) :
    side (shadow e σ e₁ e₂ (x a - o)) (shadow e σ e₁ e₂ (x b - o)) ≠ 0 := by
  obtain ⟨g, -, -, hg⟩ := reach f hσ h hab bi (1, 0)
  obtain ⟨k, -, -, hk⟩ := reach f hσ h hab bi (0, 1)
  generalize shadow e σ e₁ e₂ (x a - o) = A at *
  generalize shadow e σ e₁ e₂ (x b - o) = B at *
  intro z
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg Prod.snd hg
  have h3 := congrArg Prod.fst hk
  have h4 := congrArg Prod.snd hk
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 h3 h4
  have : (1 : ℝ) = (g a * k b - g b * k a) * side A B := by
    simp only [side]
    linear_combination (k a * A.2 + k b * B.2) * h1 + h4 - (k a * A.1 + k b * B.1) * h2
  rw [z, mul_zero] at this
  exact one_ne_zero this

/-- **Walls from shadows.** How two walls of a block meet is fixed by the shadows A and B of the two corners off the
    triangle they share. -/
theorem wall_shadow {e : Fin 4 → ℝ} {σ : ℝ} {e₁ e₂ : Fin 4 → ℝ} (f : Frame e σ e₁ e₂) (hσ : σ * σ = 1)
    {x : Fin 5 → Fin 4 → ℝ} {o : Fin 4 → ℝ} {a b : Fin 5} (h : EndOn e σ e₁ e₂ x o a b) (hab : a ≠ b)
    (s : Fin 5 → Fin 5 → ℝ) (hs : ∀ a b, s a b = form e (x a - x b) (x a - x b)) (hd : (table s).det ≠ 0) :
    let A := shadow e σ e₁ e₂ (x a - o)
    let B := shadow e σ e₁ e₂ (x b - o)
    wall s a a = (table s).det / side A B ^ 2 * (σ * meet σ B B) ∧
      wall s b a = (table s).det / side A B ^ 2 * (-σ * meet σ A B) := by
  intro A B
  have bi := weigh_bijective e x s hs hd
  have X : side A B ≠ 0 := shadows_thick f hσ h hab bi
  obtain ⟨g, h1, h2, h3⟩ := reach f hσ h hab bi (B.2 / side A B, -(σ * B.1) / side A B)
  have key : ∀ d, form e (x d - o) ((B.2 / side A B) • e₁ + (-(σ * B.1) / side A B) • e₂) =
      side (shadow e σ e₁ e₂ (x d - o)) B / side A B := fun d => by
    rw [form_add, form_smul, form_smul, form_symm e _ e₁, form_symm e _ e₂]
    simp only [side, shadow]; field_simp; ring
  have w := wall_from_normal e x s hs a g (-form e o (∑ c, g c • x c)) h1 fun d => by
    have : -form e o (∑ c, g c • x c) + form e (x d) (∑ c, g c • x c) = form e (x d - o) (∑ c, g c • x c) := by
      rw [form_symm e (x d - o), form_sub, form_symm e _ o, form_symm e _ (x d)]; ring
    rw [this, h2, key]
    by_cases da : d = a
    · subst da; simp only [ite_true]; exact div_self X
    · rw [ite_eq_right da]
      by_cases db : d = b
      · subst db
        have : side B B = 0 := by simp only [side]; ring
        rw [show shadow e σ e₁ e₂ (x d - o) = B from rfl, this, zero_div]
      · rw [h d da db]; simp [side]
  have g1 := congrArg Prod.fst h3
  have g2 := congrArg Prod.snd h3
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at g1 g2
  change B.2 / side A B = g a * A.1 + g b * B.1 at g1
  change -(σ * B.1) / side A B = g a * A.2 + g b * B.2 at g2
  rw [div_eq_iff X] at g1 g2
  have ga : g a = σ * meet σ B B / side A B ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 X)]
    simp only [meet]
    rw [show g a * side A B ^ 2 = (g a * A.1 + g b * B.1) * side A B * B.2 - (g a * A.2 + g b * B.2) * side A B * B.1
      by simp only [side]; ring, ← g1, ← g2]
    linear_combination (-B.2 * B.2) * hσ
  have gb : g b = -σ * meet σ A B / side A B ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 X)]
    simp only [meet]
    rw [show g b * side A B ^ 2 = (g a * A.2 + g b * B.2) * side A B * A.1 - (g a * A.1 + g b * B.1) * side A B * A.2
      by simp only [side]; ring, ← g1, ← g2]
    linear_combination (A.2 * B.2) * hσ
  rw [w, w, ga, gb]
  exact ⟨by ring, by ring⟩

/-- Both walls and how they meet, from the two shadows. -/
theorem walls_shadow {e : Fin 4 → ℝ} {σ : ℝ} {e₁ e₂ : Fin 4 → ℝ} (f : Frame e σ e₁ e₂) (hσ : σ * σ = 1)
    {x : Fin 5 → Fin 4 → ℝ} {o : Fin 4 → ℝ} {a b : Fin 5} (h : EndOn e σ e₁ e₂ x o a b) (hab : a ≠ b)
    (s : Fin 5 → Fin 5 → ℝ) (hs : ∀ a b, s a b = form e (x a - x b) (x a - x b)) (hd : (table s).det ≠ 0) :
    let A := shadow e σ e₁ e₂ (x a - o)
    let B := shadow e σ e₁ e₂ (x b - o)
    wall s a a = (table s).det / side A B ^ 2 * (σ * meet σ B B) ∧
      wall s b b = (table s).det / side A B ^ 2 * (σ * meet σ A A) ∧
      wall s a b = (table s).det / side A B ^ 2 * (-σ * meet σ A B) := by
  intro A B
  obtain ⟨h1, -⟩ := wall_shadow f hσ h hab s hs hd
  obtain ⟨h2, h3⟩ := wall_shadow f hσ (fun d db da => h d da db : EndOn e σ e₁ e₂ x o b a) hab.symm s hs hd
  rw [side_swap, neg_sq] at h2 h3
  rw [meet_swap] at h3
  exact ⟨h1, h2, h3⟩

theorem turn_scale (k p w : ℝ) (hk : 0 < k) : turn (k ^ 2 * p) (k * w) = turn p w := by
  have k2 := pow_pos hk 2
  have r : k * w / √|k ^ 2 * p| = w / √|p| := by
    rw [abs_mul, abs_of_pos k2, Real.sqrt_mul k2.le, Real.sqrt_sq hk.le, mul_div_mul_left _ _ hk.ne']
  have c1 : k ^ 2 * p < 0 ↔ p < 0 := by
    rw [← neg_pos, ← neg_pos (a := p), ← mul_neg, mul_pos_iff_of_pos_left k2]
  have c2 : (k * w) ^ 2 < k ^ 2 * p ↔ w ^ 2 < p := by rw [mul_pow, mul_lt_mul_iff_right₀ k2]
  have c3 : 0 < k * w ↔ 0 < w := mul_pos_iff_of_pos_left hk
  simp only [turn, r, c1, c2, c3]

theorem turn_walls (d X a b m σ : ℝ) (hd : 0 < d) (hX : X ≠ 0) (hσ : σ * σ = 1) :
    turn (d / X ^ 2 * (σ * b) * (d / X ^ 2 * (σ * a))) (d / X ^ 2 * (-σ * m)) = turn (a * b) (-σ * m) := by
  rw [← turn_scale (d / X ^ 2) (a * b) _ (div_pos hd (by positivity))]
  congr 1
  linear_combination (d / X ^ 2) ^ 2 * (a * b) * hσ

theorem det_of_room (s : Fin 5 → Fin 5 → ℝ) (hv : room s < 0) : ∃ d : ℝ, 0 < d ∧ (table s).det = d :=
  ⟨-room s, neg_pos.mpr hv, by rw [room_eq, neg_neg]⟩

/-- **The angle of a block is the turn of its shadow.** Look at a block of flat spacetime along the triangle that two
    of its walls share. The walls are then two rays from a point, A and B, and the block's `angle` is the turn from
    one to the other: an ordinary angle when the plane holds no time (σ = 1), a boost when it does (σ = −1). -/
theorem angle_is_turn {e : Fin 4 → ℝ} {σ : ℝ} {e₁ e₂ : Fin 4 → ℝ} (f : Frame e σ e₁ e₂) (hσ : σ * σ = 1)
    {x : Fin 5 → Fin 4 → ℝ} {o : Fin 4 → ℝ} {a b : Fin 5} (h : EndOn e σ e₁ e₂ x o a b) (hab : a ≠ b)
    (s : Fin 5 → Fin 5 → ℝ) (hs : ∀ a b, s a b = form e (x a - x b) (x a - x b)) (hv : room s < 0) :
    let A := shadow e σ e₁ e₂ (x a - o)
    let B := shadow e σ e₁ e₂ (x b - o)
    angle s a b = turn (meet σ A A * meet σ B B) (-σ * meet σ A B) := by
  obtain ⟨d, hd, e0⟩ := det_of_room s hv
  have ne : (table s).det ≠ 0 := by rw [e0]; exact hd.ne'
  have X := shadows_thick f hσ h hab (weigh_bijective e x s hs ne)
  obtain ⟨h1, h2, h3⟩ := walls_shadow f hσ h hab s hs ne
  refine Eq.trans ?_ (turn_walls _ _ _ _ _ σ hd X hσ)
  rw [angle, h1, h2, h3, e0]
end Shadow

section Flat
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- The strut numbers of nodes placed at positions X in flat spacetime. -/
def flatStruts (e : Fin 4 → ℝ) (X : V → Fin 4 → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => form e (X x - X y) (X x - X y), fun x y => by
    show form e (X x - X y) (X x - X y) = form e (X y - X x) (X y - X x)
    rw [form_gap, form_gap, form_symm e (X y) (X x)]; ring⟩

theorem flat_gap (e : Fin 4 → ℝ) (X : V → Fin 4 → ℝ) (x y : V) :
    gap (flatStruts e X) x y = form e (X x - X y) (X x - X y) := by
  by_cases h : x = y
  · subst h; simp [gap, form]
  · simp [gap, h, flatStruts]

/-- The room one block fills. -/
def fills (B : C → Fin 5 ↪ V) (X : V → Fin 4 → ℝ) (c : C) : Set (Fin 4 → ℝ) :=
  convexHull ℝ (Set.range fun a => X (B c a))

/-- The blocks that have the triangle T go once round it: no two of them overlap, and near some point within the
    triangle they fill all of spacetime. Nothing is said about angles. -/
structure Surrounds (B : C → Fin 5 ↪ V) (X : V → Fin 4 → ℝ) (T : Finset V) : Prop where
  apart : ∀ c c', c ≠ c' → T ⊆ Finset.univ.map (B c) → T ⊆ Finset.univ.map (B c') →
    Disjoint (interior (fills B X c)) (interior (fills B X c'))
  cover : ∃ w : V → ℝ, (∀ v ∈ T, 0 < w v) ∧ ∑ v ∈ T, w v = 1 ∧
    (⋃ c ∈ {c | T ⊆ Finset.univ.map (B c)}, fills B X c) ∈ 𝓝 (∑ v ∈ T, w v • X v)

/-- A point that gives weight to every corner of a block lies inside it. -/
theorem weights_inside (x : Fin 5 → Fin 4 → ℝ) (bi : Function.Bijective (weigh x)) (w : Fin 5 → ℝ)
    (pos : ∀ a, 0 < w a) (one : ∑ a, w a = 1) :
    ∑ a, w a • x a ∈ interior (convexHull ℝ (Set.range x)) := by
  let E := LinearEquiv.ofBijective (weigh x) bi
  have cE : Continuous fun y : Fin 4 → ℝ => E.symm (1, y) :=
    (LinearMap.continuous_of_finiteDimensional E.symm.toLinearMap).comp (by fun_prop)
  have at0 : E.symm (1, ∑ a, w a • x a) = w := by
    rw [LinearEquiv.symm_apply_eq]
    exact Prod.ext one.symm rfl
  rw [mem_interior_iff_mem_nhds]
  have ev : ∀ᶠ y in 𝓝 (∑ a, w a • x a), ∀ a, 0 < E.symm (1, y) a := eventually_all.mpr fun a =>
    continuousAt_const.eventually_lt ((continuous_apply a).comp cE).continuousAt (by simpa [at0] using pos a)
  filter_upwards [ev] with y hy
  have k : weigh x (E.symm (1, y)) = (1, y) := E.apply_symm_apply _
  have k1 : ∑ a, E.symm (1, y) a = 1 := congrArg Prod.fst k
  have k2 : ∑ a, E.symm (1, y) a • x a = y := congrArg Prod.snd k
  rw [← k2]
  exact (convex_convexHull ℝ _).sum_mem (fun a _ => (hy a).le) k1 fun a _ => subset_convexHull ℝ _ ⟨a, rfl⟩

/-- A block that has all three corners of a triangle has two corners over. -/
theorem two_over (B : C → Fin 5 ↪ V) (T : Finset V) (three : T.card = 3) (c : C) (h : T ⊆ Finset.univ.map (B c)) :
    ∃ a b, a ≠ b ∧ tri B c a b = T := by
  classical
  let S : Finset (Fin 5) := Finset.univ.filter fun a => B c a ∈ T
  have hS : S.map (B c) = T := by
    ext v
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hv
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (h hv)
      exact ⟨a, hv, rfl⟩
  have cS : Sᶜ.card = 2 := by
    rw [Finset.card_compl, ← Finset.card_map (B c), hS, three]; rfl
  obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.mp cS
  refine ⟨a, b, hab, ?_⟩
  rw [tri, ← e, ← hS]
  congr 1
  ext; simp

theorem tri_mem (B : C → Fin 5 ↪ V) (c : C) (a b d : Fin 5) : B c d ∈ tri B c a b ↔ d ≠ a ∧ d ≠ b := by
  simp [tri]

theorem tri_has {B : C → Fin 5 ↪ V} {c : C} {a b : Fin 5} {T : Finset V} (h : tri B c a b = T) {d : Fin 5}
    (h1 : d ≠ a) (h2 : d ≠ b) : B c d ∈ T := by
  rw [← h]; exact (tri_mem B c a b d).mpr ⟨h1, h2⟩

theorem tri_sub (B : C → Fin 5 ↪ V) (c : C) (a b : Fin 5) : tri B c a b ⊆ Finset.univ.map (B c) :=
  Finset.map_subset_map.mpr (Finset.subset_univ _)

/-- The angles around a triangle, one for each block that has it. -/
theorem angles_around (B : C → Fin 5 ↪ V) (T : Finset V) (F : C → Fin 5 → Fin 5 → ℝ)
    (sym : ∀ c a b, F c a b = F c b a) [Fintype {c // T ⊆ Finset.univ.map (B c)}]
    (α β : {c // T ⊆ Finset.univ.map (B c)} → Fin 5)
    (h : ∀ c, α c ≠ β c ∧ tri B c.1 (α c) (β c) = T) :
    (∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = T then F c a b else 0) / 2 = ∑ c, F c.1 (α c) (β c) := by
  classical
  have out : ∀ c, ¬ T ⊆ Finset.univ.map (B c) →
      ∑ a, ∑ b, (if a ≠ b ∧ tri B c a b = T then F c a b else 0) = 0 := fun c hc =>
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ite_eq_right fun q =>
      hc (by rw [← q.2]; exact tri_sub B c a b)
  have inn : ∀ c : {c // T ⊆ Finset.univ.map (B c)},
      ∑ a, ∑ b, (if a ≠ b ∧ tri B c.1 a b = T then F c.1 a b else 0) = 2 * F c.1 (α c) (β c) := fun c => by
    obtain ⟨ne, e⟩ := h c
    have iff : ∀ a b, (a ≠ b ∧ tri B c.1 a b = T) ↔ (a = α c ∧ b = β c) ∨ (a = β c ∧ b = α c) := fun a b => by
      constructor
      · rintro ⟨ab, q⟩
        have m : ∀ d, (d ≠ a ∧ d ≠ b) ↔ (d ≠ α c ∧ d ≠ β c) := fun d => by
          rw [← tri_mem B c.1, ← tri_mem B c.1, q, e]
        have ma := m a
        have mb := m b
        simp only [ne_eq, not_true_eq_false, false_and, and_false, false_iff, not_and_or, not_not] at ma mb
        rcases ma with x | x <;> rcases mb with y | y
        · exact absurd (x.trans y.symm) ab
        · exact Or.inl ⟨x, y⟩
        · exact Or.inr ⟨x, y⟩
        · exact absurd (x.trans y.symm) ab
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨ne, e⟩
        · refine ⟨ne.symm, ?_⟩
          refine Eq.trans ?_ e
          rw [tri, tri, Finset.pair_comm]
    simp only [iff]
    rw [Finset.sum_eq_add (α c) (β c) ne]
    · rw [Finset.sum_eq_single (β c), Finset.sum_eq_single (α c)]
      · simp [sym c.1 (β c) (α c)]; ring
      · intro b _ hb; simp [hb, ne.symm]
      · simp
      · intro b _ hb; simp [hb, ne]
      · simp
    · intro a _ ha; simp [ha.1, ha.2]
    · simp
    · simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun c => T ⊆ Finset.univ.map (B c)))
    (fun c _ hc => out c (by simpa using hc)),
    Finset.sum_subtype (p := fun c => T ⊆ Finset.univ.map (B c)) _ (by simp)
      (fun c => ∑ a, ∑ b, (if a ≠ b ∧ tri B c a b = T then F c a b else 0)),
    Finset.sum_congr rfl fun c _ => inn c, ← Finset.mul_sum]
  ring

/-- **Blocks around a triangle cast shadows once round a point.** Seen along the triangle, blocks that surround it
    become corners that cover the plane without overlap. -/
theorem shadows_go_round {e : Fin 4 → ℝ} {σ : ℝ} {e₁ e₂ : Fin 4 → ℝ} (f : Frame e σ e₁ e₂) (hσ : σ * σ = 1)
    (B : C → Fin 5 ↪ V) (X : V → Fin 4 → ℝ) (T : Finset V) (h : Surrounds B X T) (o : Fin 4 → ℝ)
    (flat : ∀ v ∈ T, shadow e σ e₁ e₂ (X v - o) = 0)
    (bi : ∀ c, T ⊆ Finset.univ.map (B c) → Function.Bijective (weigh fun a => X (B c a)))
    (α β : {c // T ⊆ Finset.univ.map (B c)} → Fin 5)
    (ht : ∀ c, α c ≠ β c ∧ tri B c.1 (α c) (β c) = T) :
    OnceRound (fun c => shadow e σ e₁ e₂ (X (B c.1 (α c)) - o)) (fun c => shadow e σ e₁ e₂ (X (B c.1 (β c)) - o)) := by
  obtain ⟨w, wp, w1, near⟩ := h.cover
  have eo : ∀ c, EndOn e σ e₁ e₂ (fun a => X (B c.1 a)) o (α c) (β c) := fun c d h1 h2 =>
    flat _ (tri_has (ht c).2 h1 h2)
  have thick := fun c => shadows_thick f hσ (eo c) (ht c).1 (bi c.1 c.2)
  -- a small step from the triangle into the corner of a block goes inside that block
  have enters : ∀ c p, Inside (shadow e σ e₁ e₂ (X (B c.1 (α c)) - o)) (shadow e σ e₁ e₂ (X (B c.1 (β c)) - o)) p →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ v ∈ T, w v • X v + t • (p.1 • e₁ + p.2 • e₂) ∈ interior (fills B X c.1) := by
    rintro c p ⟨s, r, hs, hr, hp⟩
    obtain ⟨g, g0, g1, g2⟩ := reach f hσ (eo c) (ht c).1 (bi c.1 c.2) p
    have th := thick c
    have ga : g (α c) = s := by
      have k := congrArg (fun q => side q (shadow e σ e₁ e₂ (X (B c.1 (β c)) - o))) (g2.symm.trans hp)
      refine mul_right_cancel₀ th ?_
      simp only [side, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at k ⊢
      linear_combination k
    have gb : g (β c) = r := by
      have k := congrArg (fun q => side (shadow e σ e₁ e₂ (X (B c.1 (α c)) - o)) q) (g2.symm.trans hp)
      refine mul_right_cancel₀ th ?_
      simp only [side, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at k ⊢
      linear_combination k
    let μ : Fin 5 → ℝ := fun a => if a ≠ α c ∧ a ≠ β c then w (B c.1 a) else 0
    have sumT : ∀ {M : Type} [AddCommMonoid M] (F : V → M),
        ∑ v ∈ T, F v = ∑ a, if a ≠ α c ∧ a ≠ β c then F (B c.1 a) else 0 := fun F => by
      have k : ∑ v ∈ T, F v = ∑ v ∈ tri B c.1 (α c) (β c), F v := Finset.sum_congr (ht c).2.symm fun _ _ => rfl
      rw [k, tri, Finset.sum_map]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext; simp
    have μ1 : ∑ a, μ a = 1 := by rw [← w1, sumT]
    have μx : ∑ a, μ a • X (B c.1 a) = ∑ v ∈ T, w v • X v := by
      rw [sumT]; exact Finset.sum_congr rfl fun a _ => by simp only [μ, ite_smul, zero_smul]
    have pos : ∀ a, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < μ a + t * g a := fun a => by
      by_cases q : a ≠ α c ∧ a ≠ β c
      · have : 0 < μ a := by
          simp only [μ]; rw [ite_eq_left q]
          exact wp _ (tri_has (ht c).2 q.1 q.2)
        exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (continuousAt_const.eventually_lt
          (f := fun _ => (0 : ℝ)) (g := fun t => μ a + t * g a) (by fun_prop) (by simpa using this))
      · have z : μ a = 0 := ite_eq_right q
        have : 0 < g a := by
          rw [not_and_or, not_not, not_not] at q
          rcases q with q | q
          · rw [q, ga]; exact hs
          · rw [q, gb]; exact hr
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [z, zero_add]; exact mul_pos ht this
    filter_upwards [eventually_all.mpr pos] with t hpos
    have k := weights_inside _ (bi c.1 c.2) (fun a => μ a + t * g a) hpos
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, μ1, g0, mul_zero, add_zero])
    have e1 : ∑ a, (μ a + t * g a) • X (B c.1 a) = ∑ v ∈ T, w v • X v + t • (p.1 • e₁ + p.2 • e₂) := by
      rw [← μx, ← g1, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [add_smul, mul_smul]
    rw [← e1]; exact k
  refine ⟨thick, fun c c' ne p h1 h2 => ?_, fun p => ?_⟩
  · obtain ⟨t, a, b⟩ := ((enters c p h1).and (enters c' p h2)).exists
    exact Set.disjoint_left.mp (h.apart c.1 c'.1 (fun q => ne (Subtype.ext q)) c.2 c'.2) a b
  · have cont : Tendsto (fun t : ℝ => ∑ v ∈ T, w v • X v + t • (p.1 • e₁ + p.2 • e₂)) (𝓝[>] 0)
        (𝓝 (∑ v ∈ T, w v • X v)) := by
      have : Continuous fun t : ℝ => ∑ v ∈ T, w v • X v + t • (p.1 • e₁ + p.2 • e₂) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht1, t0⟩ := ((cont.eventually near).and self_mem_nhdsWithin).exists
    obtain ⟨c, cT, hc⟩ := Set.mem_iUnion₂.mp ht1
    refine ⟨⟨c, cT⟩, ?_⟩
    set A := shadow e σ e₁ e₂ (X (B c (α ⟨c, cT⟩)) - o)
    set D := shadow e σ e₁ e₂ (X (B c (β ⟨c, cT⟩)) - o)
    have lin : ∀ (a b : ℝ) (y z : Fin 4 → ℝ), a + b = 1 →
        shadow e σ e₁ e₂ (a • y + b • z - o) = a • shadow e σ e₁ e₂ (y - o) + b • shadow e σ e₁ e₂ (z - o) :=
      fun a b y z ab => by
        ext <;> simp only [shadow, form_sub, form_add, form_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        · linear_combination form e e₁ o * ab
        · linear_combination σ * form e e₂ o * ab
    have sub : fills B X c ⊆ {y | Within A D (shadow e σ e₁ e₂ (y - o))} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨d, rfl⟩
        by_cases d1 : d = α ⟨c, cT⟩
        · exact ⟨1, 0, zero_le_one, le_rfl, by rw [d1]; simp [A]⟩
        · by_cases d2 : d = β ⟨c, cT⟩
          · exact ⟨0, 1, le_rfl, zero_le_one, by rw [d2]; simp [D]⟩
          · exact ⟨0, 0, le_rfl, le_rfl, by simpa using eo ⟨c, cT⟩ d d1 d2⟩
      · rintro y ⟨s, r, hs, hr, hy⟩ z ⟨s', r', hs', hr', hz⟩ a b ha hb ab
        refine ⟨a * s + b * s', a * r + b * r', by positivity, by positivity, ?_⟩
        rw [lin a b y z ab, hy, hz]; module
    obtain ⟨s, r, hs, hr, e1⟩ := sub hc
    have zero : shadow e σ e₁ e₂ (∑ v ∈ T, w v • X v - o) = 0 := by
      have k := shadow_weights e σ e₁ e₂ (fun v : T => X v) o (fun v => w v)
      rw [Finset.sum_coe_sort T (fun v => w v • X v), Finset.sum_coe_sort T w, w1, one_smul] at k
      rw [k]; exact Finset.sum_eq_zero fun v _ => by rw [flat _ v.2, smul_zero]
    have e2 : shadow e σ e₁ e₂ (∑ v ∈ T, w v • X v + t • (p.1 • e₁ + p.2 • e₂) - o) = t • p := by
      have : shadow e σ e₁ e₂ (∑ v ∈ T, w v • X v + t • (p.1 • e₁ + p.2 • e₂) - o)
          = shadow e σ e₁ e₂ (∑ v ∈ T, w v • X v - o) + t • shadow e σ e₁ e₂ (p.1 • e₁ + p.2 • e₂) := by
        ext <;> simp only [shadow, form_sub, form_add, form_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul] <;> ring
      rw [this, zero, zero_add, shadow_plane f hσ]
    have tp : (0 : ℝ) < t := t0
    refine ⟨t⁻¹ * s, t⁻¹ * r, by positivity, by positivity, ?_⟩
    rw [mul_smul, mul_smul, ← smul_add, ← e1, e2, inv_smul_smul₀ tp.ne']

/-! #### The plane square to a triangle -/

/-- Some arrow is square to any three. -/
theorem square_to_three (e u v w : Fin 4 → ℝ) : ∃ z, z ≠ 0 ∧ form e z u = 0 ∧ form e z v = 0 ∧ form e z w = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![fun i => e i * u i, fun i => e i * v i, fun i => e i * w i, 0]
  have d : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 3 fun j => by simp [M]
  obtain ⟨z, z0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  have k : ∀ i, ∑ j, M i j * z j = 0 := fun i => congrFun hz i
  have k0 := k 0
  have k1 := k 1
  have k2 := k 2
  simp only [M, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val] at k0 k1 k2
  refine ⟨z, z0, ?_, ?_, ?_⟩ <;> simp only [form, Fin.sum_univ_four]
  · linear_combination k0
  · linear_combination k1
  · linear_combination k2

/-- An arrow square to one that runs in time lies in space. -/
theorem square_to_time (t z : Fin 4 → ℝ) (ht : form oneTime t t < 0) (h : form oneTime z t = 0) (z0 : z ≠ 0) :
    0 < form oneTime z z := by
  simp only [form, oneTime, Fin.sum_univ_four, Matrix.cons_val] at ht h ⊢
  by_contra n
  push Not at n
  have cs : (z 1 * t 1 + z 2 * t 2 + z 3 * t 3) ^ 2 ≤
      (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) * (t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2) := by
    nlinarith [sq_nonneg (z 1 * t 2 - z 2 * t 1), sq_nonneg (z 1 * t 3 - z 3 * t 1), sq_nonneg (z 2 * t 3 - z 3 * t 2)]
  have e1 : z 1 * t 1 + z 2 * t 2 + z 3 * t 3 = z 0 * t 0 := by linarith
  rw [e1, mul_pow] at cs
  set Z := z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 with hZ
  set S := t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2 with hS
  have h1 : S < t 0 ^ 2 := by rw [hS]; nlinarith
  have h2 : Z ≤ z 0 ^ 2 := by rw [hZ]; nlinarith
  have Z0 : 0 ≤ Z := by positivity
  have S0 : 0 ≤ S := by positivity
  have : z 0 ^ 2 = 0 := by
    by_contra q
    have q := lt_of_le_of_ne (sq_nonneg (z 0)) (Ne.symm q)
    have a := mul_lt_mul_of_pos_left h1 q
    have b := mul_le_mul_of_nonneg_right h2 S0
    linarith
  have ZZ : z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 0 := by linarith
  have a1 : z 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)])
  have a2 : z 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)])
  have a3 : z 3 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)])
  have a0 : z 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp this
  apply z0
  ext i
  fin_cases i
  exacts [a0, a1, a2, a3]

theorem form_smul_both (e z : Fin 4 → ℝ) (r : ℝ) : form e (r • z) (r • z) = r * r * form e z z := by
  rw [form_smul, form_symm, form_smul]; ring

theorem unit_of (e z : Fin 4 → ℝ) (h : 0 < form e z z) : form e ((√(form e z z))⁻¹ • z) ((√(form e z z))⁻¹ • z) = 1 := by
  rw [form_smul_both, ← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- Around a triangle that contains time, the plane square to it lies in space. -/
theorem plane_in_space (u v : Fin 4 → ℝ)
    (h : form oneTime u u * form oneTime v v - form oneTime u v ^ 2 < 0) :
    ∃ e₁ e₂, Frame oneTime 1 e₁ e₂ ∧ form oneTime e₁ u = 0 ∧ form oneTime e₁ v = 0 ∧
      form oneTime e₂ u = 0 ∧ form oneTime e₂ v = 0 := by
  obtain ⟨a, b, ht⟩ : ∃ a b : ℝ, form oneTime (a • u + b • v) (a • u + b • v) < 0 := by
    have q : ∀ a b : ℝ, form oneTime (a • u + b • v) (a • u + b • v) =
        a ^ 2 * form oneTime u u + 2 * a * b * form oneTime u v + b ^ 2 * form oneTime v v := fun a b => by
      rw [form_add, form_smul, form_smul, form_symm _ _ u, form_symm _ _ v, form_add, form_add, form_smul, form_smul,
        form_smul, form_smul, form_symm _ v u]; ring
    simp only [q]
    generalize form oneTime u u = P at *
    generalize form oneTime v v = Q at *
    generalize form oneTime u v = R at *
    rcases lt_trichotomy P 0 with p | p | p
    · exact ⟨1, 0, by simpa using p⟩
    · subst p
      have : 0 < R ^ 2 := by linarith
      refine ⟨-(Q + 1), 2 * R, ?_⟩
      nlinarith
    · exact ⟨-R, P, by nlinarith⟩
  have sq : ∀ z, form oneTime z u = 0 → form oneTime z v = 0 → z ≠ 0 → 0 < form oneTime z z := fun z h1 h2 h3 =>
    square_to_time _ z ht (by rw [form_add, form_smul, form_smul, h1, h2]; ring) h3
  obtain ⟨z, z0, z1, z2, -⟩ := square_to_three oneTime u v v
  obtain ⟨y, y0, y1, y2, y3⟩ := square_to_three oneTime u v z
  have left : ∀ (r : ℝ) (p q : Fin 4 → ℝ), form oneTime p q = 0 → form oneTime (r • p) q = 0 := fun r p q k => by
    rw [form_symm, form_smul, form_symm, k, mul_zero]
  exact ⟨_, _, ⟨unit_of _ z (sq z z1 z2 z0), unit_of _ y (sq y y1 y2 y0), left _ _ _ (by
    rw [form_smul, form_symm oneTime z y, y3, mul_zero])⟩, left _ _ _ z1, left _ _ _ z2, left _ _ _ y1, left _ _ _ y2⟩

/-- Around a triangle in space, the plane square to it holds time. -/
theorem plane_with_time (u v : Fin 4 → ℝ)
    (h : 0 < form oneTime u u * form oneTime v v - form oneTime u v ^ 2) :
    ∃ e₁ e₂, Frame oneTime (-1) e₁ e₂ ∧ form oneTime e₁ u = 0 ∧ form oneTime e₁ v = 0 ∧
      form oneTime e₂ u = 0 ∧ form oneTime e₂ v = 0 := by
  have left : ∀ (r : ℝ) (p q : Fin 4 → ℝ), form oneTime p q = 0 → form oneTime (r • p) q = 0 := fun r p q k => by
    rw [form_symm, form_smul, form_symm, k, mul_zero]
  set P := form oneTime u u with hP
  set Q := form oneTime v v with hQ
  set R := form oneTime u v with hR
  have P0 : P ≠ 0 := fun e => by rw [e] at h; nlinarith [sq_nonneg R]
  have Pp : 0 < P := by
    by_contra n
    have neg := lt_of_le_of_ne (not_lt.mp n) P0
    have s : form oneTime (P • v - R • u) u = 0 := by
      rw [form_symm, form_sub, form_smul, form_smul, ← hR, ← hP]; ring
    have val : form oneTime (P • v - R • u) (P • v - R • u) = P * (P * Q - R ^ 2) := by
      rw [form_sub, form_smul, form_smul, s, form_symm, form_sub, form_smul, form_smul, form_symm _ v u, ← hQ, ← hR]
      ring
    have lt := mul_neg_of_neg_of_pos neg h
    have := square_to_time u _ neg s fun e => by rw [e] at val; simp [form] at val; rcases val with z | z <;> linarith
    linarith
  -- time's own direction, less its part along the triangle
  set D := P * Q - R ^ 2 with hD
  set o : Fin 4 → ℝ := ![1, 0, 0, 0] with ho
  set a := (Q * form oneTime o u - R * form oneTime o v) / D with ha
  set b := (P * form oneTime o v - R * form oneTime o u) / D with hb
  set t := o - (a • u + b • v) with ht
  have D0 := h.ne'
  have t1 : form oneTime t u = 0 := by
    rw [form_symm, ht, form_sub, form_add, form_smul, form_smul, ← hP, ← hR, form_symm _ u o, ha, hb]
    field_simp; rw [hD]; ring
  have t2 : form oneTime t v = 0 := by
    rw [form_symm, ht, form_sub, form_add, form_smul, form_smul, ← hQ, form_symm _ v u, ← hR, form_symm _ v o, ha, hb]
    field_simp; rw [hD]; ring
  have oo : form oneTime o o = -1 := by simp [form, oneTime, ho, Fin.sum_univ_four]
  have part : 0 ≤ a * form oneTime o u + b * form oneTime o v := by
    have : a * form oneTime o u + b * form oneTime o v =
        ((P * form oneTime o v - R * form oneTime o u) ^ 2 + D * form oneTime o u ^ 2) / (P * D) := by
      rw [ha, hb]; field_simp; rw [hD]; ring
    rw [this]; positivity
  have tt : form oneTime t t < 0 := by
    have : form oneTime t t = form oneTime o o - (a * form oneTime o u + b * form oneTime o v) := by
      conv_lhs => rw [ht, form_sub, ← ht, form_add, form_smul, form_smul, t1, t2, ht, form_symm, form_sub, form_add,
        form_smul, form_smul]
      ring
    rw [this, oo]; linarith
  obtain ⟨z, z0, z1, z2, z3⟩ := square_to_three oneTime u v t
  have zz := square_to_time t z tt z3 z0
  have n : 0 < -form oneTime t t := by linarith
  have u2 : form oneTime ((√(-form oneTime t t))⁻¹ • t) ((√(-form oneTime t t))⁻¹ • t) = -1 := by
    have i := inv_mul_cancel₀ n.ne'
    rw [form_smul_both, ← mul_inv, Real.mul_self_sqrt n.le]
    linarith
  exact ⟨_, _, ⟨unit_of _ z zz, u2, left _ _ _ (by rw [form_smul, z3, mul_zero])⟩,
    left _ _ _ z1, left _ _ _ z2, left _ _ _ t1, left _ _ _ t2⟩

/-- The area of a triangle from two of its edges. -/
theorem area_edges (e : Fin 4 → ℝ) (X : V → Fin 4 → ℝ) (x y z : V) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    area16 (fun a b => form e (X a - X b) (X a - X b)) {x, y, z} =
      4 * (form e (X y - X x) (X y - X x) * form e (X z - X x) (X z - X x) - form e (X y - X x) (X z - X x) ^ 2) := by
  have n : ∀ f : V → ℝ, ∑ v ∈ ({x, y, z} : Finset V), f v = f x + f y + f z := fun f => by
    rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton, add_assoc]
  have m : form e (X y - X x) (X z - X x) =
      form e (X y) (X z) - form e (X x) (X y) - form e (X x) (X z) + form e (X x) (X x) := by
    rw [form_sub, form_symm e _ (X z), form_symm e _ (X x), form_sub, form_sub, form_symm e (X z) (X y),
      form_symm e (X z) (X x)]; ring
  simp only [area16, n, form_gap, m, form_symm e (X y) (X x), form_symm e (X z) (X x), form_symm e (X z) (X y)]
  ring

/-- **Flat spacetime has no curvature.** Put the nodes of a truss at positions in flat spacetime, with one direction of
    time. If the blocks that have a triangle go once round it, nothing is missing there. This holds for a triangle that
    contains time, where angles add to a full turn, and for one in space, where boosts add to nothing. -/
theorem flat_truss_has_no_curvature (B : C → Fin 5 ↪ V) (X : V → Fin 4 → ℝ) (T : Finset V) (three : T.card = 3)
    (real : flatStruts oneTime X ∈ Real31 B) (round : Surrounds B X T) : missing B (flatStruts oneTime X) T = 0 := by
  classical
  have rest := fun c : {c // T ⊆ Finset.univ.map (B c)} => two_over B T three c.1 c.2
  choose α β ht using rest
  have hs : ∀ c a b, block B (flatStruts oneTime X) c a b =
      form oneTime (X (B c a) - X (B c b)) (X (B c a) - X (B c b)) := fun c a b => flat_gap _ _ _ _
  have vol : ∀ c, room (block B (flatStruts oneTime X) c) < 0 := fun c => (real c).volume
  have hd : ∀ c, (table (block B (flatStruts oneTime X) c)).det ≠ 0 := fun c e => by
    have := vol c; rw [room_eq, e] at this; simp at this
  have bi := fun c => weigh_bijective oneTime (fun a => X (B c a)) _ (hs c) (hd c)
  -- some block has this triangle
  obtain ⟨c₀⟩ : Nonempty {c // T ⊆ Finset.univ.map (B c)} := by
    obtain ⟨w, -, -, near⟩ := round.cover
    obtain ⟨c, cT, -⟩ := Set.mem_iUnion₂.mp (mem_of_mem_nhds near)
    exact ⟨c, cT⟩
  have area0 : area16 (gap (flatStruts oneTime X)) T ≠ 0 := by
    have := tri_area_ne B _ c₀.1 (real c₀.1) _ _ (ht c₀).1
    rwa [(ht c₀).2] at this
  obtain ⟨x, y, z, h1, h2, h3, hT⟩ := Finset.card_eq_three.mp three
  have ar : area16 (gap (flatStruts oneTime X)) T = 4 * (form oneTime (X y - X x) (X y - X x) *
      form oneTime (X z - X x) (X z - X x) - form oneTime (X y - X x) (X z - X x) ^ 2) := by
    rw [hT, ← area_edges oneTime X x y z h1 h2 h3]
    congr 1; funext a b; exact flat_gap _ _ _ _
  have sum := angles_around B T (fun c a b => angle (block B (flatStruts oneTime X) c) a b) (fun c a b => by
    simp only [angle]; rw [mul_comm, wall_symm _ (block_symm B _ c) a b]) α β ht
  have see : ∀ σ e₁ e₂, form oneTime e₁ (X y - X x) = 0 → form oneTime e₁ (X z - X x) = 0 →
      form oneTime e₂ (X y - X x) = 0 → form oneTime e₂ (X z - X x) = 0 →
      ∀ v ∈ T, shadow oneTime σ e₁ e₂ (X v - X x) = 0 := fun σ e₁ e₂ a1 a2 a3 a4 v hv => by
    rw [hT] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simp [shadow, form]
    · simp [shadow, a1, a3]
    · simp [shadow, a2, a4]
  have eo : ∀ σ e₁ e₂, (∀ v ∈ T, shadow oneTime σ e₁ e₂ (X v - X x) = 0) → ∀ c,
      EndOn oneTime σ e₁ e₂ (fun a => X (B c.1 a)) (X x) (α c) (β c) := fun σ e₁ e₂ k c d d1 d2 =>
    k _ (tri_has (ht c).2 d1 d2)
  rw [missing, sum, whole]
  rcases lt_or_gt_of_ne area0 with neg | pos
  · obtain ⟨e₁, e₂, f, a1, a2, a3, a4⟩ := plane_in_space (X y - X x) (X z - X x) (by rw [ar] at neg; linarith)
    have k := see 1 e₁ e₂ a1 a2 a3 a4
    have g := shadows_go_round f (by norm_num) B X T round (X x) k (fun c _ => bi c) α β ht
    have each := fun c => angle_is_turn f (by norm_num) (eo 1 e₁ e₂ k c) (ht c).1 _ (hs c.1) (vol c.1)
    rw [ite_eq_left neg, sub_eq_zero, Finset.sum_congr rfl fun c _ => each c, ← turns_close _ _ g]
    exact Finset.sum_congr rfl fun c _ => by rw [neg_one_mul]
  · obtain ⟨e₁, e₂, f, a1, a2, a3, a4⟩ := plane_with_time (X y - X x) (X z - X x) (by rw [ar] at pos; linarith)
    have k := see (-1) e₁ e₂ a1 a2 a3 a4
    have g := shadows_go_round f (by norm_num) B X T round (X x) k (fun c _ => bi c) α β ht
    have each := fun c => angle_is_turn f (by norm_num) (eo (-1) e₁ e₂ k c) (ht c).1 _ (hs c.1) (vol c.1)
    have ws := fun c => walls_shadow f (by norm_num) (eo (-1) e₁ e₂ k c) (ht c).1 _ (hs c.1) (hd c.1)
    have nA : ∀ c, meet (-1) (shadow oneTime (-1) e₁ e₂ (X (B c.1 (α c)) - X x))
        (shadow oneTime (-1) e₁ e₂ (X (B c.1 (α c)) - X x)) ≠ 0 := fun c q => by
      have w := (ws c).2.1
      rw [q, mul_zero, mul_zero] at w
      exact (real c.1).walls _ w
    have nB : ∀ c, meet (-1) (shadow oneTime (-1) e₁ e₂ (X (B c.1 (β c)) - X x))
        (shadow oneTime (-1) e₁ e₂ (X (B c.1 (β c)) - X x)) ≠ 0 := fun c q => by
      have w := (ws c).1
      rw [q, mul_zero, mul_zero] at w
      exact (real c.1).walls _ w
    rw [ite_eq_right (not_lt.mpr pos.le), zero_sub, neg_eq_zero, Finset.sum_congr rfl fun c _ => each c,
      ← boosts_close_around _ _ g nA nB]
    exact Finset.sum_congr rfl fun c _ => by rw [neg_neg, one_mul]
end Flat

section Ordinary
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- Four directions of space and none of time, as in §98. -/
def noTime : Fin 4 → ℝ := fun _ => 1

theorem noTime_pos (z : Fin 4 → ℝ) (h : z ≠ 0) : 0 < form noTime z z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · simpa [noTime] using mul_self_nonneg (z j)
  · simpa [noTime] using hi

/-- Strut lengths ℓ are those of nodes placed at positions X in flat space. -/
def PlacedAt (ℓ : Sym2 V → ℝ) (X : V → Fin 4 → ℝ) : Prop :=
  ∀ x y, x ≠ y → ℓ s(x, y) ^ 2 = form noTime (X x - X y) (X x - X y)

theorem flat_sq (ℓ : Sym2 V → ℝ) (X : V → Fin 4 → ℝ) (h : PlacedAt ℓ X) (x y : V) :
    FullGravity.sq ℓ x y = form noTime (X x - X y) (X x - X y) := by
  by_cases e : x = y
  · subst e; simp [FullGravity.sq, form]
  · simp only [FullGravity.sq, e, ite_false]; exact h x y e

/-- The angle of §98 is the same turn. -/
theorem angle_is_ordinary_turn (s : Fin 5 → Fin 5 → ℝ) (h : FullGravity.Solid s) (a b : Fin 5) (hab : a ≠ b) :
    FullGravity.angle s a b = turn (wall s a a * wall s b b) (-wall s a b) := by
  have p : 0 < wall s a a * wall s b b := mul_pos_of_neg_of_neg (h.walls a) (h.walls b)
  rw [FullGravity.angle, turn, ite_eq_right (not_lt.mpr p.le), ite_eq_left (by rw [neg_sq]; exact h.angles a b hab),
    abs_of_pos p, neg_div, Real.arcsin_neg, ← sub_eq_add_neg, ← Real.arccos_eq_pi_div_two_sub_arcsin]

theorem det_of_solid (s : Fin 5 → Fin 5 → ℝ) (h : FullGravity.Solid s) : ∃ d : ℝ, 0 < d ∧ (table s).det = -d :=
  ⟨room s, h.volume, by rw [room_eq, neg_neg]⟩

theorem turn_walls98 (d X a b m p q w : ℝ) (hd : 0 < d) (hX : X ≠ 0) (hp : p = -d / X ^ 2 * (1 * b))
    (hq : q = -d / X ^ 2 * (1 * a)) (hw : w = -d / X ^ 2 * (-1 * m)) : turn (p * q) (-w) = turn (a * b) (-m) := by
  have t := turn_walls d X a b m 1 hd hX (by norm_num)
  rw [neg_one_mul] at t
  rw [← t, hp, hq, hw]
  congr 1 <;> ring

/-- The angle of a block of §98 is the ordinary angle between the shadows of its two corners. -/
theorem ordinary_angle_is_turn {e : Fin 4 → ℝ} {e₁ e₂ : Fin 4 → ℝ} (f : Frame e 1 e₁ e₂)
    {x : Fin 5 → Fin 4 → ℝ} {o : Fin 4 → ℝ} {a b : Fin 5} (h : EndOn e 1 e₁ e₂ x o a b) (hab : a ≠ b)
    (s : Fin 5 → Fin 5 → ℝ) (hs : ∀ a b, s a b = form e (x a - x b) (x a - x b)) (sol : FullGravity.Solid s) :
    let A := shadow e 1 e₁ e₂ (x a - o)
    let B := shadow e 1 e₁ e₂ (x b - o)
    FullGravity.angle s a b = turn (meet 1 A A * meet 1 B B) (-meet 1 A B) := by
  obtain ⟨d, hd, e0⟩ := det_of_solid s sol
  have ne : (table s).det ≠ 0 := by rw [e0]; exact (neg_neg_of_pos hd).ne
  have X := shadows_thick f (by norm_num) h hab (weigh_bijective e x s hs ne)
  obtain ⟨h1, h2, h3⟩ := walls_shadow f (by norm_num) h hab s hs ne
  rw [e0] at h1 h2 h3
  exact (angle_is_ordinary_turn s sol a b hab).trans (turn_walls98 _ _ _ _ _ _ _ _ hd X h1 h2 h3)

/-- **Flat space has no curvature**, for the blocks of §98 with ordinary angles. -/
theorem flat_space_has_no_curvature (B : C → Fin 5 ↪ V) (X : V → Fin 4 → ℝ) (ℓ : Sym2 V → ℝ) (T : Finset V)
    (three : T.card = 3) (place : PlacedAt ℓ X) (real : ℓ ∈ Real4 B) (round : Surrounds B X T) :
    FullGravity.missing B ℓ T = 0 := by
  classical
  have rest := fun c : {c // T ⊆ Finset.univ.map (B c)} => two_over B T three c.1 c.2
  choose α β ht using rest
  have hs : ∀ c a b, FullGravity.block B ℓ c a b =
      form noTime (X (B c a) - X (B c b)) (X (B c a) - X (B c b)) := fun c a b => flat_sq _ _ place _ _
  have sol := real.2
  have hd : ∀ c, (table (FullGravity.block B ℓ c)).det ≠ 0 := fun c e => by
    have := (sol c).volume; rw [room_eq, e] at this; simp at this
  have bi := fun c => weigh_bijective noTime (fun a => X (B c a)) _ (hs c) (hd c)
  obtain ⟨x, y, z, -, -, -, hT⟩ := Finset.card_eq_three.mp three
  have sum := angles_around B T (fun c a b => FullGravity.angle (FullGravity.block B ℓ c) a b)
    (fun c a b => by
      simp only [FullGravity.angle]
      rw [mul_comm, wall_symm _ (FullGravity.block_symm B _ c) a b]) α β ht
  obtain ⟨p, p0, p1, p2, -⟩ := square_to_three noTime (X y - X x) (X z - X x) 0
  obtain ⟨r, r0, r1, r2, r3⟩ := square_to_three noTime (X y - X x) (X z - X x) p
  have left : ∀ (r : ℝ) (p q : Fin 4 → ℝ), form noTime p q = 0 → form noTime (r • p) q = 0 := fun r p q k => by
    rw [form_symm, form_smul, form_symm, k, mul_zero]
  have f : Frame noTime 1 ((√(form noTime p p))⁻¹ • p) ((√(form noTime r r))⁻¹ • r) :=
    ⟨unit_of _ p (noTime_pos p p0), unit_of _ r (noTime_pos r r0), left _ _ _ (by
      rw [form_smul, form_symm noTime p r, r3, mul_zero])⟩
  have a1 := left (√(form noTime p p))⁻¹ _ _ p1
  have a2 := left (√(form noTime p p))⁻¹ _ _ p2
  have a3 := left (√(form noTime r r))⁻¹ _ _ r1
  have a4 := left (√(form noTime r r))⁻¹ _ _ r2
  generalize (√(form noTime p p))⁻¹ • p = e₁ at *
  generalize (√(form noTime r r))⁻¹ • r = e₂ at *
  have k : ∀ v ∈ T, shadow noTime 1 e₁ e₂ (X v - X x) = 0 := fun v hv => by
    rw [hT] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simp [shadow, form]
    · simp [shadow, a1, a3]
    · simp [shadow, a2, a4]
  have eo : ∀ c, EndOn noTime 1 e₁ e₂ (fun a => X (B c.1 a)) (X x) (α c) (β c) := fun c d d1 d2 =>
    k _ (tri_has (ht c).2 d1 d2)
  have g := shadows_go_round f (by norm_num) B X T round (X x) k (fun c _ => bi c) α β ht
  have each := fun c => ordinary_angle_is_turn f (eo c) (ht c).1 _ (hs c.1) (sol c.1)
  rw [FullGravity.missing, sum, sub_eq_zero, Finset.sum_congr rfl fun c _ => each c, turns_close _ _ g]
end Ordinary

section Example

/-- Six nodes: a triangle, and three nodes around it. -/
def ringRow : Fin 6 → Fin 4 → ℚ :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, -2]]

/-- Time runs along the triangle (0), or square to it (1). -/
def ringTurn : Fin 2 → Equiv.Perm (Fin 4) := ![1, Equiv.swap 0 2]

/-- The six nodes in flat spacetime. -/
def ringNodes (k : Fin 2) (v : Fin 6) (i : Fin 4) : ℝ := (ringRow v (ringTurn k i) : ℚ)

/-- Three blocks around the triangle 0, 1, 2. -/
def ringBlocks (c : Fin 3) : Fin 5 ↪ Fin 6 :=
  ⟨![![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 2, 5, 3]] c, by revert c; decide⟩

/-- Time has sign −1. -/
def signs : Fin 4 → ℚ := ![-1, 1, 1, 1]

/-- The rational table of one of the blocks, for directions with signs g. -/
def ringTable (g : Fin 4 → ℚ) (k : Fin 2) (c : Fin 3) : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  Fin.cases (Fin.cases 0 (fun _ => 1) j) (fun a => Fin.cases 1 (fun b =>
    -(∑ i, g i * (ringRow (ringBlocks c a) (ringTurn k i) - ringRow (ringBlocks c b) (ringTurn k i)) *
      (ringRow (ringBlocks c a) (ringTurn k i) - ringRow (ringBlocks c b) (ringTurn k i))) / 2) j) i

/-- Its minors. -/
def ringWalls (k : Fin 2) (c : Fin 3) : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of (
    (![![![![1 / 2, -1, 1 / 2, 1 / 2, 1 / 2, 1 / 2],
      ![-1, 2, 1, -1, -1, -1],
      ![1 / 2, 1, -1, 0, 0, 0],
      ![1 / 2, -1, 0, 1, 0, 0],
      ![1 / 2, -1, 0, 0, 1, 0],
      ![1 / 2, -1, 0, 0, 0, 1]],
    ![![25 / 2, -11, 1 / 2, 1 / 2, 15 / 2, 7 / 2],
      ![-11, 10, 1, -1, -7, -3],
      ![1 / 2, 1, -1, 0, 0, 0],
      ![1 / 2, -1, 0, 1, 0, 0],
      ![15 / 2, -7, 0, 0, 5, 2],
      ![7 / 2, -3, 0, 0, 2, 1]],
    ![![10, -8, 2, 2, 3, 5],
      ![-8, 8, 4, -4, -2, -6],
      ![2, 4, -4, 0, 0, 0],
      ![2, -4, 0, 4, 0, 0],
      ![3, -2, 0, 0, 1, 1],
      ![5, -6, 0, 0, 1, 5]]],
  ![![![1 / 2, -1, 1 / 2, 1 / 2, 1 / 2, 1 / 2],
      ![-1, 2, -1, -1, 1, -1],
      ![1 / 2, -1, 1, 0, 0, 0],
      ![1 / 2, -1, 0, 1, 0, 0],
      ![1 / 2, 1, 0, 0, -1, 0],
      ![1 / 2, -1, 0, 0, 0, 1]],
    ![![-11 / 2, 7, 1 / 2, 1 / 2, -9 / 2, -5 / 2],
      ![7, -6, -1, -1, 5, 3],
      ![1 / 2, -1, 1, 0, 0, 0],
      ![1 / 2, -1, 0, 1, 0, 0],
      ![-9 / 2, 5, 0, 0, -3, -2],
      ![-5 / 2, 3, 0, 0, -2, -1]],
    ![![2, -4, 2, 2, 1, 3],
      ![-4, 8, -4, -4, -2, 2],
      ![2, -4, 4, 0, 0, 0],
      ![2, -4, 0, 4, 0, 0],
      ![1, -2, 0, 0, 1, 1],
      ![3, 2, 0, 0, 1, -3]]]] : Fin 2 → Fin 3 → Fin 6 → Fin 6 → ℚ) k c)

/-- Its minors when no direction is time. -/
def ringWalls98 (c : Fin 3) : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of (
  (![![![-1, 1, -1 / 2, -1 / 2, -1 / 2, -1 / 2],
      ![1, -4, 1, 1, 1, 1],
      ![-1 / 2, 1, -1, 0, 0, 0],
      ![-1 / 2, 1, 0, -1, 0, 0],
      ![-1 / 2, 1, 0, 0, -1, 0],
      ![-1 / 2, 1, 0, 0, 0, -1]],
    ![![-13, 11, -1 / 2, -1 / 2, -15 / 2, -7 / 2],
      ![11, -12, 1, 1, 7, 3],
      ![-1 / 2, 1, -1, 0, 0, 0],
      ![-1 / 2, 1, 0, -1, 0, 0],
      ![-15 / 2, 7, 0, 0, -5, -2],
      ![-7 / 2, 3, 0, 0, -2, -1]],
    ![![-12, 8, -2, -2, -3, -5],
      ![8, -16, 4, 4, 2, 6],
      ![-2, 4, -4, 0, 0, 0],
      ![-2, 4, 0, -4, 0, 0],
      ![-3, 2, 0, 0, -1, -1],
      ![-5, 6, 0, 0, -1, -5]]] : Fin 3 → Fin 6 → Fin 6 → ℚ) c)

theorem ring_det : ∀ k c, 0 < (ringTable signs k c).det ∧
    ringTable signs k c * ringWalls k c = (ringTable signs k c).det • 1 := by
  decide +kernel

theorem ring_walls : ∀ k c, (∀ a : Fin 5, ringWalls k c a.succ a.succ ≠ 0) ∧ ∀ a b : Fin 5, a ≠ b →
    ringWalls k c a.succ b.succ ^ 2 ≠ ringWalls k c a.succ a.succ * ringWalls k c b.succ b.succ ∧
    (ringWalls k c a.succ b.succ ^ 2 < ringWalls k c a.succ a.succ * ringWalls k c b.succ b.succ →
      0 < ringWalls k c a.succ a.succ) := by
  decide +kernel

theorem ring_det98 : ∀ c, (ringTable (fun _ => 1) 0 c).det < 0 ∧
    ringTable (fun _ => 1) 0 c * ringWalls98 c = (ringTable (fun _ => 1) 0 c).det • 1 := by
  decide +kernel

theorem ring_walls98 : ∀ c, (∀ a : Fin 5, ringWalls98 c a.succ a.succ < 0) ∧ ∀ a b : Fin 5, a ≠ b →
    ringWalls98 c a.succ b.succ ^ 2 < ringWalls98 c a.succ a.succ * ringWalls98 c b.succ b.succ := by
  decide +kernel

/-- Volume and walls of a block of the example, from its rational table. -/
theorem ring_minors (e : Fin 4 → ℝ) (g : Fin 4 → ℚ) (he : ∀ i, e i = (g i : ℝ)) (k : Fin 2) (c : Fin 3)
    (s : Fin 5 → Fin 5 → ℝ) (hs : ∀ a b, s a b = form e (ringNodes k (ringBlocks c a) - ringNodes k (ringBlocks c b))
      (ringNodes k (ringBlocks c a) - ringNodes k (ringBlocks c b))) (W : Matrix (Fin 6) (Fin 6) ℚ)
    (d : (ringTable g k c).det ≠ 0) (m : ringTable g k c * W = (ringTable g k c).det • 1) :
    room s = ((-(ringTable g k c).det : ℚ) : ℝ) ∧ ∀ a b, wall s a b = ((W a.succ b.succ : ℚ) : ℝ) := by
  have hQ : table s = (ringTable g k c).map (Rat.castHom ℝ) := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [table, ringTable]
    · simp [table, ringTable]
    · simp [table, ringTable]
    · simp [table, ringTable, hs, form, he, ringNodes]
  have aQ : (ringTable g k c).adjugate = W := by
    have h1 : (ringTable g k c).adjugate * (ringTable g k c * W) = (ringTable g k c).det • W := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
    rw [m, Matrix.mul_smul, mul_one] at h1
    exact smul_right_injective _ d h1
  constructor
  · rw [room_eq, hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  · intro a b
    rw [wall, hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, aQ]; rfl

/-- The three blocks are real blocks of spacetime. -/
theorem ring_real (k : Fin 2) : flatStruts oneTime (ringNodes k) ∈ Real31 ringBlocks := by
  intro c
  obtain ⟨d, m⟩ := ring_det k c
  obtain ⟨w1, w2⟩ := ring_walls k c
  obtain ⟨r, w⟩ := ring_minors oneTime signs (fun i => by fin_cases i <;> simp [oneTime, signs]) k c
    (block ringBlocks (flatStruts oneTime (ringNodes k)) c) (fun a b => flat_gap _ _ _ _) _ d.ne' m
  refine ⟨?_, fun a => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · rw [r]; exact_mod_cast neg_neg_of_pos d
  · rw [w]; exact_mod_cast w1 a
  · rw [w, w, w]; exact_mod_cast (w2 a b hab).1
  · rw [w, w, w]; exact_mod_cast (w2 a b hab).2

/-- The strut lengths of the same six nodes when no direction is time. -/
noncomputable def ringLengths (k : Sym2 (Fin 6)) : ℝ := if k.IsDiag then 1 else √(flatStruts noTime (ringNodes 0) k)

theorem ring_placed : PlacedAt ringLengths (ringNodes 0) := fun x y h => by
  have : 0 ≤ form noTime (ringNodes 0 x - ringNodes 0 y) (ringNodes 0 x - ringNodes 0 y) :=
    Finset.sum_nonneg fun j _ => by simpa [noTime] using mul_self_nonneg ((ringNodes 0 x - ringNodes 0 y) j)
  rw [ringLengths, ite_eq_right (by simpa using h)]
  exact Real.sq_sqrt this

/-- The three blocks are real blocks of §98. -/
theorem ring_real98 : ringLengths ∈ Real4 ringBlocks := by
  refine ⟨fun k => ?_, fun c => ?_⟩
  · induction k using Sym2.ind with | _ x y
    by_cases h : x = y
    · subst h; simp [ringLengths]
    · rw [ringLengths, ite_eq_right (by simpa using h)]
      refine Real.sqrt_pos.mpr (noTime_pos _ fun e => h ?_)
      have inj : ∀ x y : Fin 6, (∀ i, ringRow x i = ringRow y i) → x = y := by decide +kernel
      refine inj x y fun i => ?_
      have := congrFun e i
      simp only [Pi.sub_apply, Pi.zero_apply, ringNodes, sub_eq_zero] at this
      exact_mod_cast this
  · obtain ⟨d, m⟩ := ring_det98 c
    obtain ⟨w1, w2⟩ := ring_walls98 c
    obtain ⟨r, w⟩ := ring_minors noTime (fun _ => 1) (fun i => by simp [noTime]) 0 c
      (FullGravity.block ringBlocks ringLengths c) (fun a b => flat_sq _ _ ring_placed _ _) _ d.ne m
    refine ⟨?_, fun a => ?_, fun a b hab => ?_⟩
    · rw [r]; exact_mod_cast neg_pos_of_neg d
    · rw [w]; exact_mod_cast w1 a
    · rw [w, w, w]; exact_mod_cast w2 a b hab

/-- Inside a region on one side of a plane, one is strictly on that side. -/
theorem strictly_inside (S : Set (Fin 4 → ℝ)) (f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (v : Fin 4 → ℝ) (hv : 0 < f v)
    (hS : ∀ x ∈ S, 0 ≤ f x) (x : Fin 4 → ℝ) (hx : x ∈ interior S) : 0 < f x := by
  have c : Continuous fun t : ℝ => x - t • v := by fun_prop
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • v ∈ S :=
    ((c.tendsto 0).eventually (by simpa using mem_interior_iff_mem_nhds.mp hx)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, h1, t0⟩ := (ev.and self_mem_nhdsWithin).exists
  have h := hS _ h1
  rw [map_sub, map_smul, smul_eq_mul] at h
  have := mul_pos (show (0 : ℝ) < t from t0) hv
  linarith

/-- The three blocks go once round the triangle. -/
theorem ring_surrounds (k : Fin 2) : Surrounds ringBlocks (ringNodes k) {0, 1, 2} := by
  -- read a point along the two edges of the triangle (0, 1) and square to it (2, 3)
  let r : Fin 4 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj ((ringTurn k).symm i)
  have rn : ∀ i v, r i (ringNodes k v) = ((ringRow v i : ℚ) : ℝ) := fun i v => by
    simp [r, ringNodes]
  have side : ∀ (f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) c, (∀ a, 0 ≤ f (ringNodes k (ringBlocks c a))) →
      ∀ x ∈ fills ringBlocks (ringNodes k) c, 0 ≤ f x := fun f c h x hx =>
    convexHull_min (s := Set.range fun a => ringNodes k (ringBlocks c a)) (t := {x | 0 ≤ f x})
      (by rintro _ ⟨a, rfl⟩; exact h a) (convex_halfSpace_ge f.isLinear 0) hx
  have cut : ∀ (f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) c c' v, 0 < f v → (∀ a, 0 ≤ f (ringNodes k (ringBlocks c a))) →
      (∀ a, f (ringNodes k (ringBlocks c' a)) ≤ 0) →
      Disjoint (interior (fills ringBlocks (ringNodes k) c)) (interior (fills ringBlocks (ringNodes k) c')) :=
    fun f c c' v hv h h' => Set.disjoint_left.mpr fun x h1 h2 => by
      have a := strictly_inside _ f v hv (side f c h) x h1
      have b := strictly_inside _ (-f) (-v) (by simpa using hv)
        (side (-f) c' fun a => by simpa using h' a) x h2
      simp only [LinearMap.neg_apply] at b
      linarith
  have c01 := cut (r 2) 0 1 (ringNodes k 3) (by rw [rn]; norm_num [ringRow])
    (fun a => by rw [rn]; fin_cases a <;> norm_num [ringRow, ringBlocks])
    (fun a => by rw [rn]; fin_cases a <;> norm_num [ringRow, ringBlocks])
  have c02 := cut (r 3) 0 2 (ringNodes k 4) (by rw [rn]; norm_num [ringRow])
    (fun a => by rw [rn]; fin_cases a <;> norm_num [ringRow, ringBlocks])
    (fun a => by rw [rn]; fin_cases a <;> norm_num [ringRow, ringBlocks])
  have c12 := cut (r 3 - (2 : ℝ) • r 2) 1 2 (ringNodes k 4)
    (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, rn]; norm_num [ringRow])
    (fun a => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, rn]
      fin_cases a <;> norm_num [ringRow, ringBlocks])
    (fun a => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, rn]
      fin_cases a <;> norm_num [ringRow, ringBlocks])
  have all : ∀ c, ({0, 1, 2} : Finset (Fin 6)) ⊆ Finset.univ.map (ringBlocks c) := by decide
  refine ⟨fun c c' ne _ _ => ?_, fun _ => 1 / 3, fun _ _ => by norm_num, by norm_num, ?_⟩
  · fin_cases c <;> fin_cases c'
    exacts [absurd rfl ne, c01, c02, c01.symm, absurd rfl ne, c12, c02.symm, c12.symm, absurd rfl ne]
  set m : Fin 4 → ℝ := ∑ v ∈ ({0, 1, 2} : Finset (Fin 6)), (1 / 3 : ℝ) • ringNodes k v with hm
  have rm : ∀ i, r i m = (ringRow 0 i + ringRow 1 i + ringRow 2 i : ℚ) / 3 := fun i => by
    rw [hm, map_sum, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [map_smul, rn, smul_eq_mul]; push_cast; ring
  have rc : ∀ i, Continuous (r i) := fun i => LinearMap.continuous_of_finiteDimensional _
  have near : ∀ g : (Fin 4 → ℝ) → ℝ, Continuous g → 0 < g m → ∀ᶠ x in 𝓝 m, 0 < g x := fun g cg h =>
    continuousAt_const.eventually_lt cg.continuousAt h
  have m0 : r 0 m = 1 / 3 := by rw [rm]; norm_num [ringRow]
  have m1 : r 1 m = 1 / 3 := by rw [rm]; norm_num [ringRow]
  have m2 : r 2 m = 0 := by rw [rm]; norm_num [ringRow]
  have m3 : r 3 m = 0 := by rw [rm]; norm_num [ringRow]
  have c0 := rc 0
  have c1 := rc 1
  have c2 := rc 2
  have c3 := rc 3
  have mix : ∀ (c : Fin 3) (x : Fin 4 → ℝ) (w : Fin 5 → ℝ), (∀ a, 0 ≤ w a) → ∑ a, w a = 1 →
      (∀ i, ∑ a, w a * ((ringRow (ringBlocks c a) i : ℚ) : ℝ) = r i x) →
      x ∈ ⋃ c ∈ {c | ({0, 1, 2} : Finset (Fin 6)) ⊆ Finset.univ.map (ringBlocks c)},
        fills ringBlocks (ringNodes k) c := fun c x w h0 h1 h => by
    refine Set.mem_iUnion₂.mpr ⟨c, all c, ?_⟩
    have e : ∑ a, w a • ringNodes k (ringBlocks c a) = x := by
      ext i
      have := h (ringTurn k i)
      simpa [r, ringNodes, Finset.sum_apply] using this
    rw [← e]
    exact (convex_convexHull ℝ _).sum_mem (fun a _ => h0 a) h1 fun a _ => subset_convexHull ℝ _ ⟨a, rfl⟩
  filter_upwards [near (r 0) c0 (by rw [m0]; norm_num), near (r 1) c1 (by rw [m1]; norm_num),
    near (fun x => 1 - r 0 x - r 1 x - r 2 x - r 3 x) (by fun_prop) (by simp only [m0, m1, m2, m3]; norm_num),
    near (fun x => 1 - r 0 x - r 1 x + r 2 x - (r 3 x - 2 * r 2 x)) (by fun_prop)
      (by simp only [m0, m1, m2, m3]; norm_num),
    near (fun x => 1 - r 0 x - r 1 x + r 3 x / 2 - (r 2 x - r 3 x / 2)) (by fun_prop)
      (by simp only [m0, m1, m2, m3]; norm_num)] with x p0 p1 q0 q1 q2
  by_cases s0 : 0 ≤ r 2 x ∧ 0 ≤ r 3 x
  · refine mix 0 x ![1 - r 0 x - r 1 x - r 2 x - r 3 x, r 0 x, r 1 x, r 2 x, r 3 x] (fun a => ?_) ?_ fun i => ?_
    · fin_cases a
      exacts [q0.le, p0.le, p1.le, s0.1, s0.2]
    · simp [Fin.sum_univ_five]; ring
    · fin_cases i <;> simp [Fin.sum_univ_five, ringBlocks, ringRow]
  by_cases s1 : r 2 x ≤ 0 ∧ 2 * r 2 x ≤ r 3 x
  · refine mix 1 x ![1 - r 0 x - r 1 x + r 2 x - (r 3 x - 2 * r 2 x), r 0 x, r 1 x, r 3 x - 2 * r 2 x, -r 2 x]
      (fun a => ?_) ?_ fun i => ?_
    · fin_cases a
      exacts [q1.le, p0.le, p1.le, by simpa using s1.2, by simpa using s1.1]
    · simp [Fin.sum_univ_five]; ring
    · fin_cases i <;> simp [Fin.sum_univ_five, ringBlocks, ringRow]; ring
  · have s2 : r 3 x ≤ 0 ∧ r 3 x ≤ 2 * r 2 x := by
      rw [not_and_or, not_le, not_le] at s0 s1
      rcases s0 with a | a <;> rcases s1 with b | b <;> constructor <;> linarith
    refine mix 2 x ![1 - r 0 x - r 1 x + r 3 x / 2 - (r 2 x - r 3 x / 2), r 0 x, r 1 x, -(r 3 x / 2),
      r 2 x - r 3 x / 2] (fun a => ?_) ?_ fun i => ?_
    · fin_cases a
      exacts [q2.le, p0.le, p1.le, show 0 ≤ -(r 3 x / 2) by linarith, show 0 ≤ r 2 x - r 3 x / 2 by linarith]
    · simp [Fin.sum_univ_five]; ring
    · fin_cases i <;> simp [Fin.sum_univ_five, ringBlocks, ringRow]

/-- **A flat truss, worked out.** Three blocks around one triangle in flat spacetime have nothing missing there, both
    when the triangle contains time (k = 0) and when it lies in space (k = 1). -/
theorem flat_ring (k : Fin 2) : missing ringBlocks (flatStruts oneTime (ringNodes k)) {0, 1, 2} = 0 :=
  flat_truss_has_no_curvature _ _ _ (by decide) (ring_real k) (ring_surrounds k)

/-- The same for the blocks of §98. -/
theorem flat_ring98 : FullGravity.missing ringBlocks ringLengths {0, 1, 2} = 0 :=
  flat_space_has_no_curvature _ _ _ _ (by decide) ring_placed ring_real98 (ring_surrounds 0)

/-- The two triangles really are of the two kinds: one is compared with a full turn, the other with nothing. -/
theorem flat_ring_kinds : whole (flatStruts oneTime (ringNodes 0)) {0, 1, 2} = 2 * π ∧
    whole (flatStruts oneTime (ringNodes 1)) {0, 1, 2} = 0 := by
  have h : ∀ k, area16 (gap (flatStruts oneTime (ringNodes k))) {0, 1, 2} = if k = 0 then -4 else 4 := fun k => by
    have g : gap (flatStruts oneTime (ringNodes k)) = fun a b =>
        form oneTime (ringNodes k a - ringNodes k b) (ringNodes k a - ringNodes k b) := by
      funext a b; exact flat_gap _ _ _ _
    rw [g, area_edges oneTime (ringNodes k) 0 1 2 (by decide) (by decide) (by decide)]
    fin_cases k <;> simp [form, oneTime, ringNodes, ringRow, ringTurn, Fin.sum_univ_four, Equiv.swap_apply_def]
  constructor
  · rw [whole, h]; norm_num
  · rw [whole, h]; norm_num
end Example

end SpacetimeGravity.FlatSpace

end QTS

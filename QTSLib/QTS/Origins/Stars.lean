/-
  QTS · Stars
  Which stars are crystals, and whether a crystal is best for fusion.
  Section §90 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.ThreeDimensions

open Real Filter Topology

namespace QTS

/-! ## §90 Crystal stars

Two questions: are stars lattices, and does fusion work best in a lattice?

Put nuclei on a closed ring, so that there is no edge, with any gaps between them. Let each pair have an
energy, or a fusion rate, that depends on distance in a convex way: it falls, ever more slowly. Then the
evenly spaced ring has the **least** total (`even_is_least`), and if the curve is strictly convex it is the
only one that does (`only_even_is_least`).

* **Repulsion is such a curve**, so cold charged nuclei settle into a crystal (`repulsion_makes_crystals`).
* **Tunnelling is such a curve**, so at the same density the perfect crystal fuses **slowest**
  (`crystal_fuses_least`). The evenness that makes a crystal calm keeps every pair apart, and fusion feeds
  on close pairs. Jostling only helps (`jostling_helps`).

So the one inequality answers both questions: cold dense matter does form lattices, and at the same
density the perfect lattice is the worst arrangement for fusion, not the best.

What stars like the Sun use is heat. Fusion in a hot gas has one sweet spot of energy (`gamow_peak`), and
more heat always makes it easier (`hotter_fuses_faster`).

Whether a star is a crystal depends on the grip Γ, the repulsion of neighbours over the heat. Simulations
put freezing near Γ = 175. In the core of the Sun Γ is below 1/2 (`sun_is_not_crystal`); in an old white
dwarf it is above 175 (`old_dwarf_is_crystal`).

**What this does not say.** A ring is one-dimensional; in three dimensions the best pattern is a harder
problem. Tunnelling is taken at a fixed decay length. It leaves out electrons in a metal, which weaken the
repulsion, and it leaves out how long fuel can be held together. None of this uses the truss of space: a
crystal star is a lattice of nuclei in space, not evidence that space is a lattice.

**What is known.** All of it is standard physics. Freezing was predicted by Kirzhnits, Abrikosov and
Salpeter about 1960 and seen in Gaia's star survey (Tremblay and others, 2019). -/

section Stars

variable {n : ℕ} [NeZero n]

/-- Distance from nucleus i to the k-th one further round the ring, for gaps g. -/
def reach (g : ZMod n → ℝ) (k : ℕ) (i : ZMod n) : ℝ := ∑ j ∈ Finset.range k, g (i + j)

/-- Total over pairs of a quantity f of their distance, each nucleus with its next m along the ring. -/
def ringSum (f : ℝ → ℝ) (m : ℕ) (g : ZMod n → ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 m, ∑ i, f (reach g k i)

theorem reach_sum (g : ZMod n → ℝ) (k : ℕ) : ∑ i, reach g k i = k * ∑ i, g i := by
  unfold reach
  rw [Finset.sum_comm, Finset.sum_congr rfl fun (j : ℕ) _ =>
    show ∑ i, g (i + (j : ZMod n)) = ∑ i, g i from Equiv.sum_comp (Equiv.addRight (j : ZMod n)) g]
  simp

omit [NeZero n] in
theorem reach_pos (g : ZMod n → ℝ) (hg : ∀ i, 0 < g i) (k : ℕ) (hk : 1 ≤ k) (i : ZMod n) :
    0 < reach g k i :=
  Finset.sum_pos (fun _ _ => hg _) ⟨0, Finset.mem_range.mpr hk⟩

/-- The average of a convex function is at least its value at the average. -/
theorem mean_le (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f) (r : ZMod n → ℝ) (hr : ∀ i, 0 < r i) :
    n * f ((∑ i, r i) / n) ≤ ∑ i, f (r i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h := hf.map_sum_le (t := Finset.univ) (w := fun _ : ZMod n => (1 : ℝ) / n) (p := r)
    (fun _ _ => by positivity) (by simp [hn.ne']) (fun i _ => hr i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [one_div_mul_eq_div, one_div_mul_eq_div, le_div_iff₀ hn] at h
  linarith

/-- **Even spacing has the least total**, for any convex pair law, any number of neighbours and any gaps
    with the same mean d, that is at the same density. -/
theorem even_is_least (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f) (m : ℕ) (g : ZMod n → ℝ)
    (hg : ∀ i, 0 < g i) (d : ℝ) (hd : ∑ i, g i = n * d) : ringSum f m (fun _ : ZMod n => d) ≤ ringSum f m g := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine Finset.sum_le_sum fun k hk => ?_
  have h := mean_le f hf (reach g k) (reach_pos g hg k (Finset.mem_Icc.mp hk).1)
  rw [reach_sum, hd, show (k : ℝ) * (n * d) / n = k * d by field_simp] at h
  simpa [reach] using h

/-- **Only even spacing does**, if the law is strictly convex. -/
theorem only_even_is_least (f : ℝ → ℝ) (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (m : ℕ) (hm : 1 ≤ m)
    (g : ZMod n → ℝ) (hg : ∀ i, 0 < g i) (d : ℝ) (hd : ∑ i, g i = n * d) (i j : ZMod n)
    (uneven : g i ≠ g j) : ringSum f m (fun _ : ZMod n => d) < ringSum f m g := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have weak : ∀ k ∈ Finset.Icc 1 m, ∑ i : ZMod n, f (reach (fun _ : ZMod n => d) k i)
      ≤ ∑ i, f (reach g k i) := fun k hk => by
    have h := mean_le f hf.convexOn (reach g k) (reach_pos g hg k (Finset.mem_Icc.mp hk).1)
    rw [reach_sum, hd, show (k : ℝ) * (n * d) / n = k * d by field_simp] at h
    simpa [reach] using h
  refine Finset.sum_lt_sum weak ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, ?_⟩
  have h := hf.map_sum_lt (t := Finset.univ) (w := fun _ : ZMod n => (1 : ℝ) / n) (p := g)
    (fun _ _ => by positivity) (by simp [hn.ne']) (fun i _ => hg i)
    ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, uneven⟩
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [one_div_mul_eq_div, one_div_mul_eq_div, hd, mul_div_cancel_left₀ _ hn.ne', lt_div_iff₀ hn] at h
  simp [reach]
  linarith

/-- Repulsion q²/r is strictly convex. -/
theorem repulsion_convex (q : ℝ) (hq : q ≠ 0) : StrictConvexOn ℝ (Set.Ioi 0) fun r => q ^ 2 / r := by
  have h := strictConvexOn_zpow (m := -1) (by norm_num) (by norm_num)
  refine ⟨h.1, fun x hx y hy xy a b ha hb ab => ?_⟩
  have := mul_lt_mul_of_pos_left (h.2 hx hy xy ha hb ab) (by positivity : 0 < q ^ 2)
  simp only [zpow_neg_one, smul_eq_mul] at this ⊢
  calc q ^ 2 / (a * x + b * y) = q ^ 2 * (a * x + b * y)⁻¹ := div_eq_mul_inv _ _
    _ < q ^ 2 * (a * x⁻¹ + b * y⁻¹) := this
    _ = a * (q ^ 2 / x) + b * (q ^ 2 / y) := by ring

/-- Tunnelling over a distance r, with decay rate κ and prefactor A, is strictly convex. -/
theorem tunnelling_convex (A κ : ℝ) (hA : 0 < A) (hκ : κ ≠ 0) :
    StrictConvexOn ℝ (Set.Ioi 0) fun r => A * exp (-κ * r) := by
  refine ⟨convex_Ioi 0, fun x _ y _ xy a b ha hb ab => ?_⟩
  have ne : -κ * x ≠ -κ * y := fun h => xy (mul_left_cancel₀ (neg_ne_zero.mpr hκ) h)
  have := mul_lt_mul_of_pos_left
    (strictConvexOn_exp.2 (Set.mem_univ (-κ * x)) (Set.mem_univ (-κ * y)) ne ha hb ab) hA
  simp only [smul_eq_mul] at this ⊢
  rw [show -κ * (a * x + b * y) = a * (-κ * x) + b * (-κ * y) by ring]
  linarith

/-- **Repulsion makes crystals**: of all rings with the same density, only the even one has the least
    energy. -/
theorem repulsion_makes_crystals (q : ℝ) (hq : q ≠ 0) (m : ℕ) (hm : 1 ≤ m) (g : ZMod n → ℝ)
    (hg : ∀ i, 0 < g i) (d : ℝ) (hd : ∑ i, g i = n * d) (i j : ZMod n) (uneven : g i ≠ g j) :
    ringSum (fun r => q ^ 2 / r) m (fun _ : ZMod n => d) < ringSum (fun r => q ^ 2 / r) m g :=
  only_even_is_least _ (repulsion_convex q hq) m hm g hg d hd i j uneven

/-- **The perfect crystal fuses least**: every uneven arrangement of the same density tunnels more. -/
theorem crystal_fuses_least (A κ : ℝ) (hA : 0 < A) (hκ : κ ≠ 0) (m : ℕ) (hm : 1 ≤ m) (g : ZMod n → ℝ)
    (hg : ∀ i, 0 < g i) (d : ℝ) (hd : ∑ i, g i = n * d) (i j : ZMod n) (uneven : g i ≠ g j) :
    ringSum (fun r => A * exp (-κ * r)) m (fun _ : ZMod n => d)
      < ringSum (fun r => A * exp (-κ * r)) m g :=
  only_even_is_least _ (tunnelling_convex A κ hA hκ) m hm g hg d hd i j uneven

end Stars

/-- Jostling helps: a gap that swings by s either way tunnels cosh(κs) times as much on average. -/
theorem jostling_helps (A κ d s : ℝ) :
    (A * exp (-κ * (d - s)) + A * exp (-κ * (d + s))) / 2 = A * exp (-κ * d) * cosh (κ * s) := by
  rw [cosh_eq, show -κ * (d - s) = -κ * d + κ * s by ring, show -κ * (d + s) = -κ * d + -(κ * s) by ring,
    exp_add, exp_add]
  ring

/-! ### Why hot gas fuses well -/

/-- **The sweet spot of hot fusion** (Gamow, 1928). In a gas of heat τ = kT few pairs have much energy E,
    which costs E/τ, and slow pairs rarely tunnel, which costs b/√E. Write E = s². The total cost is least
    at just one energy, s₀² with 2s₀³ = bτ, and it is 3s₀²/τ there. -/
theorem gamow_peak (b τ s s₀ : ℝ) (hτ : 0 < τ) (hs : 0 < s) (h0 : 0 < s₀) (peak : 2 * s₀ ^ 3 = b * τ) :
    3 * s₀ ^ 2 / τ ≤ s ^ 2 / τ + b / s ∧ (s ^ 2 / τ + b / s = 3 * s₀ ^ 2 / τ ↔ s = s₀) := by
  have e : s ^ 2 / τ + b / s = 3 * s₀ ^ 2 / τ + (s - s₀) ^ 2 * (s + 2 * s₀) / (τ * s) := by
    have : b = 2 * s₀ ^ 3 / τ := by rw [peak]; field_simp
    rw [this]; field_simp; ring
  constructor
  · rw [e]; have : 0 ≤ (s - s₀) ^ 2 * (s + 2 * s₀) / (τ * s) := by positivity
    linarith
  · rw [e, add_eq_left, div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero,
      or_iff_left (by positivity), sq_eq_zero_iff, sub_eq_zero]

/-- **Hotter is easier**: the least cost falls as the gas heats up. -/
theorem hotter_fuses_faster (b τ τ' s₀ s₁ : ℝ) (hb : 0 < b) (hτ : 0 < τ) (hot : τ < τ') (h0 : 0 < s₀)
    (h1 : 0 < s₁) (peak : 2 * s₀ ^ 3 = b * τ) (peak' : 2 * s₁ ^ 3 = b * τ') :
    3 * s₁ ^ 2 / τ' < 3 * s₀ ^ 2 / τ := by
  have hτ' := hτ.trans hot
  have u : ∀ s t : ℝ, 0 < s → 0 < t → 2 * s ^ 3 = b * t → 3 * s ^ 2 / t = 3 * b / (2 * s) :=
    fun s t hs ht h => by rw [div_eq_div_iff ht.ne' (by positivity)]; linarith
  rw [u _ _ h1 hτ' peak', u _ _ h0 hτ peak]
  have : s₀ < s₁ := by
    refine lt_of_pow_lt_pow_left₀ 3 h1.le ?_
    have := mul_lt_mul_of_pos_left hot hb
    linarith
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

/-! ### Which stars are frozen -/

/-- The grip: repulsion of neighbours of charge Z at distance a, over the heat k T. Here
    2.307 × 10⁻²⁸ J m is e²/(4πε₀) and 1.381 × 10⁻²³ J/K is Boltzmann's constant. -/
noncomputable def coulombGrip (Z a T : ℝ) : ℝ := Z ^ 2 * 2.307e-28 / (a * (1.381e-23 * T))

/-- **The Sun is not a crystal.** In its core at 15 million kelvin, with at most 1.5 × 10³² nuclei per
    cubic metre, the grip is below 1/2, even if all of them were helium. -/
theorem sun_is_not_crystal (Z a N : ℝ) (hZ0 : 0 ≤ Z) (hZ : Z ≤ 2) (ha : 0 < a) (hN : 0 < N)
    (dense : N ≤ 1.5e32) (spacing : 4 / 3 * π * a ^ 3 * N = 1) : coulombGrip Z a 1.5e7 < 1 / 2 := by
  have low : 1e-11 < a := by
    by_contra h
    have h3 : a ^ 3 ≤ (1e-11) ^ 3 := pow_le_pow_left₀ ha.le (not_lt.mp h) 3
    have : 4 / 3 * π * a ^ 3 * N ≤ 4 / 3 * 3.15 * (1e-11) ^ 3 * 1.5e32 := by
      have := pi_lt_d2
      gcongr
    norm_num at this; linarith
  rw [coulombGrip, div_lt_iff₀ (by positivity)]
  have : Z ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hZ0 hZ 2
  nlinarith

/-- **An old white dwarf is a crystal.** With a carbon core (Z = 6) of at least 5 × 10³⁴ nuclei per cubic
    metre, about a million times as dense as water, cooled to 1.9 million kelvin or less, the grip is
    above 175. -/
theorem old_dwarf_is_crystal (a N T : ℝ) (ha : 0 < a) (hT : 0 < T) (cold : T ≤ 1.9e6)
    (dense : 5e34 ≤ N) (spacing : 4 / 3 * π * a ^ 3 * N = 1) : 175 < coulombGrip 6 a T := by
  have high : a < 1.7e-12 := by
    by_contra h
    have h3 : (1.7e-12) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 3
    have : 4 / 3 * 3.14 * (1.7e-12) ^ 3 * 5e34 ≤ 4 / 3 * π * a ^ 3 * N := by
      have := pi_gt_d2
      gcongr
    norm_num at this; linarith
  rw [coulombGrip, lt_div_iff₀ (by positivity)]
  have : a * T ≤ 1.7e-12 * 1.9e6 := by gcongr
  nlinarith

end QTS

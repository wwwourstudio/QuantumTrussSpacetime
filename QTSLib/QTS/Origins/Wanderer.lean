/-
  QTS · Wanderer
  Gravity wells and random walks; what mass does to the ticks.
  Section §87 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.Falling

open Real Filter Topology

namespace QTS

/-! ## §87 The wanderer

Found by an audit of the earlier sections: escape (§48), heat (§62) and the three dimensions of space
(§65) are one fact.

Let a walker hop at random from node to node, choosing each strut in proportion to its weight w. It
starts at the mass M and is lost when it reaches the edge of the region. Then, for a truss of any shape,

  depth of the well × total weight of the struts at the mass × chance of never coming back = 4πGM

(`well_depth`). Here `home n x` is the chance that the walker at x reaches the mass within n hops before
it is lost; `homing` is its limit.

* A mass can be escaped exactly when a walker starting there can get lost for good, however large the
  region (`escape_iff_lost`). Which trusses allow that is the subject of §89: three dimensions do, a
  plane does not. That is §65 without its assumption of round shells.
* The weight of the struts at the mass is also their entanglement, up to a constant (§9). So for a given
  mass, more entanglement makes a shallower well (`depth_from_entanglement`).
* The well has a bottom. In weak gravity a single node on a cubic truss of Planck-length struts cannot
  hold a quarter of a Planck mass without an escape speed above that of light (`node_mass_limit`).

A second fact came out of the same audit. Mass and perfect light exclude each other: the largest tick
number 1/3, at which light along a body diagonal has no lag, is allowed only if nothing has mass
(`mass_spoils_perfect_light`).

**What is known.** The link between walks, resistance and finite-energy flows is classical (Pólya 1921,
Nash-Williams 1959, Lyons 1983), and so is a ceiling on mass from discrete time (Jaroszkiewicz and
Norton 1997). The reading in terms of gravity was not found in a short search of the literature, which
is no proof that it is new. -/

section Wanderer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total weight of the struts at a node. -/
def grip (w : V → V → ℝ) (x : V) : ℝ := ∑ y, w x y

/-- One hop: the average over neighbours, each weighted by its strut. -/
noncomputable def hop (w : V → V → ℝ) (u : V → ℝ) (x : V) : ℝ := (∑ y, w x y * u y) / grip w x

/-- Chance that a walker at x reaches a within n hops, before it is lost at the edge. -/
noncomputable def home (w : V → V → ℝ) (a : V) (edge : Finset V) : ℕ → V → ℝ
  | 0, x => if x = a then 1 else 0
  | n + 1, x => if x = a then 1 else if x ∈ edge then 0 else hop w (home w a edge n) x

omit [DecidableEq V] in
theorem hop_mono (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (u v : V → ℝ) (h : ∀ x, u x ≤ v x) (x : V) :
    hop w u x ≤ hop w v x :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hw x y))
    (Finset.sum_nonneg fun y _ => hw x y)

omit [DecidableEq V] in
theorem hop_range (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (u : V → ℝ) (h : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (x : V) : 0 ≤ hop w u x ∧ hop w u x ≤ 1 := by
  have g : 0 ≤ grip w x := Finset.sum_nonneg fun y _ => hw x y
  refine ⟨div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hw x y) (h y).1) g, ?_⟩
  refine div_le_one_of_le₀ (Finset.sum_le_sum fun y _ => ?_) g
  exact mul_le_of_le_one_right (hw x y) (h y).2

theorem home_range (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (n : ℕ) (x : V) :
    0 ≤ home w a edge n x ∧ home w a edge n x ≤ 1 := by
  induction n generalizing x with
  | zero => unfold home; split_ifs <;> norm_num
  | succ n ih =>
    unfold home; split_ifs
    · norm_num
    · norm_num
    · exact hop_range w hw _ ih x

/-- More hops, more chance to get home. -/
theorem home_mono (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (x : V) :
    Monotone fun n => home w a edge n x := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing x with
  | zero =>
    by_cases h : x = a
    · simp [home, h]
    · simpa [home, h] using (home_range w hw a edge 1 x).1
  | succ n ih =>
    show home w a edge (n + 1) x ≤ home w a edge (n + 1 + 1) x
    rw [home, home]; split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact hop_mono w hw _ _ ih x

/-- Chance that a walker at x ever reaches a. -/
noncomputable def homing (w : V → V → ℝ) (a : V) (edge : Finset V) (x : V) : ℝ :=
  ⨆ n, home w a edge n x

theorem home_tendsto (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (x : V) :
    Tendsto (fun n => home w a edge n x) atTop (𝓝 (homing w a edge x)) :=
  tendsto_atTop_ciSup (home_mono w hw a edge x) ⟨1, by rintro _ ⟨n, rfl⟩; exact (home_range w hw a edge n x).2⟩

theorem homing_range (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (x : V) :
    0 ≤ homing w a edge x ∧ homing w a edge x ≤ 1 :=
  ⟨ge_of_tendsto' (home_tendsto w hw a edge x) fun n => (home_range w hw a edge n x).1,
    le_of_tendsto' (home_tendsto w hw a edge x) fun n => (home_range w hw a edge n x).2⟩

theorem homing_start (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) :
    homing w a edge a = 1 :=
  tendsto_nhds_unique (home_tendsto w hw a edge a)
    (tendsto_const_nhds.congr fun n => by cases n <;> simp [home])

theorem homing_edge (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (ha : a ∉ edge)
    (x : V) (hx : x ∈ edge) : homing w a edge x = 0 :=
  tendsto_nhds_unique (home_tendsto w hw a edge x)
    (tendsto_const_nhds.congr fun n => by
      have : x ≠ a := fun h => ha (h ▸ hx)
      cases n <;> simp [home, this, hx])

/-- Elsewhere the chance is the average of the chances next door. -/
theorem homing_hop (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) (x : V)
    (hx : x ∉ edge) (hxa : x ≠ a) : homing w a edge x = hop w (homing w a edge) x := by
  refine tendsto_nhds_unique ((home_tendsto w hw a edge x).comp (tendsto_add_atTop_nat 1)) ?_
  have : Tendsto (fun n => hop w (home w a edge n) x) atTop (𝓝 (hop w (homing w a edge) x)) :=
    (tendsto_finsetSum _ fun y _ => (home_tendsto w hw a edge y).const_mul (w x y)).div_const _
  exact this.congr fun n => by simp [home, hx, hxa]

/-- Chance that a walker starting at a never comes back. -/
noncomputable def lost (w : V → V → ℝ) (a : V) (edge : Finset V) : ℝ := 1 - hop w (homing w a edge) a

theorem lost_range (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a : V) (edge : Finset V) :
    0 ≤ lost w a edge ∧ lost w a edge ≤ 1 := by
  have := hop_range w hw _ (homing_range w hw a edge) a
  exact ⟨by unfold lost; linarith, by unfold lost; linarith⟩

omit [DecidableEq V] in
theorem lap_hop (w : V → V → ℝ) (u : V → ℝ) (x : V) (hg : grip w x ≠ 0) :
    lap w u x = grip w x * (hop w u x - u x) := by
  rw [mul_sub, hop, mul_div_cancel₀ _ hg, lap, grip, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **The well and the wanderer.** On a truss of any shape, the depth of the well of a mass M at a,
    times the strut weight at a, times the chance that a random walker from a never returns, is 4πGM.
    The potential is measured from the edge. -/
theorem well_depth (G M : ℝ) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (a : V) (edge : Finset V) (ha : a ∉ edge) (hg : ∀ x, 0 < grip w x) (φ : V → ℝ)
    (rim : ∀ x ∈ edge, φ x = 0)
    (field : ∀ x, x ∉ edge → lap w φ x = 4 * π * G * if x = a then M else 0) :
    -φ a * grip w a * lost w a edge = 4 * π * G * M := by
  have green := lap_selfadjoint w hs (homing w a edge) φ
  have l : ∑ x, homing w a edge x * lap w φ x = 4 * π * G * M := by
    rw [Finset.sum_eq_single a]
    · rw [homing_start w hw, field a ha, ite_eq_left rfl, one_mul]
    · intro x _ hx
      by_cases he : x ∈ edge
      · rw [homing_edge w hw a edge ha x he, zero_mul]
      · rw [field x he, ite_eq_right hx]; ring
    · simp
  have r : ∑ x, φ x * lap w (homing w a edge) x = -φ a * grip w a * lost w a edge := by
    rw [Finset.sum_eq_single a]
    · rw [lap_hop w _ a (hg a).ne', homing_start w hw, lost]; ring
    · intro x _ hx
      by_cases he : x ∈ edge
      · rw [rim x he, zero_mul]
      · rw [lap_hop w _ x (hg x).ne', ← homing_hop w hw a edge x he hx]; ring
    · simp
  rw [← r, ← green, l]

/-- The well in terms of entanglement: the struts at the mass carry entropy s × weight (§9), so more
    entanglement makes a shallower well. -/
theorem depth_from_entanglement (G M s : ℝ) (hs0 : 0 < s) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (a : V) (edge : Finset V) (ha : a ∉ edge) (hg : ∀ x, 0 < grip w x)
    (hl : 0 < lost w a edge) (φ : V → ℝ) (rim : ∀ x ∈ edge, φ x = 0)
    (field : ∀ x, x ∉ edge → lap w φ x = 4 * π * G * if x = a then M else 0) :
    -φ a = 4 * π * G * M * s / ((s * grip w a) * lost w a edge) := by
  have h := well_depth G M w hw hs a edge ha hg φ rim field
  have := hg a
  rw [eq_div_iff (by positivity), ← h]; ring

/-- Mass on one node: where the escape speed stays below c, the mass is at most W c²/(8πG). -/
theorem node_mass_bound (G M c : ℝ) (hG : 0 < G) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (a : V) (edge : Finset V) (ha : a ∉ edge) (hg : ∀ x, 0 < grip w x)
    (φ : V → ℝ) (rim : ∀ x ∈ edge, φ x = 0)
    (field : ∀ x, x ∉ edge → lap w φ x = 4 * π * G * if x = a then M else 0)
    (slow : 2 * -φ a ≤ c ^ 2) : M ≤ grip w a * c ^ 2 / (8 * π * G) := by
  have h := well_depth G M w hw hs a edge ha hg φ rim field
  have g := hg a
  obtain ⟨l0, l1⟩ := lost_range w hw a edge
  have hπ := pi_pos
  rw [le_div_iff₀ (by positivity)]
  have b : 2 * -φ a * (grip w a * lost w a edge) ≤ c ^ 2 * (grip w a * lost w a edge) :=
    mul_le_mul_of_nonneg_right slow (by positivity)
  have b2 : c ^ 2 * (grip w a * lost w a edge) ≤ c ^ 2 * (grip w a * 1) := by gcongr
  nlinarith

/-- A node with six struts of Planck length and Planck area holds less than a quarter of a Planck mass
    √(ħc/G), if its escape speed stays below c in weak gravity. -/
theorem node_mass_limit (K : Consts) (M : ℝ) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (a : V) (edge : Finset V) (ha : a ∉ edge) (hg : ∀ x, 0 < grip w x)
    (six : grip w a = 6 * lp K) (φ : V → ℝ) (rim : ∀ x ∈ edge, φ x = 0)
    (field : ∀ x, x ∉ edge → lap w φ x = 4 * π * K.G * if x = a then M else 0)
    (slow : 2 * -φ a ≤ K.c ^ 2) : M < √(K.ħ * K.c / K.G) / 4 := by
  have hc := K.c_pos
  have hG := K.G_pos
  have hh := K.ħ_pos
  have b := node_mass_bound K.G M K.c hG w hw hs a edge ha hg φ rim field slow
  have e : lp K * K.c ^ 2 / K.G = √(K.ħ * K.c / K.G) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by have := lp_pos K; positivity)]
    have := lp_sq K
    rw [show lp K * K.c ^ 2 / K.G * (lp K * K.c ^ 2 / K.G) = lp K ^ 2 * K.c ^ 4 / K.G ^ 2 by ring,
      this, lp2]
    field_simp
  rw [six, show 6 * lp K * K.c ^ 2 / (8 * π * K.G) = lp K * K.c ^ 2 / K.G * (3 / (4 * π)) by
    field_simp; ring, e] at b
  have p : 0 < √(K.ħ * K.c / K.G) := by positivity
  refine b.trans_lt ?_
  rw [div_eq_mul_inv _ (4 : ℝ)]
  refine mul_lt_mul_of_pos_left ?_ p
  rw [div_lt_iff₀ (by positivity)]
  linarith [pi_gt_three]

end Wanderer

/-- **Escape and the lost walker.** Take larger and larger regions around a mass, of any shape. The
    energy needed to leave stays bounded exactly when the chance of getting lost stays above some
    p > 0. -/
theorem escape_iff_lost (G M W : ℝ) (hG : 0 < G) (hM : 0 < M) (hW : 0 < W) (V : ℕ → Type*)
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (w : ∀ n, V n → V n → ℝ)
    (hw : ∀ n x y, 0 ≤ w n x y) (hs : ∀ n x y, w n x y = w n y x) (a : ∀ n, V n)
    (edge : ∀ n, Finset (V n)) (ha : ∀ n, a n ∉ edge n) (hg : ∀ n x, 0 < grip (w n) x)
    (same : ∀ n, grip (w n) (a n) = W) (φ : ∀ n, V n → ℝ) (rim : ∀ n, ∀ x ∈ edge n, φ n x = 0)
    (field : ∀ n x, x ∉ edge n → lap (w n) (φ n) x = 4 * π * G * if x = a n then M else 0) :
    (∃ D, ∀ n, -φ n (a n) ≤ D) ↔ ∃ p > 0, ∀ n, p ≤ lost (w n) (a n) (edge n) := by
  have hc : 0 < 4 * π * G * M := by have := pi_pos; positivity
  have h : ∀ n, -φ n (a n) * W * lost (w n) (a n) (edge n) = 4 * π * G * M := fun n => by
    rw [← same n]; exact well_depth G M (w n) (hw n) (hs n) _ _ (ha n) (hg n) _ (rim n) (field n)
  have l0 : ∀ n, 0 ≤ lost (w n) (a n) (edge n) := fun n => (lost_range _ (hw n) _ _).1
  constructor
  · rintro ⟨D, hD⟩
    have hD1 : 0 < |D| + 1 := by positivity
    refine ⟨4 * π * G * M / ((|D| + 1) * W), by positivity, fun n => ?_⟩
    rw [div_le_iff₀ (by positivity), ← h n]
    have : -φ n (a n) ≤ |D| + 1 := (hD n).trans ((le_abs_self D).trans (by linarith))
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hW.le (l0 n))
    linarith
  · rintro ⟨p, hp, hl⟩
    refine ⟨4 * π * G * M / (W * p), fun n => ?_⟩
    rw [le_div_iff₀ (by positivity), ← h n]
    have d : 0 ≤ -φ n (a n) := by
      by_contra hn
      have := mul_nonneg hW.le (l0 n)
      have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hn).le this
      linarith [h n]
    have := mul_le_mul_of_nonneg_left (hl n) (mul_nonneg d hW.le)
    linarith

/-! ### Mass and perfect light -/

/-- With squared mass M, every wave on a cubic truss has a real tone iff λ(12 + M) ≤ 4. -/
theorem massive_tick_limit (lam M : ℝ) (hl : 0 < lam) :
    (∀ θ : Fin 3 → ℝ, lam * (∑ i, sin (θ i / 2) ^ 2 + M / 4) ≤ 1) ↔ M ≤ 4 * (1 / lam - 3) := by
  have e : M ≤ 4 * (1 / lam - 3) ↔ lam * (3 + M / 4) ≤ 1 := by
    rw [show 4 * (1 / lam - 3) = (4 - 12 * lam) / lam by field_simp; ring, le_div_iff₀ hl]
    constructor <;> intro h <;> linarith
  rw [e]
  constructor
  · intro h; simpa using h fun _ => π
  · intro h θ
    have : ∑ i, sin (θ i / 2) ^ 2 ≤ 3 :=
      (Finset.sum_le_sum fun i _ => sin_sq_le_one (θ i / 2)).trans (by simp)
    exact (mul_le_mul_of_nonneg_left (by linarith) hl.le).trans h

/-- **Mass spoils perfect light.** Light along a body diagonal lags by the factor 1/3 − λ (§68). If
    anything has mass, every wave being stable, that lag is at least λM/12: it cannot vanish. -/
theorem mass_spoils_perfect_light (lam M : ℝ) (hl : 0 < lam) (hM : 0 < M)
    (stable : ∀ θ : Fin 3 → ℝ, lam * (∑ i, sin (θ i / 2) ^ 2 + M / 4) ≤ 1) :
    lam * M / 12 ≤ 1 / 3 - lam ∧ lam < 1 / 3 := by
  have h := stable fun _ => π
  simp at h
  have : 0 < lam * M := mul_pos hl hM
  constructor <;> linarith

end QTS

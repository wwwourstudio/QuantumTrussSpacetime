/-
  QTS · DebrisRemoval
  How much space junk to remove, which first, and what it costs.
  Sections §52 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.RadiationAndLensing

open Real Filter Topology

namespace QTS

/-! ## §52 Clearing space junk

Four questions for a clean-up campaign.

**How much?** In the simplest Kessler model the number N of objects changes at the rate
L − (1/τ + ρ)N + βN²: launches L, natural decay in time τ, active removal of a fraction ρ per
year, and collisions β. A steady state exists iff 1/τ + ρ ≥ 2√(βL) (`removal_needed`). Below that
the population grows from every starting point.

**Which first?** Let w x y be the collision risk of the pair x, y. Removing a set A removes the
risk inside A plus the *cut* between A and the rest, the same cut as in §9 (`removedRisk_eq`).
Taking the objects of highest individual risk removes at least half of what the best possible
choice of the same size would (`greedy_half`).

**What does it cost?** Lowering perigee from r₁ to r₂ takes
Δv = √(μ/r₁)(1 − √(2r₂/(r₁ + r₂))), and propellant follows the rocket equation.

**How long without an engine?** With constant air density, √(radius) falls at a constant rate, so
a drag sail that multiplies area-to-mass divides the time by the same factor.

These are standard models with one kind of object, one altitude band and averaged risk. Real
planning needs measured L, τ, β and w, and a full simulation; NASA's (Liou et al.) find that
removing about five large objects a year roughly stabilises low Earth orbit. -/

/-- Rate of change of the debris count; k = 1/τ + ρ is the total clearing rate. -/
noncomputable def debrisRate (L k β N : ℝ) : ℝ := L - k * N + β * N ^ 2

/-- Too little clearing: the population grows whatever its size. -/
theorem kessler_runaway (L k β N : ℝ) (hβ : 0 < β) (h : k ^ 2 < 4 * β * L) :
    0 < debrisRate L k β N := by
  unfold debrisRate
  have h1 : 0 < 4 * β * (L - k * N + β * N ^ 2) := by nlinarith [sq_nonneg (2 * β * N - k)]
  exact pos_of_mul_pos_right h1 (by positivity)

/-- A steady population exists iff k² ≥ 4βL. -/
theorem steady_iff (L k β : ℝ) (hk : 0 < k) (hβ : 0 < β) :
    (∃ N > 0, debrisRate L k β N = 0) ↔ 4 * β * L ≤ k ^ 2 := by
  constructor
  · rintro ⟨N, _, hN⟩
    by_contra h
    exact (kessler_runaway L k β N hβ (not_le.mp h)).ne' hN
  · intro h
    have hs := Real.sq_sqrt (sub_nonneg.mpr h)
    refine ⟨(k + Real.sqrt (k ^ 2 - 4 * β * L)) / (2 * β), by positivity, ?_⟩
    unfold debrisRate
    generalize Real.sqrt (k ^ 2 - 4 * β * L) = q at hs ⊢
    field_simp
    linarith

/-- Removal needed: with decay time τ, the smallest removal fraction per year that allows a
    steady population is 2√(βL) − 1/τ. -/
theorem removal_needed (L τ ρ β : ℝ) (hL : 0 < L) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hβ : 0 < β) :
    (∃ N > 0, debrisRate L (1 / τ + ρ) β N = 0) ↔ 2 * Real.sqrt (β * L) - 1 / τ ≤ ρ := by
  have hk : 0 < 1 / τ + ρ := by positivity
  rw [steady_iff L _ β hk hβ]
  have e : 4 * β * L = (2 * Real.sqrt (β * L)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [e, sq_le_sq₀ (by positivity) hk.le, sub_le_iff_le_add, add_comm ρ]

/-- Tipping point: above N₊ = (k + √(k² − 4βL))/(2β) collisions outrun clearing, even when a
    steady state exists. Clean-up has to happen before N₊ is passed. -/
theorem tipping_point (L k β N : ℝ) (hβ : 0 < β) (h : 4 * β * L ≤ k ^ 2)
    (hN : (k + Real.sqrt (k ^ 2 - 4 * β * L)) / (2 * β) < N) : 0 < debrisRate L k β N := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr h)
  have h0 := Real.sqrt_nonneg (k ^ 2 - 4 * β * L)
  rw [div_lt_iff₀ (by positivity)] at hN
  have h1 : 0 < 4 * β * (L - k * N + β * N ^ 2) := by
    nlinarith [mul_pos (sub_pos.mpr hN) (sub_pos.mpr hN)]
  exact pos_of_mul_pos_right h1 (by positivity)

section Targets
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Collision risk among the objects of B, each pair counted once (w x x = 0 is intended). -/
noncomputable def pairRisk (w : V → V → ℝ) (B : Finset V) : ℝ :=
  (∑ x ∈ B, ∑ y ∈ B, w x y) / 2

/-- Risk that disappears when the objects of A are removed. -/
noncomputable def removedRisk (w : V → V → ℝ) (A : Finset V) : ℝ :=
  pairRisk w Finset.univ - pairRisk w Aᶜ

/-- One object's own risk: the sum over everything it could hit. -/
def objectRisk (w : V → V → ℝ) (x : V) : ℝ := ∑ y, w x y

/-- Removed risk = risk inside A + the cut between A and the rest. -/
theorem removedRisk_eq (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (A : Finset V) :
    removedRisk w A = pairRisk w A + cutEntropy w A := by
  have hsw : ∑ x ∈ Aᶜ, ∑ y ∈ A, w x y = ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hs y x
  have htot : ∑ x, ∑ y, w x y = (∑ x ∈ A, ∑ y ∈ A, w x y + ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y)
      + (∑ x ∈ Aᶜ, ∑ y ∈ A, w x y + ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, w x y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_sum_compl A]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => (Finset.sum_add_sum_compl A _).symm
  rw [cut_eq]; unfold removedRisk pairRisk
  rw [htot, hsw]; ring

/-- Adding up individual risks counts the pairs inside A twice. -/
theorem sum_objectRisk (w : V → V → ℝ) (A : Finset V) :
    ∑ x ∈ A, objectRisk w x = 2 * pairRisk w A + cutEntropy w A := by
  rw [cut_eq]; unfold objectRisk pairRisk
  rw [mul_div_cancel₀ _ two_ne_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_add_sum_compl A _).symm

omit [Fintype V] in
/-- If every object of T scores at least as high as every object outside T, then T has the
    largest total score among sets of its size. -/
theorem top_sum_max (f : V → ℝ) (S T : Finset V) (hc : S.card = T.card)
    (htop : ∀ t ∈ T, ∀ s, s ∉ T → f s ≤ f t) : ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x := by
  have h1 : (S \ T).card = (T \ S).card := by
    have a := Finset.card_sdiff_add_card_inter S T
    have b := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at b; omega
  have h2 : ∑ x ∈ S \ T, f x ≤ ∑ x ∈ T \ S, f x := by
    let e := Finset.equivOfCardEq h1
    rw [← Finset.sum_coe_sort (S \ T), ← Finset.sum_coe_sort (T \ S), ← e.sum_comp]
    exact Finset.sum_le_sum fun x _ =>
      htop _ (Finset.mem_sdiff.mp (e x).2).1 _ (Finset.mem_sdiff.mp x.2).2
  have a := Finset.sum_inter_add_sum_sdiff S T f
  have b := Finset.sum_inter_add_sum_sdiff T S f
  rw [Finset.inter_comm] at b; linarith

/-- Greedy guarantee: removing the objects of highest individual risk removes at least half as
    much risk as any other choice of the same number of objects. -/
theorem greedy_half (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (S T : Finset V) (hc : S.card = T.card)
    (htop : ∀ t ∈ T, ∀ s, s ∉ T → objectRisk w s ≤ objectRisk w t) :
    removedRisk w S / 2 ≤ removedRisk w T := by
  have h := top_sum_max (objectRisk w) S T hc htop
  rw [sum_objectRisk, sum_objectRisk] at h
  rw [removedRisk_eq w hs, removedRisk_eq w hs]
  have p : 0 ≤ pairRisk w S := div_nonneg
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hw x y) zero_le_two
  linarith [cut_nonneg w hw T]

end Targets

/-- Speed change to drop perigee from a circular orbit of radius r₁ to radius r₂. -/
noncomputable def deorbitDv (μ r₁ r₂ : ℝ) : ℝ :=
  Real.sqrt (μ / r₁) * (1 - Real.sqrt (2 * r₂ / (r₁ + r₂)))

/-- `deorbitDv` from orbital energy: the transfer ellipse has semi-major axis (r₁ + r₂)/2, and its
    speed v at r₁ obeys v² = μ(2/r₁ − 2/(r₁ + r₂)). -/
theorem deorbitDv_eq (μ r₁ r₂ vc v : ℝ) (hμ : 0 < μ) (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hc : 0 ≤ vc)
    (hv : 0 ≤ v) (circ : vc ^ 2 = μ / r₁) (visviva : v ^ 2 = μ * (2 / r₁ - 2 / (r₁ + r₂))) :
    vc - v = deorbitDv μ r₁ r₂ := by
  have e1 : vc = Real.sqrt (μ / r₁) := by rw [← circ, Real.sqrt_sq hc]
  have e2 : v = Real.sqrt (μ / r₁) * Real.sqrt (2 * r₂ / (r₁ + r₂)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hv, visviva]
    congr 1; field_simp; ring
  unfold deorbitDv; rw [mul_sub, mul_one, ← e1]; rw [← e1] at e2; rw [e2]

/-- From 800 km altitude to a 50 km perigee costs between 207 and 209 m/s. -/
theorem deorbit_800km : 207 < deorbitDv (SI.G * 5.972e24) 7171000 6421000 ∧
    deorbitDv (SI.G * 5.972e24) 7171000 6421000 < 209 := by
  have a1 : 7455 < Real.sqrt (SI.G * 5.972e24 / 7171000) := by
    apply Real.lt_sqrt_of_sq_lt; norm_num [SI]
  have a2 : Real.sqrt (SI.G * 5.972e24 / 7171000) < 7456 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [SI]
  have b1 : 0.972 < Real.sqrt (2 * 6421000 / (7171000 + 6421000)) := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have b2 : Real.sqrt (2 * 6421000 / (7171000 + 6421000)) < 0.9721 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold deorbitDv
  constructor <;> nlinarith

/-- Rocket equation: burning from total mass m₀ to m₁ gives Δv = u ln(m₀/m₁), so the propellant
    is m₁(e^(Δv/u) − 1). -/
theorem propellant_needed (m₀ m₁ u dv : ℝ) (h0 : 0 < m₀) (h1 : 0 < m₁) (hu : 0 < u)
    (rocket : dv = u * Real.log (m₀ / m₁)) : m₀ - m₁ = m₁ * (Real.exp (dv / u) - 1) := by
  rw [rocket, mul_div_cancel_left₀ _ hu.ne', Real.exp_log (by positivity)]; field_simp

/-- Drag decay ṙ = −Bδ√(μr), with area-to-mass factor B and air density δ, lowers √r at the
    constant rate Bδ√μ/2. -/
theorem drag_decay (r : ℝ → ℝ) (μ B δ t : ℝ) (hμ : 0 < μ) (hr : 0 < r t)
    (law : HasDerivAt r (-(B * δ * Real.sqrt (μ * r t))) t) :
    HasDerivAt (fun s => Real.sqrt (r s)) (-(B * δ * Real.sqrt μ / 2)) t := by
  refine (law.sqrt hr.ne').congr_deriv ?_
  have := Real.sqrt_pos.mpr hr
  rw [Real.sqrt_mul hμ.le]; field_simp

/-- Catching debris: when a catcher of mass M grabs mass m at relative speed u, the net or arm
    must absorb energy ½·mM/(m + M)·u². -/
theorem capture_energy (m M u v : ℝ) (hm : 0 < m) (hM : 0 < M)
    (momentum : (m + M) * v = m * u) :
    m * u ^ 2 / 2 - (m + M) * v ^ 2 / 2 = m * M / (m + M) * u ^ 2 / 2 := by
  have e : v = m * u / (m + M) := by field_simp; linarith
  rw [e]; field_simp; ring

/-- With the usual 40 J/g threshold, an impact at 10 km/s shatters a satellite of mass M iff the
    impactor weighs at least M/1250. -/
theorem shatter_mass (m M : ℝ) (hM : 0 < M) :
    40000 ≤ m * 10000 ^ 2 / 2 / M ↔ M / 1250 ≤ m := by
  rw [le_div_iff₀ hM]; constructor <;> intro h <;> linarith

end QTS

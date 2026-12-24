/-
  QTS · EREPR
  Wormhole throats, entangled pairs, and when they are the same thing on a truss.
  Sections §53 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.DebrisRemoval

open Real Filter Topology

namespace QTS

/-! ## §53 ER = EPR: wormholes as entangled struts

Maldacena and Susskind (2013) conjectured that an Einstein–Rosen bridge (ER) and an entangled
pair (EPR) are the same thing. What is proved here, and what is not:

* **ER.** The Schwarzschild slice has two mirror-image outside regions joined at a throat of
  radius 2m, the narrowest place there is (`throat_mirror`, `throat_narrowest`).
* **EPR.** The thermofield-double state is pure, but each side alone is exactly thermal
  (`tfd_reduced`), with entropy β⟨E⟩ + log Z. Its strongest correlations exceed every shared
  classical plan: 2√2 against 2 (`chsh_quantum`, `chsh_classical`).
* **The equality on a truss.** Two joints are connected by a chain of struts iff every cut
  between them carries entanglement (`connected_iff_entangled`). An EPR pair of dimension d adds
  exactly log d to every cut it crosses (`bridge_entropy`), and the pull of gravity through a
  lone bridge is set by that bridge's entanglement (`bridge_mass`).
* **Size.** A throat of horizon area is N entangled qubit pairs with N log 2 = A/(4ℓ_p²)
  (`throat_from_pairs`).

In QTS a strut's weight *is* its entanglement, so the truss equality follows from that modelling
choice together with graph theory. It does not prove the conjecture about nature. That no message
crosses the bridge is `no_signaling` (§20). -/

section ThroatGeometry

/-- Areal radius of the Schwarzschild slice in isotropic coordinate s; m = GM/c². -/
noncomputable def arealRadius (m s : ℝ) : ℝ := s * (1 + m / (2 * s)) ^ 2

/-- The two sides are mirror images: s and m²/(4s) have the same areal radius. -/
theorem throat_mirror (m s : ℝ) (hm : 0 < m) (hs : 0 < s) :
    arealRadius m (m ^ 2 / (4 * s)) = arealRadius m s := by
  unfold arealRadius; field_simp; ring

theorem arealRadius_sub (m s : ℝ) (hs : 0 < s) :
    arealRadius m s - 2 * m = s * (1 - m / (2 * s)) ^ 2 := by
  unfold arealRadius; field_simp; ring

/-- The throat is the horizon: the radius is never below 2m, and equals 2m only at s = m/2. -/
theorem throat_narrowest (m s : ℝ) (hs : 0 < s) :
    2 * m ≤ arealRadius m s ∧ (arealRadius m s = 2 * m ↔ s = m / 2) := by
  have h := arealRadius_sub m s hs
  constructor
  · have : 0 ≤ s * (1 - m / (2 * s)) ^ 2 := by positivity
    linarith
  · rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right hs.ne', sq_eq_zero_iff, sub_eq_zero,
      eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith

end ThroatGeometry

section Thermofield
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- |TFD⟩⟨TFD| for |TFD⟩ = Σ_a √p_a |a a⟩. With p_a = 1/d this is `maxEnt`. -/
noncomputable def tfd (p : n → ℝ) : Matrix (n × n) (n × n) ℂ :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then ((Real.sqrt (p x.1) * Real.sqrt (p y.1) : ℝ) : ℂ) else 0

/-- One side of the thermofield double is the mixed state with probabilities p. -/
theorem tfd_reduced (p : n → ℝ) (hp : ∀ a, 0 ≤ p a) :
    reducedB (tfd p) = Matrix.diagonal fun a => (p a : ℂ) := by
  ext b b'
  simp only [reducedB, tfd, Matrix.diagonal_apply]
  by_cases h : b = b'
  · subst h
    simp [Finset.sum_ite_eq', -Complex.ofReal_mul, Real.mul_self_sqrt (hp b)]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun hh => h (hh.1.symm.trans hh.2)

omit [DecidableEq n] in
/-- For thermal probabilities e^(−βE)/Z the entanglement entropy is β⟨E⟩ + log Z. -/
theorem tfd_entropy [Nonempty n] (β : ℝ) (E : n → ℝ) (Z : ℝ)
    (hZ : Z = ∑ a, Real.exp (-β * E a)) :
    ∑ a, Real.negMulLog (Real.exp (-β * E a) / Z)
      = β * ∑ a, Real.exp (-β * E a) / Z * E a + Real.log Z := by
  have hZ0 : 0 < Z := by
    rw [hZ]; exact Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  have h1 : ∑ a, Real.exp (-β * E a) / Z = 1 := by
    rw [← Finset.sum_div, ← hZ, div_self hZ0.ne']
  have h2 : ∀ a, Real.negMulLog (Real.exp (-β * E a) / Z)
      = β * (Real.exp (-β * E a) / Z * E a) + Real.exp (-β * E a) / Z * Real.log Z := by
    intro a
    rw [Real.negMulLog, Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]; ring
  simp only [h2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]

end Thermofield

section Bell

/-- Two-valued measurement along direction θ. -/
noncomputable def spinObs (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ]

/-- ⟨Φ| O(a) ⊗ O(b) |Φ⟩ in the qubit pair |Φ⟩ = (|00⟩ + |11⟩)/√2. -/
noncomputable def pairCorr (a b : ℝ) : ℝ :=
  (∑ i, ∑ j, spinObs a i j * spinObs b i j) / 2

/-- `pairCorr` is the expectation value in the state with amplitudes δᵢⱼ/√2. -/
theorem pairCorr_from_state (a b : ℝ) :
    ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
      (if i = i' then 1 / Real.sqrt 2 else 0) * (spinObs a i j * spinObs b i' j') *
        (if j = j' then 1 / Real.sqrt 2 else 0) = pairCorr a b := by
  have h : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two, one_mul]
  unfold pairCorr
  simp only [Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul,
    mul_zero, add_zero, zero_add]
  linear_combination (spinObs a 0 0 * spinObs b 0 0 + spinObs a 0 1 * spinObs b 0 1 +
    spinObs a 1 0 * spinObs b 1 0 + spinObs a 1 1 * spinObs b 1 1) * h

theorem pairCorr_eq (a b : ℝ) : pairCorr a b = Real.cos (a - b) := by
  unfold pairCorr spinObs
  simp [Fin.sum_univ_two, Real.cos_sub]; ring

/-- The entangled pair reaches 2√2. -/
theorem chsh_quantum :
    pairCorr 0 (π / 4) + pairCorr 0 (-(π / 4)) + pairCorr (π / 2) (π / 4)
      - pairCorr (π / 2) (-(π / 4)) = 2 * Real.sqrt 2 := by
  simp only [pairCorr_eq]
  have e1 : (0 : ℝ) - π / 4 = -(π / 4) := by ring
  have e2 : (0 : ℝ) - -(π / 4) = π / 4 := by ring
  have e3 : π / 2 - π / 4 = π / 4 := by ring
  have e4 : π / 2 - -(π / 4) = π / 4 + π / 2 := by ring
  rw [e1, e2, e3, e4, Real.cos_neg, Real.cos_add_pi_div_two, Real.cos_pi_div_four,
    Real.sin_pi_div_four]; ring

/-- Bell–CHSH: answers ±1 fixed by any shared classical plan l, drawn with probability p l, never
    exceed 2. So an EPR strut is not a classical member with hidden settings. -/
theorem chsh_classical {Λ : Type*} [Fintype Λ] (p A A' B B' : Λ → ℝ) (hp : ∀ l, 0 ≤ p l)
    (h1 : ∑ l, p l = 1) (hA : ∀ l, A l = 1 ∨ A l = -1) (hA' : ∀ l, A' l = 1 ∨ A' l = -1)
    (hB : ∀ l, B l = 1 ∨ B l = -1) (hB' : ∀ l, B' l = 1 ∨ B' l = -1) :
    |∑ l, p l * (A l * B l + A l * B' l + A' l * B l - A' l * B' l)| ≤ 2 := by
  have hpt : ∀ l, |A l * B l + A l * B' l + A' l * B l - A' l * B' l| ≤ 2 := by
    intro l
    rcases hA l with a | a <;> rcases hA' l with a' | a' <;> rcases hB l with b | b <;>
      rcases hB' l with b' | b' <;> rw [a, a', b, b'] <;> norm_num
  calc |∑ l, p l * (A l * B l + A l * B' l + A' l * B l - A' l * B' l)|
      ≤ ∑ l, |p l * (A l * B l + A l * B' l + A' l * B l - A' l * B' l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, p l * 2 := Finset.sum_le_sum fun l _ => by
        rw [abs_mul, abs_of_nonneg (hp l)]; exact mul_le_mul_of_nonneg_left (hpt l) (hp l)
    _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]

end Bell

section Bridges
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Zero entropy across ∂A means no strut leaves A. -/
theorem cut_zero_iff (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (A : Finset V) :
    cutEntropy w A = 0 ↔ ∀ x ∈ A, ∀ y, y ∉ A → w x y = 0 := by
  rw [cut_eq, Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => Finset.sum_nonneg fun y _ => hw x y)]
  refine forall₂_congr fun x _ => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw x y)]
  simp only [Finset.mem_compl]

/-- ER = EPR on a truss: a chain of struts joins a to b iff every region holding a but not b is
    entangled with its outside. Cut all the entanglement and space comes apart. -/
theorem connected_iff_entangled (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a b : V) :
    Relation.ReflTransGen (fun x y => 0 < w x y) a b ↔
      ∀ A : Finset V, a ∈ A → b ∉ A → 0 < cutEntropy w A := by
  classical
  constructor
  · intro h A ha hb
    refine (cut_nonneg w hw A).lt_of_ne fun h0 => hb ?_
    have hz := (cut_zero_iff w hw A).mp h0.symm
    clear hb
    induction h with
    | refl => exact ha
    | @tail y z _ hstep ih =>
      by_contra hc
      exact hstep.ne' (hz _ ih _ hc)
  · intro h
    by_contra hnot
    have hpos := h (Finset.univ.filter fun y => Relation.ReflTransGen (fun x y => 0 < w x y) a y)
      (by simp [Relation.ReflTransGen.refl]) (by simpa using hnot)
    refine hpos.ne' ((cut_zero_iff w hw _).mpr fun x hx y hy => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_contra hne
    exact hy (hx.tail ((hw x y).lt_of_ne (Ne.symm hne)))

/-- Join joints a and b by a bridge of entanglement e. -/
def addBridge (w : V → V → ℝ) (a b : V) (e : ℝ) : V → V → ℝ :=
  fun x y => w x y + if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then e else 0

/-- A bridge adds exactly its own entanglement to any cut that separates its mouths. -/
theorem bridge_entropy (w : V → V → ℝ) (a b : V) (e : ℝ) (A : Finset V) (ha : a ∈ A)
    (hb : b ∉ A) : cutEntropy (addBridge w a b e) A = cutEntropy w A + e := by
  unfold cutEntropy
  have h : ∀ x y, (if x ∈ A ∧ y ∉ A then addBridge w a b e x y else 0)
      = (if x ∈ A ∧ y ∉ A then w x y else 0) + if x = a then (if y = b then e else 0) else 0 := by
    intro x y
    unfold addBridge
    by_cases hx : x = a <;> by_cases hy : y = b
    · subst hx; subst hy; simp [ha, hb]
    · subst hx
      have : ¬ (x = b ∧ y = x) := fun h => hb (h.1 ▸ ha)
      simp [hy, this]
    · subst hy
      by_cases hxA : x ∈ A
      · have : x ≠ y := fun h => hb (h ▸ hxA)
        simp [hx, this]
      · simp [hx, hxA]
    · by_cases hc : x = b ∧ y = a
      · obtain ⟨rfl, rfl⟩ := hc; simp [hb, hx]
      · simp [hx, hc]
  simp only [h, Finset.sum_add_distrib]
  congr 1
  simp

omit [Fintype V] in
/-- An EPR pair of dimension d ≥ 2 connects its two ends, however far apart they were. -/
theorem epr_pair_connects (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (a b : V) (d : ℕ)
    (hd : 2 ≤ d) : Relation.ReflTransGen (fun x y => 0 < addBridge w a b (Real.log d) x y) a b := by
  refine Relation.ReflTransGen.single ?_
  have : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd)
  have := hw a b
  simp only [addBridge, true_or, and_self, ↓reduceIte]
  linarith

/-- Mutual information of two regions, I = S(A) + S(B) − S(A ∪ B). -/
noncomputable def mutualInfo (w : V → V → ℝ) (A B : Finset V) : ℝ :=
  cutEntropy w A + cutEntropy w B - cutEntropy w (A ∪ B)

/-- For separate regions it is twice the entanglement of the struts running directly between. -/
theorem mutualInfo_eq (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (A B : Finset V)
    (hd : Disjoint A B) : mutualInfo w A B = 2 * ∑ x ∈ A, ∑ y ∈ B, w x y := by
  have hc : ∀ C : Finset V, cutEntropy w C =
      ∑ x ∈ C, objectRisk w x - ∑ x ∈ C, ∑ y ∈ C, w x y := by
    intro C; rw [sum_objectRisk]; unfold pairRisk; ring
  have hsw : ∑ x ∈ B, ∑ y ∈ A, w x y = ∑ x ∈ A, ∑ y ∈ B, w x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hs y x
  unfold mutualInfo
  simp only [hc, Finset.sum_union hd, Finset.sum_add_distrib]
  rw [hsw]; ring

/-- Monogamy: a region sharing all of its entanglement with B (I = 2S) shares none with C, so a
    fully used bridge has no third mouth. -/
theorem bridge_monogamy (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, 0 ≤ w x y)
    (A B C : Finset V) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hmax : mutualInfo w A B = 2 * cutEntropy w A) : mutualInfo w A C = 0 := by
  rw [mutualInfo_eq w hs A B hAB, cut_eq] at hmax
  rw [mutualInfo_eq w hs A C hAC]
  have hsub : B ∪ C ⊆ Aᶜ := by
    intro x hx
    rw [Finset.mem_compl]
    rcases Finset.mem_union.mp hx with h | h
    · exact fun ha => Finset.disjoint_left.mp hAB ha h
    · exact fun ha => Finset.disjoint_left.mp hAC ha h
  have h1 : ∑ x ∈ A, ∑ y ∈ B, w x y + ∑ x ∈ A, ∑ y ∈ C, w x y ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_union hBC]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hw x y
  have h2 : 0 ≤ ∑ x ∈ A, ∑ y ∈ C, w x y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hw x y
  linarith

/-- Gravity through a lone bridge: if a–b is the only strut between A and the rest, the net mass
    of A is (bridge entanglement) × (potential difference)/(4πG). No entanglement, no pull. -/
theorem QTSTruss.bridge_mass (T : QTSTruss V) (A : Finset V) (a b : V) (ha : a ∈ A) (hb : b ∉ A)
    (hlone : ∀ x ∈ A, ∀ y, y ∉ A → ¬(x = a ∧ y = b) → T.w x y = 0) :
    T.mass A = T.w a b * (T.φ b - T.φ a) / (4 * π * T.G) ∧ T.entropy A = T.w a b := by
  have hG := T.G_pos; have hπ := Real.pi_pos
  have key : ∀ f : V → V → ℝ, (∀ x ∈ A, ∀ y, y ∉ A → ¬(x = a ∧ y = b) → f x y = 0) →
      ∑ x ∈ A, ∑ y ∈ Aᶜ, f x y = f a b := by
    intro f hf
    rw [Finset.sum_eq_single_of_mem a ha, Finset.sum_eq_single_of_mem b (Finset.mem_compl.mpr hb)]
    · exact fun y hy hne => hf a ha y (Finset.mem_compl.mp hy) fun h => hne h.2
    · exact fun x hx hne => Finset.sum_eq_zero fun y hy =>
        hf x hx y (Finset.mem_compl.mp hy) fun h => hne h.1
  constructor
  · have h := T.gauss A
    unfold boundaryFlux at h
    rw [key (fun x y => T.w x y * (T.φ y - T.φ x)) fun x hx y hy hn => by
      rw [hlone x hx y hy hn, zero_mul]] at h
    rw [eq_div_iff (by positivity)]; linarith
  · unfold QTSTruss.entropy; rw [cut_eq]; exact key T.w hlone

end Bridges

/-- N entangled qubit pairs, each worth log 2, carry a black hole's entropy iff its throat has
    area 4 log 2·ℓ_p² per pair. The area law is an input (§12). -/
theorem throat_from_pairs (K : Consts) (M N : ℝ) :
    N * Real.log 2 = bhEntropy K M ↔
      4 * π * (2 * K.G * M / K.c ^ 2) ^ 2 = 4 * Real.log 2 * lp2 K * N := by
  have := lp2_pos K
  rw [bhEntropy_area_law, eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- A black hole of one solar mass corresponds to about 1.5 × 10⁷⁷ entangled qubit pairs. -/
theorem solar_wormhole_pairs :
    1.4e77 < bhEntropy SI 1.989e30 / Real.log 2 ∧ bhEntropy SI 1.989e30 / Real.log 2 < 1.6e77 := by
  have hl := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
  have a := Real.log_two_gt_d9; have b := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d2; have p2 := Real.pi_lt_d2
  have e : bhEntropy SI 1.989e30 = π * (4 * SI.G * 1.989e30 ^ 2 / (SI.ħ * SI.c)) := by
    unfold bhEntropy; ring
  have c1 : 3.33e76 < 4 * SI.G * 1.989e30 ^ 2 / (SI.ħ * SI.c) := by norm_num [SI]
  have c2 : 4 * SI.G * 1.989e30 ^ 2 / (SI.ħ * SI.c) < 3.35e76 := by norm_num [SI]
  rw [e, lt_div_iff₀ hl, div_lt_iff₀ hl]
  constructor <;> nlinarith

end QTS

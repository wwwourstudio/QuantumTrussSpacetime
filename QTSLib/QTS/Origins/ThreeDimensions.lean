/-
  QTS · ThreeDimensions
  Why three dimensions, for a truss of any shape.
  Section §89 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.AnyShape

open Real Filter Topology

namespace QTS

/-! ## §89 One corner of space sets you free

§65 found that masses can be escaped only in three or more dimensions, but it assumed round shells. Here
the truss may have any shape.

* **A corner is enough** (`corner_frees`). If a truss contains one corner of ordinary three-dimensional
  space, the nodes (x, y, z) with x, y, z ≥ 0 and struts of weight at least k, then the well of a mass M
  at the tip is at most 16πGM/k deep, whatever else is attached. The region ends where the corner reaches
  a level N, and the bound is the same for every N.
* **Flatland is a trap** (`flat_traps`). If the struts from each layer to the next weigh at most κ(n + 1)
  in total, as in a plane, the well gets deeper without limit as the region grows.

The proof of the first is a story about water. Pour one litre a second in at the tip. At the node
(x, y, z) on level n = x + y + z let it run on in the three directions in the ratio x+1 : y+1 : z+1. Then
every node of a level gets the same share (`level_step`). The levels have 1, 3, 6, 10, … nodes, the
triangular numbers, and the cost of the flow is at most the sum of their reciprocals,
1 + 1/3 + 1/6 + 1/10 + … = 2. In a plane the levels have 1, 2, 3, … nodes, and 1 + 1/2 + 1/3 + … has no
limit. That is the whole difference between two and three dimensions.

**What is known.** This is Pólya's theorem (1921) in the language of gravity. The flow comes from a known
proof with Pólya's urn, and the layer bound is that of Nash-Williams (1959). That a square lattice has
layers of this kind (8n + 4 struts) is simple counting, not done in Lean. -/

section ThreeDimensions

/-! ### Water on the corner -/

/-- Level n of the corner: the nodes with x + y + z = n. -/
def level (n : ℕ) : Finset (Fin 3 → ℕ) := Finset.piAntidiag Finset.univ n

theorem mem_level (n : ℕ) (v : Fin 3 → ℕ) : v ∈ level n ↔ ∑ i, v i = n := by
  simp [level, Finset.mem_piAntidiag]

/-- One step in direction i. -/
def onto (v : Fin 3 → ℕ) (i : Fin 3) : Fin 3 → ℕ := v + Pi.single i 1

theorem onto_sum (v : Fin 3 → ℕ) (i : Fin 3) : ∑ j, onto v i j = ∑ j, v j + 1 := by
  simp [onto, Finset.sum_add_distrib]

/-- Each node receives from below in proportion to its coordinates. -/
theorem level_shift (n : ℕ) (F : (Fin 3 → ℕ) → ℝ) (i : Fin 3) :
    ∑ v ∈ level n, ((v i : ℝ) + 1) * F (onto v i) = ∑ u ∈ level (n + 1), (u i : ℝ) * F u := by
  refine Finset.sum_of_injOn (fun v => onto v i) (fun v _ v' _ h => add_right_cancel h) ?_ ?_ ?_
  · intro v hv
    have := (mem_level n v).mp hv
    exact (mem_level _ _).mpr (by rw [onto_sum, this])
  · intro u hu hn
    by_cases h : u i = 0
    · simp [h]
    · refine absurd ?_ hn
      have e : onto (u - Pi.single i 1) i = u := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [onto]; omega
        · simp [onto, hj]
      refine ⟨u - Pi.single i 1, ?_, e⟩
      have a := onto_sum (u - Pi.single i 1) i
      rw [e, (mem_level _ _).mp hu] at a
      exact (mem_level _ _).mpr (by omega)
  · intro v _; simp [onto]

theorem level_shift_all (n : ℕ) (F : (Fin 3 → ℕ) → ℝ) :
    ∑ v ∈ level n, ∑ i, ((v i : ℝ) + 1) * F (onto v i) = (n + 1) * ∑ u ∈ level (n + 1), F u := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => level_shift n F i, Finset.sum_comm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have : ∑ i, (u i : ℝ) = n + 1 := by exact_mod_cast (mem_level _ _).mp hu
  rw [← Finset.sum_mul, this]

theorem level_weight (n : ℕ) (v : Fin 3 → ℕ) (hv : v ∈ level n) : ∑ i, ((v i : ℝ) + 1) = n + 3 := by
  have : ∑ i, (v i : ℝ) = n := by exact_mod_cast (mem_level _ _).mp hv
  rw [Finset.sum_add_distrib, this]; simp

/-- Level n has (n + 1)(n + 2)/2 nodes, a triangular number. -/
theorem level_card (n : ℕ) : ((level n).card : ℝ) = (n + 1) * (n + 2) / 2 := by
  induction n with
  | zero =>
    have : level 0 = {0} := by
      ext v; rw [mem_level]; simp [funext_iff]
    simp [this]
  | succ n ih =>
    have h := level_shift_all n fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
    rw [Finset.sum_congr rfl fun v hv => level_weight n v hv, Finset.sum_const, nsmul_eq_mul, ih] at h
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    exact mul_left_cancel₀ this (by linarith)

/-- Water in the strut from v in direction i, on level n. -/
noncomputable def water (n : ℕ) (v : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  ((v i : ℝ) + 1) / ((n + 3) * ((n + 1) * (n + 2) / 2))

/-- **Every node of a level gets the same share**: carried by the water, the mean of any function F moves
    from one level to the next. -/
theorem level_step (n : ℕ) (F : (Fin 3 → ℕ) → ℝ) :
    ∑ v ∈ level n, ∑ i, water n v i * (F (onto v i) - F v)
      = (∑ u ∈ level (n + 1), F u) / (level (n + 1)).card - (∑ v ∈ level n, F v) / (level n).card := by
  have a : ∑ v ∈ level n, ∑ i, ((v i : ℝ) + 1) * F v = (n + 3) * ∑ v ∈ level n, F v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv => by rw [← Finset.sum_mul, level_weight n v hv]
  have e : ∑ v ∈ level n, ∑ i, water n v i * (F (onto v i) - F v)
      = ((n + 1) * ∑ u ∈ level (n + 1), F u - (n + 3) * ∑ v ∈ level n, F v)
        / ((n + 3) * ((n + 1) * (n + 2) / 2)) := by
    rw [← level_shift_all, ← a, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [water]; ring
  rw [e, level_card, level_card]
  push_cast
  field_simp
  ring

/-- The cost of the water on level n is at most one over the number of nodes there. -/
theorem water_cost (n : ℕ) : ∑ v ∈ level n, ∑ i, water n v i ^ 2 ≤ 2 * (1 / (n + 1) - 1 / (n + 2)) := by
  have each : ∀ v ∈ level n, ∑ i, water n v i ^ 2 ≤ 1 / (((n : ℝ) + 1) * (n + 2) / 2) ^ 2 := fun v hv => by
    have s := level_weight n v hv
    have b : ∑ i, ((v i : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 3) ^ 2 := by
      rw [← s]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity
    have : ∑ i, water n v i ^ 2 = (∑ i, ((v i : ℝ) + 1) ^ 2) / (((n : ℝ) + 3) * ((n + 1) * (n + 2) / 2)) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [water, div_pow]
    rw [this, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ ((n + 1) * (n + 2) / 2 : ℝ) ^ 2)]
  refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, level_card]
  field_simp
  ring

/-- 1 + 1/3 + 1/6 + 1/10 + … never passes 2. -/
theorem triangular_sum (N : ℕ) : ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + 1) - 1 / (n + 2)) ≤ 2 := by
  have : ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + 1) - 1 / (n + 2)) = 2 - 2 / (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  rw [this]
  have : (0 : ℝ) ≤ 2 / (N + 1) := by positivity
  linarith

/-! ### Escape -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The water's nodes below level N. -/
def below (N : ℕ) : Finset ((_ : ℕ) × (_ : Fin 3 → ℕ) × Fin 3) :=
  (Finset.range N).sigma fun n => (level n).sigma fun _ => Finset.univ

/-- **One corner of space sets you free.** ι places the corner, up to level N, in a truss of any shape; its
    last level lies on the edge. The depth of the well at the tip does not depend on N. -/
theorem corner_frees (G M k : ℝ) (hG : 0 < G) (hM : 0 < M) (hk : 0 < k) (w : V → V → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) (edge : Finset V) (N : ℕ)
    (ι : (Fin 3 → ℕ) → V) (place : ∀ u v, ∑ i, u i ≤ N → ∑ i, v i ≤ N → ι u = ι v → u = v)
    (struts : ∀ v i, ∑ j, v j < N → k ≤ w (ι v) (ι (onto v i)))
    (last : ∀ v, ∑ i, v i = N → ι v ∈ edge) (tip : ι 0 ∉ edge) (φ : V → ℝ)
    (h : Well G M w edge (ι 0) φ) : -φ (ι 0) ≤ 16 * π * G * M / k := by
  have hc : 0 < 4 * π * G * M := by have := pi_pos; positivity
  set D := -φ (ι 0) with hD
  let p : ((_ : ℕ) × (_ : Fin 3 → ℕ) × Fin 3) → V × V := fun s => (ι s.2.1, ι (onto s.2.1 s.2.2))
  let dφ : ((_ : ℕ) × (_ : Fin 3 → ℕ) × Fin 3) → ℝ := fun s => φ (p s).2 - φ (p s).1
  -- what the water carries down is the whole depth
  have carried : ∑ s ∈ below N, water s.1 s.2.1 s.2.2 * dφ s = D := by
    have tele : ∀ m, ∑ n ∈ Finset.range m, ∑ v ∈ level n, ∑ i, water n v i * (φ (ι (onto v i)) - φ (ι v))
        = (∑ u ∈ level m, φ (ι u)) / (level m).card - φ (ι 0) := fun m => by
      induction m with
      | zero =>
        have : level 0 = {0} := by ext v; rw [mem_level]; simp [funext_iff]
        simp [this]
      | succ m ih => rw [Finset.sum_range_succ, ih, level_step m fun v => φ (ι v)]; ring
    have z : ∑ u ∈ level N, φ (ι u) = 0 :=
      Finset.sum_eq_zero fun u hu => h.rim _ (last u ((mem_level _ _).mp hu))
    have := tele N
    rw [z, zero_div, zero_sub] at this
    rw [hD, ← this, below, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun n _ => by rw [Finset.sum_sigma]
  have cost : ∑ s ∈ below N, water s.1 s.2.1 s.2.2 ^ 2 ≤ 2 := by
    rw [below, Finset.sum_sigma]
    refine (Finset.sum_le_sum fun n _ => ?_).trans (triangular_sum N)
    rw [Finset.sum_sigma]; exact water_cost n
  -- the struts of the corner hold part of the energy of the field
  have energy : k * ∑ s ∈ below N, dφ s ^ 2 ≤ 2 * (4 * π * G * M * D) := by
    have e := energy_squares w hs φ
    rw [h.test tip φ h.rim] at e
    have lev : ∀ s ∈ below N, ∑ j, s.2.1 j = s.1 ∧ s.1 < N := fun s hs => by
      simp only [below, Finset.mem_sigma, Finset.mem_range, mem_level] at hs; exact ⟨hs.2.1, hs.1⟩
    have inj : Set.InjOn p (below N) := by
      rintro ⟨n, v, i⟩ hs ⟨n', v', i'⟩ hs' e
      obtain ⟨a, b⟩ := lev _ hs
      obtain ⟨a', b'⟩ := lev _ hs'
      simp only [p, Prod.mk.injEq] at e a a' b b'
      obtain rfl := place v v' (by omega) (by omega) e.1
      have := place _ _ (by rw [onto_sum]; omega) (by rw [onto_sum]; omega) e.2
      have ii : i = i' := by
        by_contra ne
        have := congrFun this i
        simp [onto, ne] at this
      subst ii; subst a; subst a'; rfl
    calc k * ∑ s ∈ below N, dφ s ^ 2
        ≤ ∑ s ∈ below N, w (p s).1 (p s).2 * (φ (p s).2 - φ (p s).1) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          obtain ⟨a, b⟩ := lev s hs
          exact struts _ _ (by omega)
      _ = ∑ q ∈ (below N).image p, w q.1 q.2 * (φ q.2 - φ q.1) ^ 2 := 
          (Finset.sum_image (f := fun q : V × V => w q.1 q.2 * (φ q.2 - φ q.1) ^ 2) inj).symm
      _ ≤ ∑ q : V × V, w q.1 q.2 * (φ q.2 - φ q.1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ =>
            mul_nonneg (hw _ _) (sq_nonneg _)
      _ = 2 * (4 * π * G * M * D) := by rw [Fintype.sum_prod_type]; rw [hD]; linarith
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (below N) (fun s => water s.1 s.2.1 s.2.2) dφ
  rw [carried] at cs
  have e0 : 0 ≤ ∑ s ∈ below N, dφ s ^ 2 := Finset.sum_nonneg fun s _ => sq_nonneg _
  have c2 : D ^ 2 ≤ 2 * ∑ s ∈ below N, dφ s ^ 2 := cs.trans (mul_le_mul_of_nonneg_right cost e0)
  have c3 : k * D ^ 2 ≤ 4 * (4 * π * G * M) * D := by nlinarith
  rw [le_div_iff₀ hk]
  by_contra no
  push Not at no
  have dp : 0 < D := by
    by_contra hn
    have : D * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hk.le
    linarith
  nlinarith

/-! ### Flatland -/

/-- Layers make a well deep. Every node has a layer, struts join only equal or neighbouring layers, and
    those from layer n to n + 1 weigh C n in total. Then the well is at least 4πGM Σ 1/C n deep. -/
theorem layers_deepen (G M : ℝ) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (edge : Finset V) (a : V) (ha : a ∉ edge) (N : ℕ) (layer : V → ℕ) (start : layer a = 0)
    (rim : ∀ x ∈ edge, N ≤ layer x) (near : ∀ x y, w x y ≠ 0 → layer y ≤ layer x + 1)
    (C : ℕ → ℝ) (hC : ∀ n, 0 < C n)
    (total : ∀ n < N, ∑ x, ∑ y, (if layer x = n ∧ layer y = n + 1 then w x y else 0) ≤ C n)
    (φ : V → ℝ) (h : Well G M w edge a φ) (deep : 0 < 4 * π * G * M) :
    4 * π * G * M * ∑ n ∈ Finset.range N, 1 / C n ≤ -φ a := by
  let c := 4 * π * G * M
  let R := ∑ n ∈ Finset.range N, 1 / C n
  let ψ : V → ℝ := fun x => ∑ n ∈ Finset.range N, if layer x ≤ n then 1 / C n else 0
  have ψa : ψ a = R := by simp [ψ, R, start]
  have ψrim : ∀ x ∈ edge, ψ x = 0 := fun x hx =>
    Finset.sum_eq_zero fun n hn => ite_eq_right (by have := rim x hx; have := Finset.mem_range.mp hn; omega)
  -- squared step of ψ along a strut
  have up : ∀ x y, w x y * (ψ y - ψ x) ^ 2 = ∑ n ∈ Finset.range N,
      ((if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2
        + (if layer y = n ∧ layer x = n + 1 then w y x else 0) / C n ^ 2) := fun x y => by
    by_cases h0 : w x y = 0
    · rw [h0, zero_mul, eq_comm]
      exact Finset.sum_eq_zero fun n _ => by simp [hs y x, h0]
    have l1 := near x y h0
    have l2 := near y x (by rwa [hs])
    have gap : ∀ x y : V, layer y = layer x + 1 → ψ x - ψ y
        = if layer x < N then 1 / C (layer x) else 0 := fun x y e => by
      simp only [ψ, ← Finset.sum_sub_distrib]
      rw [show (if layer x < N then 1 / C (layer x) else 0)
        = ∑ n ∈ Finset.range N, if n = layer x then 1 / C n else 0 by simp]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : n = layer x
      · subst h1; simp [e]
      · by_cases h2 : layer x ≤ n
        · have : layer y ≤ n := by omega
          simp [h1, h2, this]
        · have : ¬ layer y ≤ n := by omega
          simp [h1, h2, this]
    have pick : ∀ x y : V, layer y = layer x + 1 → ∑ n ∈ Finset.range N,
        (if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2
          = if layer x < N then w x y / C (layer x) ^ 2 else 0 := fun x y e => by
      rw [show (if layer x < N then w x y / C (layer x) ^ 2 else 0)
        = ∑ n ∈ Finset.range N, if layer x = n then w x y / C n ^ 2 else 0 by simp]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : layer x = n
      · subst h1; simp [e]
      · simp [h1]
    have none : ∀ x y : V, layer y ≠ layer x + 1 → ∑ n ∈ Finset.range N,
        (if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2 = 0 := fun x y e =>
      Finset.sum_eq_zero fun n _ => by
        rw [ite_eq_right (by rintro ⟨rfl, h⟩; exact e h), zero_div]
    rw [Finset.sum_add_distrib]
    rcases (by omega : layer y = layer x + 1 ∨ layer x = layer y + 1 ∨ layer x = layer y) with e | e | e
    · rw [pick x y e, none y x (by omega), add_zero, show (ψ y - ψ x) ^ 2 = (ψ x - ψ y) ^ 2 by ring,
        gap x y e]
      split_ifs <;> ring
    · rw [pick y x e, none x y (by omega), zero_add, gap y x e, hs x y]
      split_ifs <;> ring
    · rw [none x y (by omega), none y x (by omega)]
      have : ψ y = ψ x := by simp only [ψ, e]
      rw [this]; ring
  have Eψ : (∑ x, ∑ y, w x y * (ψ y - ψ x) ^ 2) / 2 ≤ R := by
    have s : ∑ x, ∑ y, w x y * (ψ y - ψ x) ^ 2 = 2 * ∑ n ∈ Finset.range N,
        (∑ x, ∑ y, if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2 := by
      have one : ∑ x, ∑ y, ∑ n ∈ Finset.range N,
          (if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2
          = ∑ n ∈ Finset.range N,
            (∑ x, ∑ y, if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2 := by
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_div ..).symm
      have two : ∑ x, ∑ y, ∑ n ∈ Finset.range N,
          (if layer y = n ∧ layer x = n + 1 then w y x else 0) / C n ^ 2
          = ∑ x, ∑ y, ∑ n ∈ Finset.range N,
          (if layer x = n ∧ layer y = n + 1 then w x y else 0) / C n ^ 2 := Finset.sum_comm
      simp only [up, Finset.sum_add_distrib]
      rw [two, one]; ring
    rw [s, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    refine Finset.sum_le_sum fun n hn => ?_
    have := hC n
    rw [div_le_div_iff₀ (by positivity) this, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right (total n (Finset.mem_range.mp hn)) this.le]
  have pos : 0 ≤ -∑ x, (φ x + c * ψ x) * lap w (fun y => φ y + c * ψ y) x := by
    rw [energy_squares w hs]
    exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hw x y) (sq_nonneg _)) (by norm_num)
  have open' : ∑ x, (φ x + c * ψ x) * lap w (fun y => φ y + c * ψ y) x
      = ∑ x, φ x * lap w φ x + 2 * c * ∑ x, ψ x * lap w φ x + c ^ 2 * ∑ x, ψ x * lap w ψ x := by
    have s := lap_selfadjoint w hs φ ψ
    have : ∑ x, (φ x + c * ψ x) * lap w (fun y => φ y + c * ψ y) x
        = ∑ x, φ x * lap w φ x + c * ∑ x, φ x * lap w ψ x + c * ∑ x, ψ x * lap w φ x
          + c ^ 2 * ∑ x, ψ x * lap w ψ x := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [lap_add_smul]; ring
    rw [this, s]; ring
  have Eψ' : -∑ x, ψ x * lap w ψ x ≤ R := by rw [energy_squares w hs]; exact Eψ
  rw [open', h.test ha φ h.rim, h.test ha ψ ψrim, ψa] at pos
  have hcR : c ^ 2 * -∑ x, ψ x * lap w ψ x ≤ c ^ 2 * R := mul_le_mul_of_nonneg_left Eψ' (sq_nonneg c)
  have fin : 0 ≤ c * (-φ a - c * R) := by
    have : 4 * π * G * M = c := rfl
    rw [this] at pos; nlinarith
  have := nonneg_of_mul_nonneg_right fin deep
  show c * R ≤ -φ a
  linarith

end ThreeDimensions

/-- **Flatland is a trap.** If the layers around a mass grow no faster than in a plane, no finite energy is
    enough to leave every region. -/
theorem flat_traps (G M κ : ℝ) (hG : 0 < G) (hM : 0 < M) (hκ : 0 < κ) (V : ℕ → Type*)
    [∀ N, Fintype (V N)] [∀ N, DecidableEq (V N)] (w : ∀ N, V N → V N → ℝ)
    (hw : ∀ N x y, 0 ≤ w N x y) (hs : ∀ N x y, w N x y = w N y x) (edge : ∀ N, Finset (V N))
    (a : ∀ N, V N) (ha : ∀ N, a N ∉ edge N) (layer : ∀ N, V N → ℕ) (start : ∀ N, layer N (a N) = 0)
    (rim : ∀ N, ∀ x ∈ edge N, N ≤ layer N x)
    (near : ∀ N x y, w N x y ≠ 0 → layer N y ≤ layer N x + 1)
    (flat : ∀ N, ∀ n < N, ∑ x, ∑ y, (if layer N x = n ∧ layer N y = n + 1 then w N x y else 0)
      ≤ κ * (n + 1)) (φ : ∀ N, V N → ℝ) (h : ∀ N, Well G M (w N) (edge N) (a N) (φ N)) :
    ¬∃ D, ∀ N, -φ N (a N) ≤ D := by
  rintro ⟨D, hD⟩
  have hc : 0 < 4 * π * G * M := by have := pi_pos; positivity
  have low : ∀ N, 4 * π * G * M / κ * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ≤ D := fun N => by
    have := layers_deepen G M (w N) (hw N) (hs N) (edge N) (a N) (ha N) N (layer N) (start N) (rim N)
      (near N) (fun n => κ * (n + 1)) (fun n => by positivity) (flat N) (φ N) (h N) hc
    refine le_trans (le_of_eq ?_) (this.trans (hD N))
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by field_simp
  have up := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (div_pos hc hκ)
  obtain ⟨N, hN⟩ := (up.eventually (eventually_gt_atTop D)).exists
  exact absurd (low N) (not_le.mpr hN)

end QTS

/-
  QTS · AnyShape
  Laws of gravity that hold on a truss of any shape.
  Section §88 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.Wanderer

open Real Filter Topology

namespace QTS

/-! ## §88 Five laws for any shape

These hold whatever the truss looks like: crystal, rough, curved or with wormholes.

* **Gravity is the chance of finding the mass** (`well_exists`). The potential at a place is that at the
  mass times the chance that a walker from the place gets to the mass before it is lost.
* **Gravity counts visits** (`gravity_counts_visits`). The potential at a place is 4πGM times the mean
  number of times a walker from the mass passes there, divided by the strut weight of the place.
* **Action equals reaction** (`action_reaction`). For masses at rest, the energy of the second in the
  field of the first is that of the first in the field of the second.
* **Entanglement makes wells shallower** (`more_struts_shallower`). Adding or strengthening struts
  anywhere, a wormhole included, never deepens the well of a given mass. So entanglement can free a
  mass but never trap it (`struts_never_trap`).
* **Merging counts nodes** (`merging_counts_nodes`). Take the energy released when two equal masses m on
  neighbouring nodes move onto one of them, averaged over which one. Added up over all struts, each
  counted with its weight, it is 2πGm² times the number of nodes inside the edge, whatever the shape.

It also turns out that the truss correction to falling in §86 is a function of the tone alone: matter
falls faster by 1/cos² of half its phase per tick (`fall_by_tone`).

**What is known.** As facts about electrical networks these are classical: Green's function and visits,
reciprocity, Rayleigh's monotonicity law and Foster's theorem (1949). Here they are read as laws of
gravity, in the weak-field rule of §9b, with the potential measured from the edge of the region. -/

section AnyShape

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- φ is the field of a mass M at a, measured from the edge. -/
structure Well (G M : ℝ) (w : V → V → ℝ) (edge : Finset V) (a : V) (φ : V → ℝ) : Prop where
  rim : ∀ x ∈ edge, φ x = 0
  field : ∀ x, x ∉ edge → lap w φ x = 4 * π * G * if x = a then M else 0

/-- Testing the field of a mass with any function that vanishes at the edge. -/
theorem Well.test {G M : ℝ} {w : V → V → ℝ} {edge : Finset V} {a : V} {φ : V → ℝ}
    (h : Well G M w edge a φ) (ha : a ∉ edge) (u : V → ℝ) (hu : ∀ x ∈ edge, u x = 0) :
    ∑ x, u x * lap w φ x = 4 * π * G * M * u a := by
  rw [Finset.sum_eq_single a]
  · rw [h.field a ha, ite_eq_left rfl]; ring
  · intro x _ hx
    by_cases he : x ∈ edge
    · rw [hu x he, zero_mul]
    · rw [h.field x he, ite_eq_right hx]; ring
  · simp

/-- **Gravity is the chance of finding the mass.** The potential at x is that at the mass times the chance
    that a walker from x gets there. This is a field of the mass M, so wells exist. -/
theorem well_exists (G M : ℝ) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hg : ∀ x, 0 < grip w x)
    (edge : Finset V) (a : V) (ha : a ∉ edge) (hl : 0 < lost w a edge) :
    Well G M w edge a fun x => -(4 * π * G * M / (grip w a * lost w a edge)) * homing w a edge x := by
  set k := -(4 * π * G * M / (grip w a * lost w a edge)) with hk
  have l : ∀ x, lap w (fun y => k * homing w a edge y) x = k * lap w (homing w a edge) x := fun x => by
    rw [lap, lap, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  refine ⟨fun x hx => by rw [homing_edge w hw a edge ha x hx, mul_zero], fun x hx => ?_⟩
  rw [l, lap_hop w _ x (hg x).ne']
  by_cases h : x = a
  · subst h
    have := (hg x).ne'
    have := hl.ne'
    rw [homing_start w hw, ite_eq_left rfl,
      show hop w (homing w x edge) x - 1 = -lost w x edge by rw [lost]; ring, hk]
    field_simp
  · rw [← homing_hop w hw a edge x hx h, ite_eq_right h]; ring

/-- **Gravity counts visits.** A walker from the mass at a reaches b with chance `homing w b edge a`, and
    once there passes it 1/`lost` times on average. -/
theorem gravity_counts_visits (G M : ℝ) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (hg : ∀ x, 0 < grip w x) (edge : Finset V) (a b : V) (ha : a ∉ edge)
    (hb : b ∉ edge) (φ : V → ℝ) (h : Well G M w edge a φ) :
    -φ b * grip w b * lost w b edge = 4 * π * G * M * homing w b edge a := by
  rw [← h.test ha (homing w b edge) fun x => homing_edge w hw b edge hb x,
    lap_selfadjoint w hs (homing w b edge) φ, Finset.sum_eq_single b]
  · rw [lap_hop w _ b (hg b).ne', homing_start w hw, lost]; ring
  · intro x _ hx
    by_cases he : x ∈ edge
    · rw [h.rim x he, zero_mul]
    · rw [lap_hop w _ x (hg x).ne', ← homing_hop w hw b edge x he hx]; ring
  · simp

/-- **Action equals reaction**, for masses at rest on a truss of any shape. -/
theorem action_reaction (G M m : ℝ) (hG : G ≠ 0) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (edge : Finset V) (a b : V) (ha : a ∉ edge) (hb : b ∉ edge) (φ ψ : V → ℝ)
    (h : Well G M w edge a φ) (k : Well G m w edge b ψ) : m * φ b = M * ψ a := by
  have e := lap_selfadjoint w hs ψ φ
  rw [h.test ha ψ k.rim, k.test hb φ h.rim] at e
  have : 4 * π * G ≠ 0 := by have := pi_pos; positivity
  exact mul_left_cancel₀ this (by linarith)

omit [DecidableEq V] in
/-- Strut energy as a sum over struts, never negative. -/
theorem energy_squares (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (φ : V → ℝ) :
    -∑ x, φ x * lap w φ x = (∑ x, ∑ y, w x y * (φ y - φ x) ^ 2) / 2 := by
  have e : ∑ x, φ x * lap w φ x = ∑ x, ∑ y, w x y * (φ x * (φ y - φ x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have f : ∑ x, ∑ y, w x y * (φ x * (φ y - φ x)) = ∑ x, ∑ y, w x y * (φ y * (φ x - φ y)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs]
  have g : ∑ x, ∑ y, w x y * (φ y - φ x) ^ 2
      = -(∑ x, ∑ y, w x y * (φ x * (φ y - φ x))) - ∑ x, ∑ y, w x y * (φ y * (φ x - φ y)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, g, ← f]; ring

/-- **More entanglement, shallower wells.** Strengthen struts or add new ones anywhere (w ≤ w'): the
    well of the same mass does not get deeper. -/
theorem more_struts_shallower (G M : ℝ) (hG : 0 < G) (hM : 0 < M) (w w' : V → V → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) (hs' : ∀ x y, w' x y = w' y x)
    (more : ∀ x y, w x y ≤ w' x y) (edge : Finset V) (a : V) (ha : a ∉ edge) (φ φ' : V → ℝ)
    (h : Well G M w edge a φ) (h' : Well G M w' edge a φ') : -φ' a ≤ -φ a := by
  have hc : 0 < 4 * π * G * M := by have := pi_pos; positivity
  have e1 := energy_squares w hs (fun x => φ x - φ' x)
  have l : ∀ x, lap w (fun y => φ y - φ' y) x = lap w φ x - lap w φ' x := fun x => by
    simp only [lap, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have p : 0 ≤ (∑ x, ∑ y, w x y * ((φ y - φ' y) - (φ x - φ' x)) ^ 2) / 2 :=
    div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hw x y) (sq_nonneg _)) (by norm_num)
  have t : ∑ x, (φ x - φ' x) * lap w (fun y => φ y - φ' y) x
      = ∑ x, φ x * lap w φ x - 2 * ∑ x, φ' x * lap w φ x + ∑ x, φ' x * lap w φ' x := by
    have s := lap_selfadjoint w hs φ φ'
    have : ∑ x, (φ x - φ' x) * lap w (fun y => φ y - φ' y) x
        = ∑ x, φ x * lap w φ x - ∑ x, φ' x * lap w φ x - ∑ x, φ x * lap w φ' x
          + ∑ x, φ' x * lap w φ' x := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [l]; ring
    rw [this, s]; ring
  rw [t, h.test ha φ h.rim, h.test ha φ' h'.rim] at e1
  have q : -∑ x, φ' x * lap w φ' x ≤ -∑ x, φ' x * lap w' φ' x := by
    rw [energy_squares w hs, energy_squares w' hs']
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (more x y) (sq_nonneg _)
  rw [h'.test ha φ' h'.rim] at q
  have : 0 ≤ 4 * π * G * M * (φ' a - φ a) := by linarith
  linarith [nonneg_of_mul_nonneg_right this hc]

/-- Energy released when masses m at neighbours x and y move onto one of them, averaged over which. The
    field at y of a unit mass at x is g x y. -/
noncomputable def merging (m : ℝ) (g : V → V → ℝ) (x y : V) : ℝ :=
  m ^ 2 / 2 * (g x x + g y y + g x y + g y x) - (2 * m ^ 2 * g x x + 2 * m ^ 2 * g y y) / 2

/-- **Merging counts nodes.** The sum is over ordered pairs, so each strut is halved. -/
theorem merging_counts_nodes (G m : ℝ) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (edge : Finset V)
    (g : V → V → ℝ) (h : ∀ x, x ∉ edge → Well G 1 w edge x (g x)) (h0 : ∀ x ∈ edge, ∀ y, g x y = 0) :
    (∑ x, ∑ y, w x y * merging m g x y) / 2 = 2 * π * G * m ^ 2 * (edgeᶜ).card := by
  have one : ∑ x, lap w (g x) x = 4 * π * G * (edgeᶜ).card := by
    rw [← Finset.sum_add_sum_compl edge, Finset.sum_eq_zero, zero_add,
      Finset.sum_congr rfl fun x hx => ?_, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [(h x (Finset.mem_compl.mp hx)).field x (Finset.mem_compl.mp hx), ite_eq_left rfl, mul_one]
    · exact fun x hx => by simp [lap, h0 x hx]
  have two : ∑ x, ∑ y, w x y * (g y x - g y y) = ∑ x, lap w (g x) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs]
  have split : ∑ x, ∑ y, w x y * merging m g x y
      = m ^ 2 / 2 * (∑ x, lap w (g x) x + ∑ x, ∑ y, w x y * (g y x - g y y)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lap, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [merging]; ring
  rw [split, two, one]; ring

end AnyShape

/-- **Entanglement never traps.** If a mass can be escaped, it still can after struts are added. -/
theorem struts_never_trap (G M : ℝ) (hG : 0 < G) (hM : 0 < M) (V : ℕ → Type*) [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (w w' : ∀ n, V n → V n → ℝ) (hw : ∀ n x y, 0 ≤ w n x y)
    (hs : ∀ n x y, w n x y = w n y x) (hs' : ∀ n x y, w' n x y = w' n y x)
    (more : ∀ n x y, w n x y ≤ w' n x y) (edge : ∀ n, Finset (V n)) (a : ∀ n, V n)
    (ha : ∀ n, a n ∉ edge n) (φ φ' : ∀ n, V n → ℝ) (h : ∀ n, Well G M (w n) (edge n) (a n) (φ n))
    (h' : ∀ n, Well G M (w' n) (edge n) (a n) (φ' n)) (free : ∃ D, ∀ n, -φ n (a n) ≤ D) :
    ∃ D, ∀ n, -φ' n (a n) ≤ D :=
  free.imp fun _ hD n => (more_struts_shallower G M hG hM (w n) (w' n) (hw n) (hs n) (hs' n) (more n)
    (edge n) (a n) (ha n) (φ n) (φ' n) (h n) (h' n)).trans (hD n)

/-- The truss correction to falling, by the tone ω of matter at rest: 1 − λM/4 = cos²(ω/2). -/
theorem fall_by_tone (lam M : ℝ) (h0 : 0 ≤ lam * M / 4) (h1 : lam * M / 4 ≤ 1) :
    1 - lam * M / 4 = cos (tone lam M 0 0 0 / 2) ^ 2 := by
  have e : toneShare lam M 0 0 0 = lam * M / 4 := by rw [toneShare, cos_zero]; ring
  rw [cos_sq, mul_div_cancel₀ _ (two_ne_zero' ℝ), tone, e, cos_arccos (by linarith) (by linarith)]
  ring

end QTS

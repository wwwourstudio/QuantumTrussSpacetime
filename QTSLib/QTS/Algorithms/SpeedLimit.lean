/-
  QTS · SpeedLimit
  Programs that run the truss; why nothing outruns one strut per tick.
  Sections §61 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.ProtonTest

open Real Filter Topology

namespace QTS

/-! ## §61 Running the truss: why there is a speed limit

From here on the rules are programs as well as formulas. `#guard` lines run them, in exact
arithmetic, each time the file is checked. Time advances in ticks, and a rule is *local* if a
node's next state depends only on itself and the nodes it shares a strut with.

**Why there is a speed limit.** Under any local rule, what a node does after n ticks cannot depend
on anything more than n struts away (`speed_limit`). No force law, symmetry or metric is used. This
gives a maximum speed of one strut per tick; that it is the same for every moving observer is more
than locality can give, and is not shown.

**The wave rule runs backwards.** Swap the last two states, run the same program, and the past comes
back exactly (`history_recovered`).

**Do ticks change the cosmic-ray tests?** §3 and §59 let time run smoothly. With ticks the wave rule
is sin²(Ω/2) = λ sin²(θ/2), where Ω is phase per tick, θ phase per strut, and λ = (ch/a)² for tick h
(`tick_dispersion`). On a single chain λ = 1 is allowed and light has no lag at all
(`chain_no_lag`). On a d-dimensional cubic truss every wave is stable only if λ ≤ 1/d
(`cubic_tick_limit`). In three dimensions light at the largest tick then keeps up exactly along the
body diagonal (`diagonal_no_lag`) but still lags along a strut (`axis_lag`). So ticks change the
size of the lag and its direction dependence but cannot remove it. The numbers in §59 and §60 are
for smooth time; §66 gives them for every stable tick. -/

section Running

/-- Run a rule k times on a stored state. -/
def runArr {α : Type*} {N : ℕ} (F : (Fin N → α) → Fin N → α) : ℕ → Vector α N → Vector α N
  | 0, v => v
  | k + 1, v => runArr F k (Vector.ofFn (F v.get))

/-- The program does what the mathematics says: k runs are k applications of the rule. -/
theorem runArr_get {α : Type*} {N : ℕ} (F : (Fin N → α) → Fin N → α) (k : ℕ) (v : Vector α N) :
    (runArr F k v).get = F^[k] v.get := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [runArr, ih, Function.iterate_succ_apply]
    congr 1
    funext i
    simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
    rfl

/-- y can be reached from x along at most n links. -/
def Within {V : Type*} (link : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => x = y ∨ ∃ z, link x z ∧ Within link n z y

theorem Within.succ {V : Type*} {link : V → V → Prop} {n : ℕ} {x y : V}
    (h : Within link n x y) : Within link (n + 1) x y := by
  induction n generalizing x with
  | zero => exact Or.inl h
  | succ n ih =>
    rcases h with h | ⟨z, hz, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, hz, ih h⟩

theorem Within.self {V : Type*} (link : V → V → Prop) (n : ℕ) (x : V) : Within link n x x := by
  cases n with
  | zero => rfl
  | succ n => exact Or.inl rfl

/-- A rule is local if a node's next state depends only on itself and its linked neighbours. -/
def IsLocal {V α : Type*} (link : V → V → Prop) (F : (V → α) → V → α) : Prop :=
  ∀ p q x, p x = q x → (∀ y, link x y → p y = q y) → F p x = F q x

/-- The speed limit. If two states agree at every node within n links of x, then after n ticks of
    any local rule they still agree at x: news travels at most one link per tick. -/
theorem speed_limit {V α : Type*} (link : V → V → Prop) (F : (V → α) → V → α)
    (hF : IsLocal link F) (n : ℕ) (p q : V → α) (x : V)
    (h : ∀ y, Within link n x y → p y = q y) : F^[n] p x = F^[n] q x := by
  induction n generalizing x with
  | zero => exact h x rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine hF _ _ _ (ih x fun y hy => h y hy.succ) fun z hz => ?_
    exact ih z fun y hy => h y (Or.inr ⟨z, hz, hy⟩)

end Running

section WaveProgram
variable {V R : Type*} [Fintype V] [CommRing R]

/-- One tick of the truss wave rule. Each node stores (previous, present); w is strut stiffness
    times the tick squared. -/
def waveTick (w : V → V → R) (p : V → R × R) (x : V) : R × R :=
  ((p x).2, 2 * (p x).2 - (p x).1 + ∑ y, w x y * ((p y).2 - (p x).2))

theorem waveTick_local (w : V → V → R) : IsLocal (fun x y => w x y ≠ 0) (waveTick w) := by
  intro p q x hx hy
  unfold waveTick
  rw [hx]
  congr 2
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : w x y = 0
  · rw [h, zero_mul, zero_mul]
  · rw [hy y h]

/-- Exchange previous and present. -/
def reverse (p : V → R × R) (x : V) : R × R := (p x).swap

theorem waveTick_undo (w : V → V → R) (p : V → R × R) :
    reverse (waveTick w (reverse (waveTick w p))) = p := by
  funext x
  simp only [reverse, waveTick, Prod.swap]
  ext
  · dsimp only; ring
  · rfl

/-- The wave rule has no arrow of time: run n ticks, reverse, run n more, reverse, and the
    starting state is back exactly. -/
theorem history_recovered (w : V → V → R) (n : ℕ) (p : V → R × R) :
    reverse ((waveTick w)^[n] (reverse ((waveTick w)^[n] p))) = p := by
  induction n generalizing p with
  | zero => funext x; simp [reverse]
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ n p, Function.iterate_succ_apply]
    have h : waveTick w (reverse (waveTick w ((waveTick w)^[n] p)))
        = reverse ((waveTick w)^[n] p) := by
      have := waveTick_undo w ((waveTick w)^[n] p)
      funext x
      have hx := congrFun this x
      simp only [reverse] at hx ⊢
      rw [← hx, Prod.swap_swap]
    rw [h, ih]

end WaveProgram

section Ticks

/-- On a chain with λ = 1 a pulse of any shape moves exactly one strut per tick, undistorted. -/
theorem chain_no_lag {R : Type*} [CommRing R] (f g : ℤ → R) :
    let u : ℤ → ℤ → R := fun n j => f (j - n) + g (j + n)
    ∀ n j, u (n + 1) j - 2 * u n j + u (n - 1) j = u n (j + 1) - 2 * u n j + u n (j - 1) := by
  intro u n j
  simp only [u]
  rw [show j - (n + 1) = j - 1 - n by ring, show j + (n + 1) = j + 1 + n by ring,
    show j - (n - 1) = j + 1 - n by ring, show j + (n - 1) = j - 1 + n by ring]
  ring

/-- The wave rule with ticks: cos(θj − Ωn) solves it when sin²(Ω/2) = λ sin²(θ/2). -/
theorem tick_dispersion (lam θ Ω : ℝ)
    (h : Real.sin (Ω / 2) ^ 2 = lam * Real.sin (θ / 2) ^ 2) (n j : ℤ) :
    let u : ℝ → ℝ → ℝ := fun n j => Real.cos (θ * j - Ω * n)
    u (n + 1) j + u (n - 1) j - 2 * u n j = lam * (u n (j + 1) + u n (j - 1) - 2 * u n j) := by
  intro u
  simp only [u]
  have a := second_difference (θ * j - Ω * n) Ω
  have b := second_difference (θ * j - Ω * n) θ
  rw [show θ * (j : ℝ) - Ω * (n + 1) = θ * j - Ω * n - Ω by ring,
    show θ * (j : ℝ) - Ω * (n - 1) = θ * j - Ω * n + Ω by ring,
    show θ * ((j : ℝ) + 1) - Ω * n = θ * j - Ω * n + θ by ring,
    show θ * ((j : ℝ) - 1) - Ω * n = θ * j - Ω * n - θ by ring, b]
  rw [h] at a
  linarith

/-- On a cubic truss with d directions every wave has a real frequency iff λ ≤ 1/d. -/
theorem cubic_tick_limit (d : ℕ) (hd : 0 < d) (lam : ℝ) (hl : 0 ≤ lam) :
    (∀ θ : Fin d → ℝ, lam * ∑ i, Real.sin (θ i / 2) ^ 2 ≤ 1) ↔ lam ≤ 1 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  constructor
  · intro h
    simpa using h fun _ => π
  · intro h θ
    refine (mul_le_mul_of_nonneg_left ?_ hl).trans h
    calc ∑ i, Real.sin (θ i / 2) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Real.sin_sq_le_one _
      _ = d := by simp

/-- At the largest tick, a wave along the body diagonal of a cubic truss (equal phase θ on every
    axis) has no lag: Ω = θ, which is the speed c for every wavelength. -/
theorem diagonal_no_lag (d : ℕ) (hd : 0 < d) (θ Ω : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) (w0 : 0 ≤ Ω)
    (w1 : Ω ≤ π)
    (h : Real.sin (Ω / 2) ^ 2 = 1 / d * ∑ _i : Fin d, Real.sin (θ / 2) ^ 2) : Ω = θ := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : Real.sin (Ω / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
    rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have p1 : 0 ≤ Real.sin (Ω / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have p2 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 := (pow_left_inj₀ p1 p2 two_ne_zero).mp h2
  have := Real.injOn_sin (show Ω / 2 ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨by linarith, by linarith⟩)
    (show θ / 2 ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨by linarith, by linarith⟩) h3
  linarith

/-- Along a strut, whenever λ < 1, every wave lags: Ω < √λ·θ, so its phase speed is below c.
    In two or more dimensions λ ≤ 1/d < 1, so no choice of tick removes this. -/
theorem axis_lag (lam θ Ω : ℝ) (hl : 0 < lam) (hl1 : lam < 1) (h0 : 0 < θ) (h1 : θ ≤ π)
    (w1 : Ω ≤ π) (h : Real.sin (Ω / 2) = Real.sqrt lam * Real.sin (θ / 2)) :
    Ω < Real.sqrt lam * θ := by
  have s0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hl
  have s1 : Real.sqrt lam < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hl1
  have hr := sine_ratio (Real.sqrt lam * (θ / 2)) (θ / 2) (by positivity)
    (by nlinarith) (by linarith)
  have hlt : Real.sin (Ω / 2) < Real.sin (Real.sqrt lam * (θ / 2)) := by
    rw [h]
    refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ θ / 2 by linarith)
    linarith
  by_contra hn
  push Not at hn
  have hy : 0 < Real.sqrt lam * (θ / 2) := by positivity
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := Real.sqrt lam * (θ / 2)) (y := Ω / 2)
    (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  linarith

end Ticks

/-! **Runs.** A ring of 12 nodes with λ = 1, kicked at node 0. -/

/-- Strut weights of a ring. -/
def ringStruts (N : ℕ) {R : Type*} [Zero R] (k : R) (x y : Fin N) : R :=
  if (x.val + 1) % N = y.val ∨ (y.val + 1) % N = x.val then k else 0

/-- Present values after n ticks, starting from rest with 1 at node 0. -/
def kickedRing (N : ℕ) (lam : ℚ) (n : ℕ) : List ℚ :=
  (runArr (waveTick (ringStruts N lam)) n
    (Vector.ofFn fun i => if i.val = 0 then (0, 1) else (0, 0))).toList.map Prod.snd

-- After 3 ticks nodes 4 to 8, more than three struts away, have heard nothing.
#guard kickedRing 12 1 3 = [0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1]
#guard ((kickedRing 12 (1 / 3) 3).drop 4).take 5 = [0, 0, 0, 0, 0]

end QTS

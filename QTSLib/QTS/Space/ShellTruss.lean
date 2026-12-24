/-
  QTS · ShellTruss
  Spherical shells of struts: inverse-square law and rotation curves.
  Sections §46 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.FieldEnergy

open Real Filter Topology

namespace QTS

/-! ## §46 Shells: inverse-square gravity and rotation curves

`inverse_square` (§9b) assumed the flux through a sphere. Here it follows from the strut law. Take
shells n = 0, 1, 2, … a distance a apart, with total conductance w n between shells n and n + 1,
and mass m n on shell n. Balance at each shell gives w n·(φ(n+1) − φ n) = 4πG·(mass inside).

How gravity falls off is then set by how strut capacity grows with radius:
* w ∝ r² (struts spread evenly over the sphere): g = GM/r², and orbital speeds fall as 1/√r.
* w ∝ r: g ∝ 1/r and orbital speeds are constant.

`flat_rotation_iff` makes this exact: outside the mass, rotation curves are flat iff w ∝ r. This
is a conditional statement. QTS has not derived w ∝ r at any scale, and nothing here says that
galaxies work this way rather than by unseen mass. -/

/-- A spherically symmetric truss reduced to its shells. -/
structure ShellTruss where
  G : ℝ
  G_pos : 0 < G
  /-- shell spacing -/
  a : ℝ
  a_pos : 0 < a
  /-- radius of the gap between shells n and n + 1 -/
  r : ℕ → ℝ
  r_pos : ∀ n, 0 < r n
  /-- total strut conductance between shells n and n + 1 -/
  w : ℕ → ℝ
  w_pos : ∀ n, 0 < w n
  φ : ℕ → ℝ
  m : ℕ → ℝ
  poisson_zero : w 0 * (φ 1 - φ 0) = 4 * π * G * m 0
  poisson_succ : ∀ n, w (n + 1) * (φ (n + 2) - φ (n + 1)) - w n * (φ (n + 1) - φ n)
    = 4 * π * G * m (n + 1)

namespace ShellTruss
variable (T : ShellTruss)

/-- Mass on shells 0, …, n. -/
def enclosed (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), T.m i

/-- Field strength between shells n and n + 1. -/
noncomputable def g (n : ℕ) : ℝ := (T.φ (n + 1) - T.φ n) / T.a

/-- Squared speed of a circular orbit, v² = g·r. -/
noncomputable def orbitalSpeedSq (n : ℕ) : ℝ := T.g n * T.r n

/-- Gauss's law for shells, from the strut law alone. -/
theorem shell_gauss (n : ℕ) :
    T.w n * (T.φ (n + 1) - T.φ n) = 4 * π * T.G * T.enclosed n := by
  induction n with
  | zero => simpa [enclosed] using T.poisson_zero
  | succ n ih =>
    have h := T.poisson_succ n
    have e : T.enclosed (n + 1) = T.enclosed n + T.m (n + 1) := by
      unfold enclosed; rw [Finset.sum_range_succ]
    rw [e, mul_add, ← ih, ← h]; ring

theorem field_eq (n : ℕ) : T.g n = 4 * π * T.G * T.enclosed n / (T.w n * T.a) := by
  have ha := T.a_pos; have hw := T.w_pos n
  rw [← T.shell_gauss n]; unfold g; field_simp

/-- Newton's shell theorem, inside: a hollow truss has no field in its cavity. -/
theorem hollow_no_field (n : ℕ) (h : ∀ i ≤ n, T.m i = 0) : T.g n = 0 := by
  have : T.enclosed n = 0 := Finset.sum_eq_zero fun i hi => h i (by
    have := Finset.mem_range.mp hi; omega)
  rw [T.field_eq, this]; simp

/-- Inverse-square law from struts: if they fill the sphere evenly, w = 4πr²/a, then
    g = G·M(inside)/r². -/
theorem inverse_square_of_area (n : ℕ) (hw : T.w n = 4 * π * T.r n ^ 2 / T.a) :
    T.g n = T.G * T.enclosed n / T.r n ^ 2 := by
  have ha := T.a_pos; have hr := T.r_pos n; have := Real.pi_pos
  rw [T.field_eq, hw]; field_simp

/-- No mass outside shell N: the enclosed mass stays constant. -/
theorem enclosed_const (N : ℕ) (hvac : ∀ i, N < i → T.m i = 0) (n : ℕ) (hn : N ≤ n) :
    T.enclosed n = T.enclosed N := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have e : T.enclosed (n + 1) = T.enclosed n + T.m (n + 1) := by
      unfold enclosed; rw [Finset.sum_range_succ]
    rw [e, ih, hvac (n + 1) (by omega), add_zero]

/-- Outside the mass, rotation curves are flat iff strut conductance grows in proportion to r. -/
theorem flat_rotation_iff (N : ℕ) (hM : 0 < T.enclosed N) (hvac : ∀ i, N < i → T.m i = 0) :
    (∀ n ≥ N, T.orbitalSpeedSq n = T.orbitalSpeedSq N) ↔
      ∀ n ≥ N, T.w n / T.r n = T.w N / T.r N := by
  have hG := T.G_pos; have hπ := Real.pi_pos; have ha := T.a_pos
  refine forall₂_congr fun n hn => ?_
  have hv : ∀ k, T.enclosed k = T.enclosed N →
      T.orbitalSpeedSq k = 4 * π * T.G * T.enclosed N / T.a * (T.w k / T.r k)⁻¹ := by
    intro k hk
    have := T.w_pos k; have := T.r_pos k
    unfold orbitalSpeedSq; rw [T.field_eq, hk]; field_simp
  rw [hv n (T.enclosed_const N hvac n hn), hv N rfl]
  have hc : 4 * π * T.G * T.enclosed N / T.a ≠ 0 := by positivity
  rw [mul_right_inj' hc, inv_inj]

/-- With evenly spread struts, speeds outside the mass obey v² = GM/r (Keplerian fall-off). -/
theorem keplerian_speed (N n : ℕ) (hvac : ∀ i, N < i → T.m i = 0) (hn : N ≤ n)
    (hw : T.w n = 4 * π * T.r n ^ 2 / T.a) :
    T.orbitalSpeedSq n = T.G * T.enclosed N / T.r n := by
  have hr := T.r_pos n
  unfold orbitalSpeedSq
  rw [T.inverse_square_of_area n hw, T.enclosed_const N hvac n hn]; field_simp

end ShellTruss

/-- A shell truss with one unit of mass at the centre and any positive conductances, so the
    theorems above are not vacuous. -/
noncomputable def pointMassShells (r w : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hw : ∀ n, 0 < w n) :
    ShellTruss where
  G := 1
  G_pos := one_pos
  a := 1
  a_pos := one_pos
  r := r
  r_pos := hr
  w := w
  w_pos := hw
  φ n := ∑ i ∈ Finset.range n, 4 * π / w i
  m n := if n = 0 then 1 else 0
  poisson_zero := by
    have := (hw 0).ne'
    simp; field_simp
  poisson_succ n := by
    have h1 := (hw n).ne'; have h2 := (hw (n + 1)).ne'
    simp only [Finset.sum_range_succ, add_sub_cancel_left, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    field_simp; ring

end QTS

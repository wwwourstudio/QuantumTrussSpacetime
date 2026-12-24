/-
  QTS · LatticeWaves
  Lattice dispersion, frequency cutoff, Verlet energy invariant, CFL.
  Sections §3, §4 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Geometry.ReggeGeometry

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §3 Truss waves and light

A 1D chain of joints (spacing a, member stiffness s = T/(m a)) has the equation of motion
ü_n = s·(u_{n+1} + u_{n−1} − 2u_n). Plane waves cos(k n a − ω t) solve it exactly when
ω² = 4 s sin²(ka/2). -/

lemma second_difference (x h : ℝ) :
    Real.cos (x + h) + Real.cos (x - h) - 2 * Real.cos x
      = -4 * Real.sin (h / 2) ^ 2 * Real.cos x := by
  have h2 : Real.cos h = 1 - 2 * Real.sin (h / 2) ^ 2 := by
    have : h = 2 * (h / 2) := by ring
    conv_lhs => rw [this]
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (h / 2)]
  rw [Real.cos_add, Real.cos_sub, h2]; ring

/-- Lattice dispersion: with ω² = 4 s sin²(ka/2), the plane wave satisfies the discrete
    equation of motion at every joint n and time t. -/
theorem lattice_dispersion (s k a ω : ℝ) (hω : ω ^ 2 = 4 * s * Real.sin (k * a / 2) ^ 2)
    (n : ℤ) (t : ℝ) :
    -ω ^ 2 * Real.cos (k * n * a - ω * t) =
      s * (Real.cos (k * (n + 1) * a - ω * t) + Real.cos (k * (n - 1) * a - ω * t)
            - 2 * Real.cos (k * n * a - ω * t)) := by
  have e1 : k * (n + 1) * a - ω * t = (k * n * a - ω * t) + k * a := by ring
  have e2 : k * (n - 1) * a - ω * t = (k * n * a - ω * t) - k * a := by ring
  rw [e1, e2, second_difference, hω]; ring

/-- Planck cutoff: no truss mode exceeds ω_max = 2√s. With a = ℓ_p and c = a√s this is
    2c/ℓ_p, i.e. f_max = c/(π ℓ_p) ≈ 5.9 × 10⁴² Hz (top of the DC-2 band). -/
theorem frequency_cutoff (s k a ω : ℝ) (hs : 0 ≤ s)
    (hω : ω ^ 2 = 4 * s * Real.sin (k * a / 2) ^ 2) : ω ^ 2 ≤ 4 * s := by
  rw [hω]
  have := Real.sin_sq_le_one (k * a / 2)
  nlinarith

/-- Ambient light sees smooth 3D space. With c = a√s, for any ka > 0 the truss phase
    velocity sits between c(1 − (ka)²/24) and c. For visible light on a Planck-spaced
    truss, ka ≈ 2 × 10⁻²⁸, so the deviation from c is ~10⁻⁵⁸: unobservable. -/
theorem light_near_continuum (c k a : ℝ) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) :
    let ω := 2 * c / a * Real.sin (k * a / 2)
    c * k * (1 - (k * a) ^ 2 / 24) < ω ∧ ω ≤ c * k := by
  intro ω
  set x := k * a / 2 with hx
  have hx0 : 0 < x := by positivity
  have up := Real.sin_le hx0.le
  have lo := Real.sin_gt_sub_cube hx0
  have hω : ω = c * k * (Real.sin x / x) := by
    simp only [ω, hx]; field_simp
  rw [hω]
  constructor
  · have : 1 - (k * a) ^ 2 / 24 < Real.sin x / x := by
      rw [lt_div_iff₀ hx0]
      have : (k * a) ^ 2 = 4 * x ^ 2 := by rw [hx]; ring
      rw [this]; nlinarith
    have hck : 0 < c * k := by positivity
    nlinarith
  · have : Real.sin x / x ≤ 1 := by rw [div_le_one hx0]; exact up
    have hck : 0 < c * k := by positivity
    nlinarith
/-! ## §4 Explicit integration (Verlet) and CFL -/

/-- Leapfrog for ẍ = −ω²x with step h: x_{n+1} = q x_n − x_{n−1}, q = 2 − h²ω².
    The state is the pair (x_n, x_{n−1}). -/
def verlet (q x0 x1 : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x1, x0)
  | n + 1 => let p := verlet q x0 x1 n; (q * p.1 - p.2, p.1)

/-- Discrete energy. -/
def verletQ (q : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2 - q * p.1 * p.2

theorem verlet_conserves (q x0 x1 : ℝ) (n : ℕ) :
    verletQ q (verlet q x0 x1 n) = verletQ q (x1, x0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih]; simp only [verlet, verletQ]; ring

/-- CFL condition: 0 < hω < 2 ⇒ q² < 4. -/
theorem cfl (h ω : ℝ) (hh : 0 < h) (hω : 0 < ω) (hcfl : h * ω < 2) :
    (2 - h ^ 2 * ω ^ 2) ^ 2 < 4 := by
  have hu0 : 0 < (h * ω) ^ 2 := by positivity
  have p := mul_pos hh hω
  have hu : (h * ω) ^ 2 < 4 := by
    calc (h * ω) ^ 2 = (h * ω) * (h * ω) := sq _
      _ < 2 * 2 := mul_lt_mul'' hcfl hcfl p.le p.le
      _ = 4 := by norm_num
  have e : h ^ 2 * ω ^ 2 = (h * ω) ^ 2 := by ring
  rw [e]; nlinarith

/-- Stability: under CFL every iterate stays bounded by the initial energy. -/
theorem verlet_stable (q x0 x1 : ℝ) (hq : q ^ 2 < 4) (n : ℕ) :
    (verlet q x0 x1 n).1 ^ 2 ≤ verletQ q (x1, x0) / (1 - q ^ 2 / 4) := by
  have hpos : 0 < 1 - q ^ 2 / 4 := by linarith
  rw [le_div_iff₀ hpos, ← verlet_conserves q x0 x1 n]
  obtain ⟨a, b⟩ := verlet q x0 x1 n
  simp only [verletQ]
  nlinarith [sq_nonneg (b - q * a / 2)]

end QTS

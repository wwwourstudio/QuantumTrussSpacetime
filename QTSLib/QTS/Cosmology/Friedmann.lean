/-
  QTS · Friedmann
  Friedmann power laws, acceleration criterion, de Sitter.
  Sections §17 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Relativity.Causality

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §17 Cosmology: the universe as an expanding truss

Scale factor a(t) multiplies every strut length. Hubble rate H = ȧ/a. Flat Friedmann
equation H² = (8πG/3)ρ, with ρ ∝ a^{−3(1+w)} for equation of state w. -/

/-- Power-law expansion a = t^p has Hubble rate H = p/t. -/
theorem powerlaw_hubble (p t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s ^ p) (p / t * t ^ p) t := by
  have := Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
  convert this using 1
  rw [Real.rpow_sub_one ht.ne']; ring

/-- Friedmann for power laws: H = p/t is solved by the density ρ = 3p²/(8πG t²). -/
theorem friedmann_powerlaw (G p t : ℝ) (hG : 0 < G) (ht : 0 < t) :
    (p / t) ^ 2 = 8 * π * G / 3 * (3 * p ^ 2 / (8 * π * G * t ^ 2)) := by
  have := Real.pi_pos; field_simp

/-- Matching ρ ∝ t^{−3p(1+w)} to ρ ∝ t^{−2} fixes p = 2/(3(1+w)):
    matter (w = 0) gives a ∝ t^{2/3}, radiation (w = 1/3) gives a ∝ t^{1/2}. -/
theorem expansion_exponent (p w : ℝ) (hw : -1 < w) :
    3 * p * (1 + w) = 2 ↔ p = 2 / (3 * (1 + w)) := by
  have : 0 < 1 + w := by linarith
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp

theorem matter_era : (2 : ℝ) / (3 * (1 + 0)) = 2 / 3 := by norm_num
theorem radiation_era : (2 : ℝ) / (3 * (1 + 1 / 3)) = 1 / 2 := by norm_num

/-- Deceleration q = −äa/ȧ² = 1/p − 1 for a = t^p. With p = 2/(3(1+w)) this is (1 + 3w)/2,
    so expansion accelerates exactly when w < −1/3. -/
theorem deceleration (w : ℝ) (hw : -1 < w) :
    1 / (2 / (3 * (1 + w))) - 1 = (1 + 3 * w) / 2 := by
  have : 0 < 1 + w := by linarith
  field_simp; ring

theorem accelerates_iff (w : ℝ) : (1 + 3 * w) / 2 < 0 ↔ w < -1 / 3 := by
  constructor <;> intro h <;> linarith

/-- de Sitter: a = e^{Ht} has constant Hubble rate H (vacuum energy, w = −1). -/
theorem deSitter (H t : ℝ) :
    HasDerivAt (fun s => Real.exp (H * s)) (H * Real.exp (H * t)) t := by
  have := ((hasDerivAt_id' t).const_mul H).exp
  convert this using 1; ring

/-- de Sitter always accelerates: ä = H² a > 0. -/
theorem deSitter_accelerates (H t : ℝ) (hH : H ≠ 0) : 0 < H ^ 2 * Real.exp (H * t) := by
  have := Real.exp_pos (H * t); positivity

/-- Λ is constant in de Sitter: ρ ∝ a^{−3(1+w)} with w = −1 has exponent 0. -/
theorem vacuum_density_constant (a ρ₀ : ℝ) : ρ₀ * a ^ (-3 * (1 + (-1 : ℝ))) = ρ₀ := by
  norm_num

/-- Redshift: light emitted at scale factor a arrives with 1 + z = a₀/a. In an expanding
    truss (a < a₀) every distant source is redshifted, z > 0. -/
theorem redshift_pos (a a₀ : ℝ) (ha : 0 < a) (hexp : a < a₀) : 0 < a₀ / a - 1 := by
  rw [sub_pos, one_lt_div ha]; exact hexp

end QTS

/-
  QTS · Stars
  Uniform star: hydrostatic profile and central pressure.
  Sections §24 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Quantum.QuantumStruts

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §24 Stars: hydrostatic equilibrium

A star is a compaction held up by pressure against its own gravity:
dP/dr = −G M(r) ρ / r². For uniform density ρ and radius R, M(r) = (4/3)πρr³ and the exact
solution is P(r) = (2π/3)Gρ²(R² − r²). It vanishes at the surface and peaks at the centre
at P_c = 3GM²/(8πR⁴). A compaction whose radius falls to 2GM/c² becomes a black hole (§12). -/

theorem uniform_star (G ρ R r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x => 2 * π / 3 * G * ρ ^ 2 * (R ^ 2 - x ^ 2))
      (-(G * (4 / 3 * π * ρ * r ^ 3) * ρ / r ^ 2)) r := by
  have := ((hasDerivAt_pow 2 r).const_sub (R ^ 2)).const_mul (2 * π / 3 * G * ρ ^ 2)
  convert this using 1
  push_cast; field_simp; ring

theorem uniform_star_surface (G ρ R : ℝ) : 2 * π / 3 * G * ρ ^ 2 * (R ^ 2 - R ^ 2) = 0 := by
  ring

/-- Central pressure in terms of total mass: P_c = 3GM²/(8πR⁴). -/
theorem central_pressure (G ρ R : ℝ) (_hR : R ≠ 0) :
    2 * π / 3 * G * ρ ^ 2 * (R ^ 2 - 0 ^ 2) =
      3 * G * (4 / 3 * π * ρ * R ^ 3) ^ 2 / (8 * π * R ^ 4) := by
  have := Real.pi_pos
  field_simp; ring

end QTS

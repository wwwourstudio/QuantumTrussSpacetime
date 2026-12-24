/-
  QTS · LoadPaths
  Uncoupled rules have no reach; coupled rules reach; averaging.
  Sections §40 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Entanglement.EntanglementModels

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §40 Load paths: what reaches far, what averages out

* An uncoupled rule — each node responds only to its own load — leaves every unloaded node
  at zero: it has no far field.
* A member-coupled rule reaches: on a chain, the response to one point load is nonzero at
  every node.
* The cubic (cos 4θ) stiffness pattern of one orientation cancels against the one rotated 45°.
* Roughness √(s/N) halves when the node count is multiplied by four. -/

/-- A response rule is uncoupled if each node's response depends only on its own load. -/
def Uncoupled {V : Type*} (φ ρ : V → ℝ) : Prop := ∃ f : ℝ → ℝ, f 0 = 0 ∧ ∀ x, φ x = f (ρ x)

/-- Uncoupled rules have no reach: an unloaded node carries zero response. -/
theorem uncoupled_no_reach {V : Type*} {φ ρ : V → ℝ} (h : Uncoupled φ ρ) (x : V)
    (hx : ρ x = 0) : φ x = 0 := by
  obtain ⟨f, hf0, hf⟩ := h
  rw [hf x, hx, hf0]

/-- Chain response to a point load at node 0: g i = |i|. -/
def chainResponse (i : ℤ) : ℤ := |i|

/-- g solves the coupled (discrete Laplace) equation with a single point load at 0. -/
theorem chain_point_load (i : ℤ) :
    chainResponse (i + 1) + chainResponse (i - 1) - 2 * chainResponse i
      = if i = 0 then 2 else 0 := by
  unfold chainResponse
  rcases lt_trichotomy i 0 with h | h | h
  · simp only [h.ne, ↓reduceIte]
    rw [abs_of_neg h, abs_of_neg (by omega : i - 1 < 0),
      abs_of_nonpos (by omega : i + 1 ≤ 0)]; ring
  · subst h; simp
  · simp only [h.ne', ↓reduceIte]
    rw [abs_of_pos h, abs_of_pos (by omega : 0 < i + 1),
      abs_of_nonneg (by omega : 0 ≤ i - 1)]; ring

/-- Member coupling reaches: every node away from the load is unloaded yet responds. -/
theorem coupled_reaches (i : ℤ) (hi : i ≠ 0) :
    chainResponse (i + 1) + chainResponse (i - 1) - 2 * chainResponse i = 0 ∧
      chainResponse i ≠ 0 := by
  refine ⟨by rw [chain_point_load]; simp [hi], ?_⟩
  unfold chainResponse; exact abs_ne_zero.mpr hi

/-- Orientation scatter: the cubic stiffness pattern cancels against its 45° rotation. -/
theorem anisotropy_cancels (θ : ℝ) : Real.cos (4 * θ) + Real.cos (4 * (θ + π / 4)) = 0 := by
  have : 4 * (θ + π / 4) = 4 * θ + π := by ring
  rw [this, Real.cos_add_pi]; ring

/-- Averaging: roughness √(s/N) halves when the node count is multiplied by four. -/
theorem averaging_halves_roughness (s N : ℝ) (hN : 0 < N) :
    Real.sqrt (s / (4 * N)) = Real.sqrt (s / N) / 2 := by
  have : s / (4 * N) = (s / N) / 2 ^ 2 := by field_simp; ring
  rw [this, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

end QTS

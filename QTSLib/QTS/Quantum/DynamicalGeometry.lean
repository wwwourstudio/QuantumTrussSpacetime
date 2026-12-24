/-
  QTS · DynamicalGeometry
  Geometries that mix; interacting struts.
  Sections §34 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Gauge.YangMills

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §34 Geometries that actually evolve; struts that interact

Two truss geometries with Regge actions S₁, S₂ and a Pachner/strut-flip amplitude g. The
off-diagonal term makes the Hamiltonian fail to commute with "being in geometry 1" exactly
when g ≠ 0, so amplitude moves between geometries. Two strut qubits interact through J. -/

noncomputable def geomH (S₁ S₂ g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(S₁ : ℂ), (g : ℂ); (g : ℂ), (S₂ : ℂ)]
def geomP : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

theorem geomH_hermitian (S₁ S₂ g : ℝ) : (geomH S₁ S₂ g).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j; fin_cases i <;> fin_cases j <;> simp [geomH, Matrix.conjTranspose_apply]

/-- Geometries mix iff the transition amplitude is nonzero. -/
theorem geometries_mix (S₁ S₂ g : ℝ) :
    geomH S₁ S₂ g * geomP = geomP * geomH S₁ S₂ g ↔ g = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 1) 0
    simpa [geomH, geomP, Matrix.mul_apply, Fin.sum_univ_two] using this
  · rintro rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [geomH, geomP, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two interacting struts, basis |00⟩,|01⟩,|10⟩,|11⟩: cost ε each, interaction J when both
    are present, creation/destruction amplitude g. -/
noncomputable def twoStrutH (ε J g : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, (g : ℂ), (g : ℂ), 0; (g : ℂ), (ε : ℂ), 0, (g : ℂ);
     (g : ℂ), 0, (ε : ℂ), (g : ℂ); 0, (g : ℂ), (g : ℂ), ((2 * ε + J : ℝ) : ℂ)]

theorem twoStrutH_hermitian (ε J g : ℝ) : (twoStrutH ε J g).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoStrutH, Matrix.conjTranspose_apply]

/-- The struts interact: E(11) − E(01) − E(10) + E(00) = J. -/
theorem two_strut_interaction (ε J g : ℝ) :
    twoStrutH ε J g 3 3 - twoStrutH ε J g 1 1 - twoStrutH ε J g 2 2 + twoStrutH ε J g 0 0 = J := by
  simp [twoStrutH]; ring

end QTS

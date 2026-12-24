/-
  QTS · QuantumRegge
  Quantum Regge Hamiltonian with geometry-changing moves.
  Sections §29 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Gravity.OneTruss

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §29 Quantum Regge geometry

Basis states |c⟩ are whole truss geometries ℓ(c). The Hamiltonian is H = V + T:
* V = `reggeHamiltonian` is diagonal, with the classical Regge action of ℓ(c) as its entry.
  Using the action as an energy is a modelling choice, not a derivation.
* T is a Hermitian matrix of amplitudes for moves between geometries (e.g. Pachner moves).
  It is an input; nothing here says which T nature uses.

V alone has no dynamics: every sharp geometry is frozen (`regge_diagonal_frozen`). A geometry c
moves as soon as T connects it to some other geometry (`regge_geometry_moves`). That a sharp
state has energy equal to its Regge action (`regge_sharp_energy`) reads back the diagonal of H;
it is not a derivation of classical Regge gravity as a limit. -/

section EvolveDeriv
open Matrix
open scoped Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Schrödinger equation at t = 0: d/dt exp(−iHt) = −iH. -/
theorem hasDerivAt_evolve_zero (H : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => evolve t H) ((-Complex.I) • H) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) ((-Complex.I) • H) (0 : ℝ)
  have e : (fun t : ℝ => evolve t H) =
      fun t : ℝ => NormedSpace.exp (t • ((-Complex.I) • H)) := by
    funext t; unfold evolve; congr 1
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
  rw [e]
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

/-- A state that never changes under exp(−iHt) commutes with H. -/
theorem commute_of_stationary (H ρ : Matrix n n ℂ) (hH : H.IsHermitian)
    (h : ∀ t : ℝ, evolve t H * ρ * (evolve t H)ᴴ = ρ) : H * ρ = ρ * H := by
  have hc : ∀ t : ℝ, evolve t H * ρ = ρ * evolve t H := fun t => by
    calc evolve t H * ρ = evolve t H * ρ * ((evolve t H)ᴴ * evolve t H) := by
          rw [evolve_unitary t H hH, Matrix.mul_one]
      _ = (evolve t H * ρ * (evolve t H)ᴴ) * evolve t H := by simp only [Matrix.mul_assoc]
      _ = ρ * evolve t H := by rw [h t]
  have hd := hasDerivAt_evolve_zero H
  have h1 := hd.mul_const ρ
  have h2 := hd.const_mul ρ
  have e : (fun t : ℝ => evolve t H * ρ) = fun t : ℝ => ρ * evolve t H := funext hc
  rw [e] at h1
  have := h1.unique h2
  rw [Matrix.smul_mul, Matrix.mul_smul] at this
  exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) this

end EvolveDeriv

section QuantumRegge
open Matrix
variable {Ed H Conf : Type*} [Fintype Ed] [Fintype H] [DecidableEq Ed]
  [Fintype Conf] [DecidableEq Conf]

/-- The diagonal part V: the Regge action of each geometry. -/
noncomputable def reggeHamiltonian (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) :
    Matrix Conf Conf ℂ :=
  Matrix.diagonal fun c => (R.action (ℓ c) : ℂ)

/-- The full Hamiltonian H = V + T, with T the amplitudes for moves between geometries. -/
noncomputable def reggeMoveHamiltonian (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) : Matrix Conf Conf ℂ :=
  reggeHamiltonian R ℓ + T

omit [Fintype Conf] in
theorem reggeHamiltonian_hermitian (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) :
    (reggeHamiltonian R ℓ).IsHermitian := by
  unfold reggeHamiltonian Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose]
  congr 1

omit [Fintype Conf] in
theorem reggeMoveHamiltonian_hermitian (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) : (reggeMoveHamiltonian R ℓ T).IsHermitian :=
  (reggeHamiltonian_hermitian R ℓ).add hT

/-- The energy of the sharp geometry |c⟩⟨c| is its Regge action, when moves always change the
    geometry (T c c = 0). True by construction of V. -/
theorem regge_sharp_energy (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) (T : Matrix Conf Conf ℂ)
    (c : Conf) (hT : T c c = 0) :
    (Matrix.single c c (1 : ℂ) * reggeMoveHamiltonian R ℓ T).trace = R.action (ℓ c) := by
  rw [Matrix.trace_single_mul]
  simp [reggeMoveHamiltonian, reggeHamiltonian, hT]

/-- The expected energy tr(ρH) is conserved under exp(−iHt), for all t. -/
theorem quantum_regge_conserved (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ)
    (T : Matrix Conf Conf ℂ) (hT : T.IsHermitian) (t : ℝ) (ρ : Matrix Conf Conf ℂ) :
    (evolve t (reggeMoveHamiltonian R ℓ T) * ρ * (evolve t (reggeMoveHamiltonian R ℓ T))ᴴ *
      reggeMoveHamiltonian R ℓ T).trace = (ρ * reggeMoveHamiltonian R ℓ T).trace :=
  schrodinger_energy t _ ρ (reggeMoveHamiltonian_hermitian R ℓ T hT)

/-- Without moves nothing happens: under V alone every sharp geometry is frozen for all time. -/
theorem regge_diagonal_frozen (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) (c : Conf) (t : ℝ) :
    evolve t (reggeHamiltonian R ℓ) * Matrix.single c c (1 : ℂ) *
      (evolve t (reggeHamiltonian R ℓ))ᴴ = Matrix.single c c 1 := by
  have hcomm : Commute (Matrix.single c c (1 : ℂ)) (reggeHamiltonian R ℓ) := by
    unfold reggeHamiltonian
    change _ * _ = _ * _
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; ring
    · simp
  have hU : Commute (Matrix.single c c (1 : ℂ)) (evolve t (reggeHamiltonian R ℓ)) :=
    (hcomm.smul_right _).exp_right
  have hu : evolve t (reggeHamiltonian R ℓ) * (evolve t (reggeHamiltonian R ℓ))ᴴ = 1 :=
    mul_eq_one_comm.mp (evolve_unitary t _ (reggeHamiltonian_hermitian R ℓ))
  rw [← hU.eq, Matrix.mul_assoc, hu, Matrix.mul_one]

/-- With moves geometry evolves: if T connects c to a different geometry d, the sharp geometry
    |c⟩⟨c| does not stay put. -/
theorem regge_geometry_moves (R : Regge4 Ed H) (ℓ : Conf → Ed → ℝ) (T : Matrix Conf Conf ℂ)
    (hT : T.IsHermitian) (c d : Conf) (hcd : d ≠ c) (hmove : T d c ≠ 0) :
    ∃ t : ℝ, evolve t (reggeMoveHamiltonian R ℓ T) * Matrix.single c c (1 : ℂ) *
      (evolve t (reggeMoveHamiltonian R ℓ T))ᴴ ≠ Matrix.single c c 1 := by
  by_contra hcon
  push Not at hcon
  have h := commute_of_stationary _ _ (reggeMoveHamiltonian_hermitian R ℓ T hT) hcon
  have hdc := congrFun (congrFun h d) c
  simp [Matrix.mul_apply, Matrix.single_apply, reggeMoveHamiltonian, reggeHamiltonian,
    hcd, hcd.symm] at hdc
  exact hmove hdc

end QuantumRegge

end QTS

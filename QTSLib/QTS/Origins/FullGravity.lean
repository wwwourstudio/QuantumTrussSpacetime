/-
  QTS · Full gravity
  The nonlinear equations of gravity on a truss.
  Section §98 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.CoupledAction

open Real Filter Topology

namespace QTS

/-! ## §98 Full gravity

The nonlinear equations of gravity on a truss of four-dimensional blocks.

* **Light decides.** Gravity's weak law along nine struts of light fixes all of it, except one constant Λ. Jacobson
  (1995) used the same step on smooth spacetime.
* **Schläfli's identity**, assumed in §18, is proved here in four dimensions, for any truss.
* **Full gravity.** With it, stationary action gives Regge's equations with nothing assumed about the geometry.

What is not proved. Blocks here have ordinary (Euclidean) angles; §100 adds time. That solutions of Regge's equations
close in on Einstein's when the struts are short is the conclusion of published studies; §101 proves the step for the rule
of §85. Stationary action (see §102), the area law for it and the coupling to matter are assumed, and G and Λ are not predicted. Every triangle is
compared with a full turn, so the truss has no edge. -/

namespace FullGravity

/-! ### Light decides -/
section Light

/-- A direction that light can take, for struts of weight w. -/
def IsLight (w k : Fin 4 → ℝ) : Prop := ∑ i, (w i)⁻¹ * k i ^ 2 = 0

/-- The flat geometry of the truss. -/
noncomputable def flat (w : Fin 4 → ℝ) (i j : Fin 4) : ℝ := if i = j then (w i)⁻¹ else 0

/-- Nine light directions: both ways along each axis, and three slanted ones. -/
noncomputable def nine : Fin 9 → Fin 4 → ℝ :=
  ![![1, 1, 0, 0], ![1, -1, 0, 0], ![1, 0, 1, 0], ![1, 0, -1, 0], ![1, 0, 0, 1], ![1, 0, 0, -1],
    ![5, 3, 4, 0], ![5, 0, 3, 4], ![5, 4, 0, 3]]

/-- All nine are directions of light. -/
theorem nine_are_light (a : Fin 9) : IsLight (lightWeights 1) (nine a) := by
  fin_cases a <;> simp [IsLight, nine, lightWeights, Fin.sum_univ_four] <;> norm_num

/-- **Nine struts of light are enough.** A symmetric tensor that stretches none of them is a multiple of the
    flat geometry. -/
theorem nine_light_struts (S : Fin 4 → Fin 4 → ℝ) (sym : ∀ i j, S i j = S j i)
    (zero : ∀ a, stretch S (nine a) = 0) : ∃ φ : ℝ, ∀ i j, S i j = φ * flat (lightWeights 1) i j := by
  have z := fun a => zero a
  simp only [stretch, Fin.sum_univ_four] at z
  have z0 := z 0; have z1 := z 1; have z2 := z 2; have z3 := z 3; have z4 := z 4
  have z5 := z 5; have z6 := z 6; have z7 := z 7; have z8 := z 8
  simp [nine] at z0 z1 z2 z3 z4 z5 z6 z7 z8
  have s1 := sym 1 0; have s2 := sym 2 0; have s3 := sym 3 0
  have s4 := sym 2 1; have s5 := sym 3 1; have s6 := sym 3 2
  refine ⟨-S 0 0, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [flat, lightWeights] <;> linarith

/-- Where each of the ten numbers of a symmetric tensor sits. -/
def slot : Fin 4 → Fin 4 → Fin 10 := ![![0, 1, 2, 3], ![1, 4, 5, 6], ![2, 5, 7, 8], ![3, 6, 8, 9]]

/-- **Eight never are**, whichever directions they take. -/
theorem eight_are_not_enough (k : Fin 8 → Fin 4 → ℝ) : ∃ S : Fin 4 → Fin 4 → ℝ, (∀ i j, S i j = S j i) ∧
    (∀ a, stretch S (k a) = 0) ∧ ¬ ∃ φ : ℝ, ∀ i j, S i j = φ * flat (lightWeights 1) i j := by
  let f : (Fin 10 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) :=
    { toFun := fun v => Fin.cons (v 9) fun a => stretch (fun i j => v (slot i j)) (k a)
      map_add' := fun u v => by
        funext a; refine Fin.cases ?_ (fun a => ?_) a
        · simp
        · simp only [Fin.cons_succ, Pi.add_apply, stretch, ← Finset.sum_add_distrib, add_mul]
      map_smul' := fun c v => by
        funext a; refine Fin.cases ?_ (fun a => ?_) a
        · simp
        · simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, stretch, Finset.mul_sum, RingHom.id_apply,
            mul_assoc] }
  have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp hk
  rw [LinearMap.mem_ker] at hv
  refine ⟨fun i j => v (slot i j), fun i j => by fin_cases i <;> fin_cases j <;> rfl,
    fun a => by have := congrFun hv a.succ; simpa [f] using this, ?_⟩
  rintro ⟨φ, h⟩
  have h9 : v 9 = 0 := by have := congrFun hv 0; simpa [f] using this
  have p : φ = 0 := by have := h 3 3; simp [slot, flat, lightWeights, h9] at this; exact this.symm
  subst p
  apply hne
  have all : ∀ i j, v (slot i j) = 0 := fun i j => by simpa using h i j
  funext n
  fin_cases n
  exacts [all 0 0, all 0 1, all 0 2, all 0 3, all 1 1, all 1 2, all 1 3, all 2 2, all 2 3, all 3 3]

/-- The same for any weight of the ticks. -/
theorem light_decides (lam : ℝ) (hl : 0 < lam) (S : Fin 4 → Fin 4 → ℝ) (sym : ∀ i j, S i j = S j i)
    (zero : ∀ k, IsLight (lightWeights lam) k → stretch S k = 0) :
    ∃ φ : ℝ, ∀ i j, S i j = φ * flat (lightWeights lam) i j := by
  set c := √lam with hc
  have c0 : 0 < c := Real.sqrt_pos.mpr hl
  have cc : c ^ 2 = lam := Real.sq_sqrt hl.le
  let r : Fin 4 → ℝ := ![c⁻¹, 1, 1, 1]
  have z : ∀ a, stretch (fun i j => S i j * r i * r j) (nine a) = 0 := fun a => by
    have l : IsLight (lightWeights lam) (fun i => r i * nine a i) := by
      have := nine_are_light a
      simp only [IsLight, Fin.sum_univ_four, lightWeights, r] at this ⊢
      simp at this ⊢
      have e : lam * (c⁻¹ * nine a 0) ^ 2 = nine a 0 ^ 2 := by rw [← cc]; field_simp
      linarith
    rw [← zero _ l]
    simp only [stretch]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨φ, h⟩ := nine_light_struts _ (fun i j => by simp only [sym i j]; ring) z
  refine ⟨φ, fun i j => ?_⟩
  have e := h i j
  fin_cases i <;> fin_cases j <;> simp [flat, lightWeights, r] at e ⊢ <;>
    try first | exact e | (rcases e with e | e <;> [exact e; exact absurd e c0.ne'])
  rw [← cc]; field_simp at e; linarith

/-- Bending is symmetric when the stretch is. -/
theorem bend_symm (w : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → Node → ℝ) (sym : ∀ i j, h i j = h j i) (i j : Fin 4) :
    bend w h i j = bend w h j i := by
  by_cases e : i = j
  · rw [e]
  · simp only [bend, e, Ne.symm e, ite_false, sym i j, aheadL_comm i j]; abel

/-- A number that no step changes is the same everywhere. -/
theorem same_everywhere (φ : Node → ℝ) (flat : ∀ j, backL j φ = 0) (x y : Node) : φ x = φ y := by
  have one : ∀ j (z : Node), φ (z + step j) = φ z := fun j z => by
    have := congrFun (flat j) (z + step j)
    simp only [backL, LinearMap.coe_mk, AddHom.coe_mk, back, step, add_sub_cancel_right, Pi.zero_apply] at this
    simp only [step]; linarith
  have many : ∀ j (n : ℤ) (z : Node), φ (z + n • step j) = φ z := fun j n => by
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [add_smul, one_smul, ← add_assoc, one, ih]
    | pred n ih => intro z; rw [← one j, sub_smul, one_smul, add_assoc, sub_add_cancel, ih]
  have e : x = y + (x 0 - y 0) • step 0 + (x 1 - y 1) • step 1 + (x 2 - y 2) • step 2 + (x 3 - y 3) • step 3 := by
    funext i; fin_cases i <;> simp [step]
  rw [e, many, many, many, many]

/-- **Einstein's weak equations from light alone.** If gravity obeys its law along every strut of light, and the
    source is conserved, then the whole law holds, with one constant Λ shared by the whole truss. -/
theorem einstein_from_light (lam : ℝ) (hl : 0 < lam) (κ : ℝ) (h S : Fin 4 → Fin 4 → Node → ℝ)
    (hs : ∀ i j, h i j = h j i) (Ss : ∀ i j, S i j = S j i)
    (kept : ∀ j, ∑ i, lightWeights lam i • backL i (S i j) = 0)
    (law : ∀ x k, IsLight (lightWeights lam) k →
      stretch (fun i j => bend (lightWeights lam) h i j x) k = κ * stretch (fun i j => S i j x) k) :
    ∃ Λ : ℝ, ∀ i j x, bend (lightWeights lam) h i j x = κ * S i j x + Λ * flat (lightWeights lam) i j := by
  have w0 : ∀ i, lightWeights lam i ≠ 0 := fun i => by fin_cases i <;> simp [lightWeights, hl.ne']
  have pt : ∀ x, ∃ φ : ℝ, ∀ i j, bend (lightWeights lam) h i j x - κ * S i j x
      = φ * flat (lightWeights lam) i j := fun x => by
    refine light_decides lam hl _ (fun i j => by rw [bend_symm _ h hs i j, Ss i j]) fun k hk => ?_
    have := law x k hk
    simp only [stretch, Finset.mul_sum] at this ⊢
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  choose φ hφ using pt
  have eq : ∀ i j, bend (lightWeights lam) h i j
      = κ • S i j + flat (lightWeights lam) i j • φ := fun i j => by
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hφ x i j]
  have const : ∀ j, backL j φ = 0 := fun j => by
    have b := bend_conserved (lightWeights lam) w0 h j
    have c : ∑ i, lightWeights lam i • κ • backL i (S i j) = 0 := by
      simp_rw [smul_comm _ κ]; rw [← Finset.smul_sum, kept j, smul_zero]
    simp only [eq, map_add, map_smul, smul_add, Finset.sum_add_distrib] at b
    rw [c, zero_add, Finset.sum_eq_single j (fun i _ hi => by simp [flat, hi]) (by simp)] at b
    simpa [flat, smul_smul, w0 j] using b
  refine ⟨φ 0, fun i j x => ?_⟩
  rw [← same_everywhere φ const x 0]; linarith [hφ x i j]
end Light

/-! ### Schläfli's identity in four dimensions -/
section Block

/-- If walls always close up, the changes in their angles cancel. True for any signature. -/
theorem closing_costs_nothing {ι : Type*} [Fintype ι] (c : ι → ι → ℝ → ℝ) (u : ι → ℝ → ℝ) (c' : ι → ι → ℝ)
    (u' : ι → ℝ) (t : ℝ) (sym : ∀ a b, c a b t = c b a t)
    (closed : ∀ a, ∀ᶠ s in 𝓝 t, ∑ b, c a b s * u b s = 0)
    (dc : ∀ a b, HasDerivAt (c a b) (c' a b) t) (du : ∀ a, HasDerivAt (u a) (u' a) t) :
    ∑ a, ∑ b, u a t * u b t * c' a b = 0 := by
  have d : ∀ a, ∑ b, (c' a b * u b t + c a b t * u' b) = 0 := fun a => by
    have h1 : HasDerivAt (fun s => ∑ b, c a b s * u b s) (∑ b, (c' a b * u b t + c a b t * u' b)) t :=
      HasDerivAt.fun_sum fun b _ => (dc a b).mul (du b)
    have h2 : HasDerivAt (fun s => ∑ b, c a b s * u b s) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (closed a)
    exact h1.unique h2
  have swap : ∑ a, ∑ b, u a t * (c a b t * u' b) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := (closed b).self_of_nhds
    calc ∑ a, u a t * (c a b t * u' b) = (∑ a, c b a t * u a t) * u' b := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by rw [sym a b]; ring
      _ = 0 := by rw [this, zero_mul]
  have all : ∑ a, u a t * ∑ b, (c' a b * u b t + c a b t * u' b) = 0 := by simp [d]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, swap, add_zero] at all
  rw [← all]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The table of squared lengths of a block with five corners, bordered by ones (Cayley–Menger). -/
noncomputable def table (s : Fin 5 → Fin 5 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j =>
  Fin.cases (Fin.cases 0 (fun _ => 1) j) (fun a => Fin.cases 1 (fun b => -s a b / 2) j) i

/-- How walls a and b of a block meet: a minor of the table. Wall a lies opposite corner a. -/
noncomputable def wall (s : Fin 5 → Fin 5 → ℝ) (a b : Fin 5) : ℝ := (table s).adjugate a.succ b.succ

theorem table_symm (s : Fin 5 → Fin 5 → ℝ) (h : ∀ a b, s a b = s b a) : (table s).transpose = table s := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp [table, h]

theorem wall_symm (s : Fin 5 → Fin 5 → ℝ) (h : ∀ a b, s a b = s b a) (a b : Fin 5) : wall s a b = wall s b a := by
  have := Matrix.adjugate_transpose (table s)
  rw [table_symm s h] at this
  exact (congrFun (congrFun this b.succ) a.succ)

/-- The walls of a block close up. -/
theorem walls_close (s : Fin 5 → Fin 5 → ℝ) (a : Fin 5) : ∑ b, wall s b a = 0 := by
  have := congrFun (congrFun (Matrix.mul_adjugate (table s)) 0) a.succ
  simpa [Matrix.mul_apply, Fin.sum_univ_succ (n := 5), table, wall, Matrix.one_apply, (Fin.succ_ne_zero a).symm] using this

/-- Sixteen times the squared area of a triangle, from its squared sides. -/
noncomputable def heron3 (x y z : ℝ) : ℝ := (x + y + z) ^ 2 - 2 * (x ^ 2 + y ^ 2 + z ^ 2)

open Matrix in
/-- Jacobi's rule for a 2×2 minor of the adjugate. -/
theorem jacobi_last (M : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ) (h : M.det ≠ 0) :
    M.adjugate.toBlocks₂₂.det = M.det * M.toBlocks₁₁.det := by
  have e : M * fromBlocks 1 M.adjugate.toBlocks₁₂ 0 M.adjugate.toBlocks₂₂
      = fromBlocks M.toBlocks₁₁ 0 M.toBlocks₂₁ (M.det • 1) := by
    have k : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ * fromBlocks M.adjugate.toBlocks₁₁
        M.adjugate.toBlocks₁₂ M.adjugate.toBlocks₂₁ M.adjugate.toBlocks₂₂ = M.det • 1 := by
      rw [fromBlocks_toBlocks, fromBlocks_toBlocks]; exact Matrix.mul_adjugate M
    have b : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := (fromBlocks_toBlocks M).symm
    refine (congrArg (· * fromBlocks 1 M.adjugate.toBlocks₁₂ 0 M.adjugate.toBlocks₂₂) b).trans ?_
    show fromBlocks _ _ _ _ * _ = _
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul] at k
    have k' := fromBlocks_inj.mp k
    rw [fromBlocks_multiply]
    refine fromBlocks_inj.mpr ⟨by simp, ?_, by simp, ?_⟩
    · simpa using k'.2.1
    · simpa using k'.2.2.2
  have d := congrArg Matrix.det e
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul, det_smul, det_one] at d
  simp at d
  have : M.det * M.adjugate.toBlocks₂₂.det = M.det * (M.det * M.toBlocks₁₁.det) := by rw [d]; ring
  exact mul_left_cancel₀ h this

/-- Four rows and two rows make six. -/
def split : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv

theorem split_inr : split (Sum.inr 0) = Fin.succ 3 ∧ split (Sum.inr 1) = Fin.succ 4 := ⟨rfl, rfl⟩

theorem corner_table (s : Fin 5 → Fin 5 → ℝ) (sym : ∀ a b, s a b = s b a) (diag : ∀ a, s a a = 0) :
    ((table s).submatrix split split).toBlocks₁₁ = !![0, 1, 1, 1; 1, 0, -s 0 1 / 2, -s 2 0 / 2;
      1, -s 0 1 / 2, 0, -s 1 2 / 2; 1, -s 2 0 / 2, -s 1 2 / 2, 0] := by
  ext p q
  rw [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply]
  fin_cases p <;> fin_cases q <;>
    first
    | rfl
    | exact congrArg (fun z => -z / 2) (sym _ _)
    | (show -s _ _ / 2 = (0 : ℝ); rw [diag]; norm_num)

theorem corner_det (x y z : ℝ) : Matrix.det !![0, 1, 1, 1; 1, 0, -x / 2, -z / 2;
      1, -x / 2, 0, -y / 2; 1, -z / 2, -y / 2, 0] = -heron3 x y z / 4 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, heron3]
  ring

theorem area_last (s : Fin 5 → Fin 5 → ℝ) (sym : ∀ a b, s a b = s b a) (diag : ∀ a, s a a = 0)
    (h : (table s).det ≠ 0) :
    4 * (wall s 3 3 * wall s 4 4 - wall s 3 4 ^ 2) = -(table s).det * heron3 (s 0 1) (s 1 2) (s 2 0) := by
  have hd : ((table s).submatrix split split).det = (table s).det := Matrix.det_submatrix_equiv_self split _
  have j := jacobi_last ((table s).submatrix split split) (by rw [hd]; exact h)
  rw [hd, Matrix.adjugate_submatrix_equiv_self, Matrix.det_fin_two, corner_table s sym diag, corner_det] at j
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, split_inr.1, split_inr.2] at j
  have w := wall_symm s sym 4 3
  simp only [wall] at w ⊢
  rw [w] at j
  linear_combination 4 * j

theorem wall_perm (s : Fin 5 → Fin 5 → ℝ) (ρ : Equiv.Perm (Fin 5)) :
    (table fun a b => s (ρ a) (ρ b)).det = (table s).det ∧
    ∀ a b, wall (fun a b => s (ρ a) (ρ b)) a b = wall s (ρ a) (ρ b) := by
  let σ : Fin 6 ≃ Fin 6 := (finSuccEquiv 5).trans ((Equiv.optionCongr ρ).trans (finSuccEquiv 5).symm)
  have s0 : σ 0 = 0 := by simp [σ]
  have s1 : ∀ a : Fin 5, σ a.succ = (ρ a).succ := fun a => by simp [σ]
  have e : (table fun a b => s (ρ a) (ρ b)) = (table s).submatrix σ σ := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [s0, s1, table]
  refine ⟨by rw [e, Matrix.det_submatrix_equiv_self], fun a b => ?_⟩
  rw [wall, e, Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply, s1, s1, wall]

/-- Sixteen times the squared area of a triangle t, summed over its corners. -/
noncomputable def area16 {W : Type*} (q : W → W → ℝ) (t : Finset W) : ℝ :=
  (∑ x ∈ t, ∑ y ∈ t, q x y / 2) ^ 2 - ∑ x ∈ t, ∑ y ∈ t, q x y ^ 2

/-- **The angle between two walls and the area of the triangle they share** are tied by the volume. -/
theorem hinge_area (s : Fin 5 → Fin 5 → ℝ) (sym : ∀ a b, s a b = s b a) (diag : ∀ a, s a a = 0)
    (h : (table s).det ≠ 0) (a b : Fin 5) (hab : a ≠ b) :
    4 * (wall s a a * wall s b b - wall s a b ^ 2) = -(table s).det * area16 s (Finset.univ \ {a, b}) := by
  obtain ⟨ρ, rfl, rfl⟩ : ∃ ρ : Equiv.Perm (Fin 5), ρ 3 = a ∧ ρ 4 = b := by
    revert a b; decide +kernel
  obtain ⟨hd, hw⟩ := wall_perm s ρ
  have := area_last (fun a b => s (ρ a) (ρ b)) (fun _ _ => sym _ _) (fun _ => diag _) (by rw [hd]; exact h)
  rw [hw, hw, hw, hd] at this
  rw [this]
  have t : (Finset.univ \ {ρ 3, ρ 4} : Finset (Fin 5)) = ({0, 1, 2} : Finset (Fin 5)).map ρ.toEmbedding := by
    ext x; obtain ⟨y, rfl⟩ := ρ.surjective x
    fin_cases y <;> simp
  have n : ∀ f : Fin 5 → ℝ, ∑ x ∈ (Finset.univ \ {ρ 3, ρ 4} : Finset (Fin 5)), f x = f (ρ 0) + f (ρ 1) + f (ρ 2) :=
    fun f => by rw [t, Finset.sum_map]; simp [Finset.sum_insert, add_assoc]
  simp only [area16, n, heron3, diag, sym (ρ 1) (ρ 0), sym (ρ 2) (ρ 1), sym (ρ 0) (ρ 2)]
  ring

/-- Determinants change smoothly. -/
theorem det_smooth {n : Type*} [Fintype n] [DecidableEq n] (M : ℝ → Matrix n n ℝ)
    (h : ∀ i j, Differentiable ℝ fun t => M t i j) : Differentiable ℝ fun t => (M t).det := by
  simp only [Matrix.det_apply]
  refine Differentiable.fun_sum fun σ _ => Differentiable.const_smul ?_ _
  exact Differentiable.fun_finsetProd fun i _ => h _ _

theorem table_smooth (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b) (i j : Fin 6) :
    Differentiable ℝ fun t => table (s t) i j := by
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_const _
  · exact ((h a b).neg).div_const 2

theorem wall_smooth (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b) (a b : Fin 5) :
    Differentiable ℝ fun t => wall (s t) a b := by
  simp only [wall, Matrix.adjugate_apply]
  refine det_smooth _ fun i j => ?_
  by_cases e : i = b.succ
  · subst e; simp [Matrix.updateRow_self]
  · simp only [Matrix.updateRow_ne e]; exact table_smooth s h i j

/-- The squared volume of a block, times 576. -/
noncomputable def room (s : Fin 5 → Fin 5 → ℝ) : ℝ := -(table s).det

theorem room_eq (s : Fin 5 → Fin 5 → ℝ) : room s = -(table s).det := rfl

attribute [irreducible] wall room

/-- `hinge_area`, in terms of the volume. -/
theorem room_area (s : Fin 5 → Fin 5 → ℝ) (sym : ∀ a b, s a b = s b a) (diag : ∀ a, s a a = 0)
    (h : 0 < room s) (a b : Fin 5) (hab : a ≠ b) :
    4 * (wall s a a * wall s b b - wall s a b ^ 2) = room s * area16 s (Finset.univ \ {a, b}) := by
  rw [room_eq] at h ⊢
  exact hinge_area s sym diag (fun e => by rw [e] at h; simp at h) a b hab

/-- Numbers that describe a real block: volume v, and walls w that meet at real angles. -/
structure SolidWith (v : ℝ) (w : Fin 5 → Fin 5 → ℝ) : Prop where
  volume : 0 < v
  walls : ∀ a, w a a < 0
  angles : ∀ a b, a ≠ b → w a b ^ 2 < w a a * w b b

/-- A real block: it has volume, and its walls meet at real angles. -/
abbrev Solid (s : Fin 5 → Fin 5 → ℝ) : Prop := SolidWith (room s) (wall s)

/-- The angle inside a block between two of its walls. -/
noncomputable def angle (s : Fin 5 → Fin 5 → ℝ) (a b : Fin 5) : ℝ :=
  arccos (wall s a b / √(wall s a a * wall s b b))

/-- Walls of a real block meet at a real angle, never 0 or π. -/
theorem angle_bounds (s : Fin 5 → Fin 5 → ℝ) (h : Solid s) (a b : Fin 5) (hab : a ≠ b) :
    -1 < wall s a b / √(wall s a a * wall s b b) ∧ wall s a b / √(wall s a a * wall s b b) < 1 := by
  have p : 0 < wall s a a * wall s b b := mul_pos_of_neg_of_neg (h.walls a) (h.walls b)
  have r := Real.sqrt_pos.mpr p
  have l : |wall s a b| < √(wall s a a * wall s b b) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (h.angles a b hab)
  rw [abs_lt] at l
  exact ⟨by rw [lt_div_iff₀ r]; linarith, by rw [div_lt_iff₀ r]; linarith⟩

/-- Angles change smoothly with the struts. -/
theorem angle_smooth (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b)
    (sol : Solid (s 0)) (a b : Fin 5) (hab : a ≠ b) : DifferentiableAt ℝ (fun t => angle (s t) a b) 0 := by
  have p : wall (s 0) a a * wall (s 0) b b ≠ 0 := (mul_pos_of_neg_of_neg (sol.walls a) (sol.walls b)).ne'
  have r : √(wall (s 0) a a * wall (s 0) b b) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (sol.walls a) (sol.walls b))).ne'
  have b' := angle_bounds _ sol a b hab
  have d : DifferentiableAt ℝ (fun t => wall (s t) a b / √(wall (s t) a a * wall (s t) b b)) 0 :=
    (wall_smooth s h a b 0).div (((wall_smooth s h a a 0).mul (wall_smooth s h b b 0)).sqrt p) r
  exact (Real.differentiableAt_arccos.mpr ⟨b'.1.ne', b'.2.ne⟩).comp (0 : ℝ) d

/-- **Schläfli's identity for one block**, in four dimensions. -/
theorem schlafli_block (s : ℝ → Fin 5 → Fin 5 → ℝ) (h : ∀ a b, Differentiable ℝ fun t => s t a b)
    (sym : ∀ t a b, s t a b = s t b a) (sol : Solid (s 0)) :
    ∑ a, ∑ b, (if a = b then 0 else
      √(wall (s 0) a a * wall (s 0) b b - wall (s 0) a b ^ 2) * deriv (fun t => angle (s t) a b) 0) = 0 := by
  have dw := fun a b => wall_smooth s h a b
  let c : Fin 5 → Fin 5 → ℝ → ℝ := fun a b t => wall (s t) a b / √(wall (s t) a a * wall (s t) b b)
  let u : Fin 5 → ℝ → ℝ := fun a t => √(-wall (s t) a a)
  have neg : ∀ a, ∀ᶠ t in 𝓝 (0 : ℝ), wall (s t) a a < 0 := fun a =>
    (dw a a).continuous.continuousAt.eventually_lt continuousAt_const (sol.walls a)
  have pr : ∀ t a b, wall (s t) a a < 0 → wall (s t) b b < 0 →
      √(wall (s t) a a * wall (s t) b b) = u a t * u b t := fun t a b ha _ => by
    simp only [u]; rw [← Real.sqrt_mul (by linarith), neg_mul_neg]
  have dc : ∀ a b, DifferentiableAt ℝ (c a b) 0 := fun a b =>
    (dw a b 0).div (((dw a a 0).mul (dw b b 0)).sqrt (mul_pos_of_neg_of_neg (sol.walls a) (sol.walls b)).ne')
      (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (sol.walls a) (sol.walls b))).ne'
  have du : ∀ a, DifferentiableAt ℝ (u a) 0 := fun a =>
    (dw a a 0).neg.sqrt (neg_pos.mpr (sol.walls a)).ne'
  have key := closing_costs_nothing c u (fun a b => deriv (c a b) 0) (fun a => deriv (u a) 0) 0
    (fun a b => by simp only [c]; rw [wall_symm _ (sym 0) a b, mul_comm (wall (s 0) a a)])
    (fun a => by
      filter_upwards [eventually_all.mpr neg] with t ht
      have u0 : ∀ b, u b t ≠ 0 := fun b => (Real.sqrt_pos.mpr (neg_pos.mpr (ht b))).ne'
      have e : ∀ b, c a b t * u b t = (u a t)⁻¹ * wall (s t) b a := fun b => by
        simp only [c]; rw [pr t a b (ht a) (ht b), wall_symm _ (sym t) a b]
        have := u0 a; have := u0 b; field_simp
      simp only [e, ← Finset.mul_sum, walls_close, mul_zero])
    (fun a b => (dc a b).hasDerivAt) (fun a => (du a).hasDerivAt)
  rw [← neg_eq_zero]
  refine Eq.trans ?_ key
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases e : a = b
  · subst e
    have : c a a =ᶠ[𝓝 0] fun _ => -1 := by
      filter_upwards [neg a] with t ht
      simp only [c]
      rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_neg ht, div_neg, div_self ht.ne]
    simp [this.deriv_eq]
  · have bd := angle_bounds _ sol a b e
    have pa : 0 < u a 0 := Real.sqrt_pos.mpr (neg_pos.mpr (sol.walls a))
    have pb : 0 < u b 0 := Real.sqrt_pos.mpr (neg_pos.mpr (sol.walls b))
    have hd : deriv (fun t => angle (s t) a b) 0 = -(1 / √(1 - c a b 0 ^ 2)) * deriv (c a b) 0 :=
      ((Real.hasDerivAt_arccos bd.1.ne' bd.2.ne).comp (0 : ℝ) (dc a b).hasDerivAt).deriv
    have sq1 : 0 < 1 - c a b 0 ^ 2 := by nlinarith [bd.1, bd.2]
    have w : wall (s 0) a a * wall (s 0) b b - wall (s 0) a b ^ 2
        = (u a 0 * u b 0) ^ 2 * (1 - c a b 0 ^ 2) := by
      have q : (u a 0 * u b 0) ^ 2 = wall (s 0) a a * wall (s 0) b b := by
        rw [← pr 0 a b (sol.walls a) (sol.walls b),
          Real.sq_sqrt (mul_pos_of_neg_of_neg (sol.walls a) (sol.walls b)).le]
      have v : wall (s 0) a b = c a b 0 * (u a 0 * u b 0) := by
        simp only [c]; rw [pr 0 a b (sol.walls a) (sol.walls b)]; field_simp
      rw [v, ← q]; ring
    have r := (Real.sqrt_pos.mpr sq1).ne'
    rw [ite_eq_right e, hd, w, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos pa pb).le]
    field_simp

/-- Blocks with equal struts are solid. -/
theorem equal_struts_solid : Solid fun a b => if a = b then 0 else 1 := by
  set s : Fin 5 → Fin 5 → ℝ := fun a b => if a = b then 0 else 1 with hs
  let Q : Matrix (Fin 6) (Fin 6) ℚ := !![0, 1, 1, 1, 1, 1; 1, 0, -1/2, -1/2, -1/2, -1/2;
    1, -1/2, 0, -1/2, -1/2, -1/2; 1, -1/2, -1/2, 0, -1/2, -1/2; 1, -1/2, -1/2, -1/2, 0, -1/2;
    1, -1/2, -1/2, -1/2, -1/2, 0]
  let P : Matrix (Fin 6) (Fin 6) ℚ := !![-1/8, -1/16, -1/16, -1/16, -1/16, -1/16;
    -1/16, -1/2, 1/8, 1/8, 1/8, 1/8; -1/16, 1/8, -1/2, 1/8, 1/8, 1/8; -1/16, 1/8, 1/8, -1/2, 1/8, 1/8;
    -1/16, 1/8, 1/8, 1/8, -1/2, 1/8; -1/16, 1/8, 1/8, 1/8, 1/8, -1/2]
  have hQ : table s = Q.map (Rat.castHom ℝ) := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [table, Q]
    · show (1 : ℝ) = ((Q 0 b.succ : ℚ) : ℝ)
      fin_cases b <;> simp [Q]
    · show (1 : ℝ) = ((Q a.succ 0 : ℚ) : ℝ)
      fin_cases a <;> simp [Q]
    · show -s a b / 2 = ((Q a.succ b.succ : ℚ) : ℝ)
      fin_cases a <;> fin_cases b <;> simp [Q, hs]
  have dQ : Q.det = -5 / 16 := by decide +kernel
  have mQ : Q * P = (-5 / 16 : ℚ) • 1 := by decide +kernel
  have aQ : Q.adjugate = P := by
    have h1 : Q.adjugate * (Q * P) = (-5 / 16 : ℚ) • P := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, dQ, Matrix.smul_mul, one_mul]
    rw [mQ, Matrix.mul_smul, mul_one] at h1
    exact smul_right_injective _ (by norm_num : (-5 / 16 : ℚ) ≠ 0) h1
  have w : ∀ a b, wall s a b = ((P a.succ b.succ : ℚ) : ℝ) := fun a b => by
    rw [wall, hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, aQ]; rfl
  refine ⟨?_, fun a => ?_, fun a b hab => ?_⟩
  · rw [room_eq, hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, dQ]; simp; norm_num
  · rw [w]; fin_cases a <;> simp [P] <;> norm_num
  · rw [w, w, w]; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (simp [P]; norm_num)
end Block
/-! ### Full gravity on a truss -/
section Truss
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- Squared distance between two nodes of a block. -/
noncomputable def sq (ℓ : Sym2 V → ℝ) (x y : V) : ℝ := if x = y then 0 else ℓ s(x, y) ^ 2

theorem sq_symm (ℓ : Sym2 V → ℝ) (x y : V) : sq ℓ x y = sq ℓ y x := by
  simp only [sq, eq_comm (a := x), Sym2.eq_swap (a := x)]

/-- The triangle of a block that two of its walls share. -/
def tri (B : C → Fin 5 ↪ V) (c : C) (a b : Fin 5) : Finset V := (Finset.univ \ {a, b}).map (B c)

/-- The hinges of a truss: every triangle shared by two walls of a block. -/
abbrev Hinge (B : C → Fin 5 ↪ V) := {t : Finset V // ∃ c a b, a ≠ b ∧ tri B c a b = t}

/-- One block's table of squared lengths. -/
noncomputable def block (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (a b : Fin 5) : ℝ := sq ℓ (B c a) (B c b)

/-- Area of a triangle from its struts (Heron). -/
noncomputable def hingeArea (ℓ : Sym2 V → ℝ) (t : Finset V) : ℝ := √(area16 (sq ℓ) t) / 4

/-- What is missing from a full turn around a hinge. -/
noncomputable def missing (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (t : Finset V) : ℝ :=
  2 * π - (∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = t then angle (block B ℓ c) a b else 0) / 2

/-- Strut lengths that build real blocks. -/
def Real4 (B : C → Fin 5 ↪ V) : Set (Sym2 V → ℝ) := {ℓ | (∀ e, 0 < ℓ e) ∧ ∀ c, Solid (block B ℓ c)}

theorem block_symm (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (a b : Fin 5) :
    block B ℓ c a b = block B ℓ c b a := sq_symm _ _ _

theorem block_diag (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (a : Fin 5) : block B ℓ c a a = 0 := by
  simp [block, sq]

/-- Hinge areas are Heron's formula (§18). -/
theorem heron_agrees (ℓ : Sym2 V → ℝ) (x y z : V) (h1 : x ≠ y) (h2 : y ≠ z) (h3 : z ≠ x) :
    hingeArea ℓ {x, y, z} = heronArea ![ℓ s(x, y), ℓ s(y, z), ℓ s(z, x)] := by
  have n : ∀ f : V → ℝ, ∑ v ∈ ({x, y, z} : Finset V), f v = f x + f y + f z := fun f => by
    rw [Finset.sum_insert (by simp [h1, h3.symm]), Finset.sum_insert (by simp [h2]), Finset.sum_singleton,
      add_assoc]
  rw [hingeArea, heronArea]
  congr 2
  simp only [area16, n, sq_symm ℓ y x, sq_symm ℓ z y, sq_symm ℓ x z]
  simp [sq, h1, h2, h3, heronSq]
  ring

theorem tri_area (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (a b : Fin 5) :
    area16 (sq ℓ) (tri B c a b) = area16 (block B ℓ c) (Finset.univ \ {a, b}) := by
  simp only [area16, tri, Finset.sum_map, block]

/-- Every triangle of a real block has an area. -/
theorem tri_area_pos (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (h : Solid (block B ℓ c)) (a b : Fin 5)
    (hab : a ≠ b) : 0 < area16 (sq ℓ) (tri B c a b) := by
  have d0 := h.volume
  have e := room_area (block B ℓ c) (block_symm B ℓ c) (block_diag B ℓ c) d0 a b hab
  rw [tri_area]
  have p := h.angles a b hab
  by_contra q
  nlinarith [d0]

theorem tri_hingeArea (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (c : C) (h : Solid (block B ℓ c)) (a b : Fin 5)
    (hab : a ≠ b) : hingeArea ℓ (tri B c a b) = (2 * √(room (block B ℓ c)))⁻¹ *
      √(wall (block B ℓ c) a a * wall (block B ℓ c) b b - wall (block B ℓ c) a b ^ 2) := by
  have d0 := h.volume
  have e := room_area (block B ℓ c) (block_symm B ℓ c) (block_diag B ℓ c) d0 a b hab
  have d := d0
  rw [← tri_area] at e
  have f : wall (block B ℓ c) a a * wall (block B ℓ c) b b - wall (block B ℓ c) a b ^ 2
      = room (block B ℓ c) * (area16 (sq ℓ) (tri B c a b) / 2 ^ 2) := by linarith
  rw [f, Real.sqrt_mul d.le, Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num), hingeArea]
  have := (Real.sqrt_pos.mpr d).ne'
  field_simp; norm_num

theorem sq_smooth (ℓ : Sym2 V → ℝ) (k : Sym2 V) (x y : V) :
    Differentiable ℝ fun t : ℝ => sq (Function.update ℓ k (ℓ k + t)) x y := by
  by_cases h : x = y
  · simp [sq, h]
  · simp only [sq, h, ite_false]
    by_cases e : s(x, y) = k
    · subst e; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne e]; fun_prop

/-- Small changes of the struts keep blocks real. -/
theorem real4_open (B : C → Fin 5 ↪ V) : IsOpen (Real4 B) := by
  have cs : ∀ c a b, Continuous fun ℓ : Sym2 V → ℝ => block B ℓ c a b := fun c a b => by
    by_cases h : B c a = B c b
    · simp only [block, sq, h, ite_true]; exact continuous_const
    · simp only [block, sq, h, ite_false]; fun_prop
  have ct : ∀ c, Continuous fun ℓ : Sym2 V → ℝ => table (block B ℓ c) := fun c => by
    refine continuous_matrix fun i j => ?_
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact (cs c a b).neg.div_const 2
  have cw : ∀ c a b, Continuous fun ℓ : Sym2 V → ℝ => wall (block B ℓ c) a b := fun c a b => by
    simp only [wall]; exact (ct c).matrix_adjugate.matrix_elem _ _
  have cr : ∀ c, Continuous fun ℓ : Sym2 V → ℝ => room (block B ℓ c) := fun c => by
    simp only [room_eq]; exact (ct c).matrix_det.neg
  have e : Real4 B = (⋂ e, {ℓ | 0 < ℓ e}) ∩ ⋂ c, ({ℓ | 0 < room (block B ℓ c)} ∩
      ((⋂ a, {ℓ | wall (block B ℓ c) a a < 0}) ∩ ⋂ a, ⋂ b, ⋂ _ : a ≠ b,
        {ℓ | wall (block B ℓ c) a b ^ 2 < wall (block B ℓ c) a a * wall (block B ℓ c) b b})) := by
    ext ℓ
    simp only [Real4, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact and_congr_right fun _ => forall_congr' fun c => ⟨fun h => ⟨h.volume, h.walls, h.angles⟩,
      fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  refine (isOpen_iInter_of_finite fun e => isOpen_lt continuous_const (continuous_apply e)).inter
    (isOpen_iInter_of_finite fun c => (isOpen_lt continuous_const (cr c)).inter
      ((isOpen_iInter_of_finite fun a => isOpen_lt (cw c a a) continuous_const).inter
        (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
          isOpen_lt ((cw c a b).pow 2) ((cw c a a).mul (cw c b b)))))

theorem hingeArea_smooth (B : C → Fin 5 ↪ V) (h : Hinge B) (k : Sym2 V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) :
    DifferentiableAt ℝ (fun t => hingeArea (Function.update ℓ k (ℓ k + t)) h.1) 0 := by
  obtain ⟨t, c, a, b, hab, rfl⟩ := h
  have p := tri_area_pos B ℓ c (hℓ.2 c) a b hab
  have d : Differentiable ℝ fun t : ℝ => area16 (sq (Function.update ℓ k (ℓ k + t))) (tri B c a b) := by
    simp only [area16]
    exact (((Differentiable.fun_sum fun x _ => Differentiable.fun_sum fun y _ =>
      (sq_smooth ℓ k x y).div_const 2)).pow 2).sub
      (Differentiable.fun_sum fun x _ => Differentiable.fun_sum fun y _ => (sq_smooth ℓ k x y).pow 2)
  simp only [hingeArea]
  refine ((d 0).sqrt ?_).div_const 4
  simpa using p.ne'

theorem angle_moves (B : C → Fin 5 ↪ V) (k : Sym2 V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) (c : C) (a b : Fin 5)
    (hab : a ≠ b) : DifferentiableAt ℝ (fun t => angle (block B (Function.update ℓ k (ℓ k + t)) c) a b) 0 :=
  angle_smooth (fun t => block B (Function.update ℓ k (ℓ k + t)) c) (fun _ _ => sq_smooth ℓ k _ _)
    (by simpa using hℓ.2 c) a b hab

/-- How the missing angle changes with a strut. -/
theorem missing_moves (B : C → Fin 5 ↪ V) (t : Finset V) (k : Sym2 V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) :
    HasDerivAt (fun r => missing B (Function.update ℓ k (ℓ k + r)) t)
      (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = t then
        deriv (fun r => angle (block B (Function.update ℓ k (ℓ k + r)) c) a b) 0 else 0) / 2) 0 := by
  rw [neg_div]
  refine HasDerivAt.const_sub _ (HasDerivAt.div_const ?_ 2)
  refine HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  by_cases e : a ≠ b ∧ tri B c a b = t
  · simp only [ite_eq_left e]; exact (angle_moves B k ℓ hℓ c a b e.1).hasDerivAt
  · simp only [ite_eq_right e]; exact hasDerivAt_const _ _

/-- **Schläfli's identity for a whole truss.** -/
theorem schlafli_truss (B : C → Fin 5 ↪ V) (k : Sym2 V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) :
    ∑ h : Hinge B, hingeArea ℓ h.1 * (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then
        deriv (fun r => angle (block B (Function.update ℓ k (ℓ k + r)) c) a b) 0 else 0) / 2) = 0 := by
  set D : C → Fin 5 → Fin 5 → ℝ := fun c a b =>
    deriv (fun r => angle (block B (Function.update ℓ k (ℓ k + r)) c) a b) 0 with hD
  have one : ∀ c, ∑ a, ∑ b, (if a ≠ b then hingeArea ℓ (tri B c a b) * D c a b else 0) = 0 := fun c => by
    have sol := hℓ.2 c
    have z := schlafli_block (fun t => block B (Function.update ℓ k (ℓ k + t)) c)
      (fun _ _ => sq_smooth ℓ k _ _) (fun _ _ _ => block_symm _ _ _ _ _) (by simpa using sol)
    simp only [add_zero, Function.update_eq_self] at z
    refine Eq.trans ?_ ((congrArg ((2 * √(room (block B ℓ c)))⁻¹ * ·) z).trans (mul_zero _))
    show _ = _ * _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases e : a = b
    · simp [e]
    · simp only [e, ne_eq, not_false_eq_true, ite_true, ite_false]
      rw [tri_hingeArea B ℓ c sol a b e, mul_assoc]
  have pick : ∀ c a b, ∑ h : Hinge B, hingeArea ℓ h.1 * (if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0)
      = if a ≠ b then hingeArea ℓ (tri B c a b) * D c a b else 0 := fun c a b => by
    by_cases e : a = b
    · simp [e]
    · rw [Finset.sum_eq_single ⟨tri B c a b, c, a, b, e, rfl⟩]
      · simp [e]
      · intro h _ hne
        have : tri B c a b ≠ h.1 := fun q => hne (Subtype.ext q.symm)
        simp [this]
      · simp
  have sw : ∑ h : Hinge B, hingeArea ℓ h.1 * (∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (one c)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => pick c a b
  have : ∀ h : Hinge B, hingeArea ℓ h.1 * (-(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) / 2)
      = -(1 / 2) * (hingeArea ℓ h.1 * ∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then D c a b else 0) :=
    fun h => by ring
  rw [Finset.sum_congr rfl fun h _ => this h, ← Finset.mul_sum, sw, mul_zero]

/-- **Gravity on any truss of four-dimensional blocks.** Every field of `Regge4` is proved here, Schläfli's
    identity included. -/
noncomputable def trussGravity (B : C → Fin 5 ↪ V) : Regge4 (Sym2 V) (Hinge B) where
  admissible := Real4 B
  admissible_open := real4_open B
  area h ℓ := hingeArea ℓ h.1
  dArea h k ℓ := deriv (fun t => hingeArea (Function.update ℓ k (ℓ k + t)) h.1) 0
  δ h ℓ := missing B ℓ h.1
  dδ h k ℓ := -(∑ c, ∑ a, ∑ b, if a ≠ b ∧ tri B c a b = h.1 then
    deriv (fun r => angle (block B (Function.update ℓ k (ℓ k + r)) c) a b) 0 else 0) / 2
  hasDerivArea h k ℓ hℓ := (hingeArea_smooth B h k ℓ hℓ).hasDerivAt
  hasDerivδ h k ℓ hℓ := missing_moves B h.1 k ℓ hℓ
  schlafli k ℓ hℓ := schlafli_truss B k ℓ hℓ

/-- Every truss can be built: equal struts always make real blocks. -/
theorem every_truss_exists (B : C → Fin 5 ↪ V) : (fun _ => 1) ∈ (trussGravity B).admissible := by
  refine ⟨fun _ => one_pos, fun c => ?_⟩
  have : block B (fun _ => 1) c = fun a b => if a = b then 0 else 1 := by
    funext a b; simp [block, sq]
  rw [this]; exact equal_struts_solid

/-- **The full law of gravity on a truss.** The total action is stationary exactly when, for every strut, the
    missing angles weighted by how the strut changes each area equal −8πG times the push of matter. This is Regge's
    form of Einstein's equations. It is nonlinear: areas and angles both depend on all the struts. -/
theorem full_gravity (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) (G : ℝ) (hG : 0 < G)
    (Sm : (Sym2 V → ℝ) → ℝ) (T : Sym2 V → ℝ)
    (hm : ∀ k, HasDerivAt (fun t => Sm (Function.update ℓ k (ℓ k + t))) (T k) 0) :
    (∀ k, HasDerivAt (fun t => (trussGravity B).action (Function.update ℓ k (ℓ k + t)) / (8 * π * G) +
      Sm (Function.update ℓ k (ℓ k + t))) 0 0) ↔
    ∀ k, ∑ h : Hinge B, deriv (fun t => hingeArea (Function.update ℓ k (ℓ k + t)) h.1) 0 * missing B ℓ h.1
      = -(8 * π * G) * T k :=
  forall_congr' fun k => regge_einstein (trussGravity B) ℓ hℓ k G (T k) hG Sm (hm k)

/-! ### Singularities with no horizon

All the curvature of a truss sits at the tips of cones, one on each triangle, with no horizon around them. Each is a
naked singularity, and each is finite. -/

/-- Angles of a real block lie between 0 and π. -/
theorem angle_range (s : Fin 5 → Fin 5 → ℝ) (h : Solid s) (a b : Fin 5) (hab : a ≠ b) :
    0 < angle s a b ∧ angle s a b < π :=
  ⟨Real.arccos_pos.mpr (angle_bounds s h a b hab).2, by
    rw [angle, ← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos le_rfl (angle_bounds s h a b hab).1 (angle_bounds s h a b hab).2.le⟩

/-- **Every tip is finite.** The missing angle stays below a full turn, and is bounded below by the number of
    blocks. -/
theorem tip_is_finite (B : C → Fin 5 ↪ V) (ℓ : Sym2 V → ℝ) (hℓ : ℓ ∈ Real4 B) (h : Hinge B) :
    -(10 * π * Fintype.card C) ≤ missing B ℓ h.1 ∧ missing B ℓ h.1 < 2 * π := by
  have n : ∀ c a b, 0 ≤ (if a ≠ b ∧ tri B c a b = h.1 then angle (block B ℓ c) a b else 0) ∧
      (if a ≠ b ∧ tri B c a b = h.1 then angle (block B ℓ c) a b else 0) ≤ if a ≠ b then π else 0 :=
    fun c a b => by
      by_cases e : a = b
      · simp [e]
      · have r := angle_range _ (hℓ.2 c) a b e
        by_cases f : tri B c a b = h.1 <;> simp [e, f, r.1.le, r.2.le, Real.pi_pos.le]
  constructor
  · have u : ∑ c : C, ∑ a, ∑ b, (if a ≠ b ∧ tri B c a b = h.1 then angle (block B ℓ c) a b else 0)
        ≤ ∑ _c : C, ∑ a : Fin 5, ∑ b : Fin 5, if a ≠ b then π else 0 :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => (n c a b).2
    have v : ∑ a : Fin 5, ∑ b : Fin 5, (if a ≠ b then π else 0) = 20 * π := by
      simp [Fin.sum_univ_five]; ring
    rw [Finset.sum_congr rfl fun _ _ => v, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at u
    rw [missing]; nlinarith [Real.pi_pos]
  · obtain ⟨t, c, a, b, hab, rfl⟩ := h
    have p : 0 < ∑ c', ∑ a', ∑ b', (if a' ≠ b' ∧ tri B c' a' b' = tri B c a b then
        angle (block B ℓ c') a' b' else 0) := by
      refine Finset.sum_pos' (fun c' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ =>
        (n c' a' b').1) ⟨c, Finset.mem_univ _, ?_⟩
      refine Finset.sum_pos' (fun a' _ => Finset.sum_nonneg fun b' _ => (n c a' b').1) ⟨a, Finset.mem_univ _, ?_⟩
      refine Finset.sum_pos' (fun b' _ => (n c a b').1) ⟨b, Finset.mem_univ _, ?_⟩
      simp [hab, (angle_range _ (hℓ.2 c) a b hab).1]
    show missing B ℓ (tri B c a b) < 2 * π
    rw [missing]; linarith
end Truss

/-- **When a charged mass has no horizon.** In Reissner and Nordström's formula, taken from general relativity, the
    singularity is naked exactly when the charge exceeds the mass. -/
theorem naked_iff (M Q : ℝ) (hM : 0 < M) : (∀ r, 0 < r → 0 < 1 - 2 * M / r + Q ^ 2 / r ^ 2) ↔ M < |Q| := by
  have e : ∀ r : ℝ, 0 < r → 1 - 2 * M / r + Q ^ 2 / r ^ 2 = ((r - M) ^ 2 + (Q ^ 2 - M ^ 2)) / r ^ 2 := fun r hr => by
    field_simp; ring
  have s : M < |Q| ↔ M ^ 2 < Q ^ 2 := by rw [← abs_of_pos hM, sq_lt_sq, abs_abs, abs_of_pos hM]
  rw [s]
  constructor
  · intro h
    have := h M hM
    rw [e M hM, sub_self] at this
    have := (div_pos_iff_of_pos_right (by positivity)).mp this
    linarith
  · intro h r hr
    rw [e r hr]
    have : 0 < (r - M) ^ 2 + (Q ^ 2 - M ^ 2) := by nlinarith [sq_nonneg (r - M)]
    positivity

end FullGravity

end QTS

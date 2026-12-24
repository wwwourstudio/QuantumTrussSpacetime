/-
  QTS · CorrectedClaims
  Strut tension, throat stability, RG sign, Hermitian node Hamiltonian.
  Sections §21 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Quantum.QuantumStates

open Real Filter Topology

namespace QTS

variable (K : Consts)

/-! ## §21 Corrected QTS claims

The corrected form of each QTS page claim that failed: throat stability, vacuum prestress,
RG sign, the node Hamiltonian and the light-speed ceiling. -/

/-- §05: the strut indicator constraint s² − s = 0 forces s ∈ {0, 1}. -/
theorem strut_indicator (s : ℝ) : s ^ 2 - s = 0 ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h
    have : s * (s - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Saddle-node values. A = 0.6, r₀ = 1 gives k_c = 27A/(4r₀³) = 4.05 and
    r_c = 2r₀/3. -/
theorem saddle_node_values : (27 : ℝ) * 0.6 / (4 * 1 ^ 3) = 4.05 ∧ (2 : ℝ) * 1 / 3 = 2 / 3 := by
  norm_num

/-- §08: the chirp phase φ(t) = 2π(f₀t + (f₁ − f₀)t²/(2T)) has instantaneous frequency
    φ′/(2π) = f₀ + (f₁ − f₀)t/T. -/
theorem chirp_frequency (f₀ f₁ T t : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun s => 2 * π * (f₀ * s + (f₁ - f₀) * s ^ 2 / (2 * T)))
      (2 * π * (f₀ + (f₁ - f₀) * t / T)) t := by
  have h := (((hasDerivAt_id' t).const_mul f₀).add
    (((hasDerivAt_pow 2 t).const_mul (f₁ - f₀)).div_const (2 * T))).const_mul (2 * π)
  convert h using 1
  push_cast; field_simp

/-- …and it reaches f₁ exactly at t = T. -/
theorem chirp_reaches_f1 (f₀ f₁ T : ℝ) (hT : T ≠ 0) : f₀ + (f₁ - f₀) * T / T = f₁ := by
  field_simp; ring

/-- §10: positive tension rings. A clamped strut with L = 1 m, τ = 10⁶ N, μ = 10⁻² kg/m has
    fundamental f₁ = (1/2L)√(τ/μ) = 5000 Hz. -/
theorem strut_fundamental : 1 / (2 * 1) * Real.sqrt (10 ^ 6 / (1 / 100)) = (5000 : ℝ) := by
  have : (10 : ℝ) ^ 6 / (1 / 100) = 10000 ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]; norm_num

/-- Negative tension cannot ring. With τ < 0, μω² = τk² has no real ω for any k ≠ 0,
    so the f_n spectrum does not exist for negative-tension throats. -/
theorem negative_tension_no_modes (μ τ k : ℝ) (hμ : 0 < μ) (hτ : τ < 0) (hk : k ≠ 0) :
    ¬ ∃ ω : ℝ, μ * ω ^ 2 = τ * k ^ 2 := by
  rintro ⟨ω, h⟩
  have hk2 : 0 < k ^ 2 := by positivity
  nlinarith [sq_nonneg ω, mul_pos hμ hk2]

/-- Instead each mode grows exponentially, at rate s = k√(−τ/μ): μs² = −τk² > 0.
    A negative-tension throat exists only while the magnetic well (k_mag > k_c, §7) holds
    it. When the well fails, s sets the collapse time τ_collapse ~ 1/s, and the chirp comes
    from the surrounding positive-tension lattice ringing down. -/
theorem negative_tension_grows (μ τ k : ℝ) (hμ : 0 < μ) (hτ : τ < 0) :
    μ * (k * Real.sqrt (-τ / μ)) ^ 2 = -τ * k ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hμ.le)]
  field_simp

/-- Vacuum prestress (the observed "dark energy"): strut tension is negative pressure, p = −τ. Acceleration needs
    ρ + 3p < 0, which is τ > ρ/3: positive mean tension, not ⟨τ⟩ < 0. -/
theorem acceleration_needs_positive_tension (ρ τ : ℝ) :
    ρ + 3 * (-τ) < 0 ↔ ρ / 3 < τ := by
  constructor <;> intro h <;> linarith

/-- With ρ > 0, negative mean tension always decelerates the expansion. -/
theorem negative_tension_decelerates (ρ τ : ℝ) (hρ : 0 < ρ) (hτ : τ < 0) :
    0 < ρ + 3 * (-τ) := by linarith

/-- RG sign: with μ dΔ/dμ = −bΔ (b > 0), Δ = Δ₀e^{−bt} blows up as μ → 0, so anisotropy
    would be relevant, contradicting GRB and GW170817 bounds. The correct law is
    μ dΔ/dμ = +bΔ (`rg_irrelevant`). -/
theorem rg_wrong_sign_grows (Δ₀ b : ℝ) (hΔ : 0 < Δ₀) (hb : 0 < b) :
    Tendsto (fun t => Δ₀ * Real.exp (-b * t)) atBot atTop := by
  have h1 : Tendsto (fun t : ℝ => -b * t) atBot atTop :=
    tendsto_id.const_mul_atBot_of_neg (by linarith)
  exact (Real.tendsto_exp_atTop.comp h1).const_mul_atTop hΔ

/-- Node Hamiltonian: κ(Û − 1) is not Hermitian (take Û = i), so it is not an energy.
    The correct plaquette term is −κ(Ŵ_p + Ŵ_p† − 2) (`ks_operator_hermitian`, §20). -/
theorem naive_hamiltonian_not_hermitian :
    ¬ ((Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) - 1).IsHermitian := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.conjTranspose_apply] at h00
  have := congrArg Complex.im h00
  simp at this
  norm_num at this

/-- Strut tension is negative energy exactly when T > μc². A strut has energy density μc²
    and axial stress −T. An observer moving along it at speed βc measures energy density
    γ²(μc² − β²T). Some subluminal observer sees it negative iff T > μc². This is the
    null-energy violation a traversable throat needs. -/
theorem strut_negative_energy_iff (μ T c : ℝ) (hμ : 0 < μ) (hc : 0 < c) :
    (∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ μ * c ^ 2 - s * T < 0) ↔ μ * c ^ 2 < T := by
  have hm : 0 < μ * c ^ 2 := by positivity
  constructor
  · rintro ⟨s, hs0, hs1, h⟩
    by_contra hT
    push Not at hT
    rcases le_or_gt 0 T with hT0 | hT0
    · nlinarith [mul_le_mul_of_nonneg_right hs1.le hT0]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0 hT0.le]
  · intro hT
    have hTpos : 0 < T := by linarith
    refine ⟨(μ * c ^ 2 + T) / (2 * T), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · have : (μ * c ^ 2 + T) / (2 * T) * T = (μ * c ^ 2 + T) / 2 := by field_simp
      rw [this]; linarith

/-- Tension-dominated struts and vacuum prestress are the same condition. A network of 1D struts (length n
    per volume, mass per length μ, tension T) has ρ = nμc² and isotropic pressure p = −nT/3.
    It accelerates expansion iff T > μc², exactly when each strut carries negative energy
    (`strut_negative_energy_iff`). The cost: free transverse waves on such a strut would
    travel at √(T/μ) > c, so its transverse modes must be frozen (held by the k_mag well),
    and Ford–Roman (§6) limits how much negative energy can persist on cosmic timescales. -/
theorem strut_network_acceleration (n μ T c : ℝ) (hn : 0 < n) (hμ : 0 < μ) :
    n * μ * c ^ 2 + 3 * (-(n * T / 3)) < 0 ↔ c ^ 2 < T / μ := by
  rw [lt_div_iff₀ hμ]
  constructor <;> intro h <;> nlinarith

end QTS

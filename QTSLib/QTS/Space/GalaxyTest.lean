/-
  QTS · GalaxyTest
  What galaxy rotation says about strut entanglement and strut response.
  Sections §49 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Space.Escape

open Real Filter Topology

namespace QTS

/-! ## §49 Galaxies as a test of the truss

Two facts are measured in galaxies: outer rotation curves are flat, and M ∝ v^β with β close to 4
(the baryonic Tully–Fisher relation; Lelli et al. 2019 find β = 3.85 ± 0.09). Without unseen
mass, a truss would have to produce both from its struts.

**No-go.** If each strut's pull is proportional to its potential difference and the struts are
the same for every galaxy, then v² ∝ M at a given radius, i.e. β = 2
(`linear_truss_not_tully_fisher`). Making curves flat through w ∝ r (§46) does not help.

**Slope–entropy relation.** Let cut weight grow as S = C·r^d and let struts respond as a power,
flux = S·g^p. Then curves are flat iff p = d (`flat_iff_response_eq_dimension`), and then
M = C·v^(2d) (`tully_fisher_slope`): the Tully–Fisher slope is twice the exponent with which
entanglement grows, β = 2d. The measured slope gives d = 1.93 ± 0.05, near the area law d = 2 and
far from d = 1. So if QTS is to explain galaxies without unseen mass, cuts must keep the area law
and it is the strut response that must change, to flux ∝ g² at weak field.

With d = p = 2 this is the deep limit of Milgrom's MOND (1983), and `softField` is MOND's "simple"
interpolating function. MOND has its own known problems (galaxy clusters, cosmology), the law is
an input here (§56 tests one origin for it, which fails), `softField` conflicts with solar-system
tracking (§56), and ordinary struts plus unseen mass remain possible. Generalized deep-MOND laws
with an adjustable slope are already in the literature: a 2026 paper (doi
10.3389/fspas.2026.1890948, seen only in a search summary) gives slope 2(1 + p) for its own
parameter p. What is specific here is reading d as the growth exponent of the cut weight. -/

/-- With linear struts, v² at a given shell is a constant of the truss times the mass inside. -/
theorem ShellTruss.speedSq_linear (T : ShellTruss) (n : ℕ) :
    T.orbitalSpeedSq n = 4 * π * T.G * T.r n / (T.w n * T.a) * T.enclosed n := by
  unfold ShellTruss.orbitalSpeedSq; rw [T.field_eq]; ring

/-- No-go: two different masses in the same linear truss cannot both obey v⁴ = K·M. -/
theorem linear_truss_not_tully_fisher (T₁ T₂ : ShellTruss) (n : ℕ) (K : ℝ) (hK : 0 < K)
    (hG : T₁.G = T₂.G) (ha : T₁.a = T₂.a) (hr : T₁.r n = T₂.r n) (hw : T₁.w n = T₂.w n)
    (h₁ : 0 < T₁.enclosed n) (h₂ : 0 < T₂.enclosed n) (hne : T₁.enclosed n ≠ T₂.enclosed n) :
    ¬ (T₁.orbitalSpeedSq n ^ 2 = K * T₁.enclosed n ∧
       T₂.orbitalSpeedSq n ^ 2 = K * T₂.enclosed n) := by
  rintro ⟨e1, e2⟩
  rw [T₁.speedSq_linear, hG, ha, hr, hw] at e1
  rw [T₂.speedSq_linear] at e2
  set c := 4 * π * T₂.G * T₂.r n / (T₂.w n * T₂.a)
  have k1 : c ^ 2 * T₁.enclosed n = K := by
    apply mul_right_cancel₀ h₁.ne'; linarith
  have k2 : c ^ 2 * T₂.enclosed n = K := by
    apply mul_right_cancel₀ h₂.ne'; linarith
  have hc : c ^ 2 ≠ 0 := by
    intro h; rw [h, zero_mul] at k1; exact hK.ne k1
  exact hne (mul_left_cancel₀ hc (k1.trans k2.symm))

/-- Field at radius r when cut weight is C·r^d and flux = (cut weight)·g^p carries mass M
    (units absorbed in C). -/
noncomputable def powerField (C d p M r : ℝ) : ℝ := (M / (C * r ^ d)) ^ (1 / p)

/-- `powerField` solves the strut law C·r^d·g^p = M. -/
theorem powerField_law (C d p M r : ℝ) (hC : 0 < C) (hM : 0 < M) (hr : 0 < r) (hp : p ≠ 0) :
    C * r ^ d * powerField C d p M r ^ p = M := by
  have hrd := Real.rpow_pos_of_pos hr d
  unfold powerField
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp, Real.rpow_one]
  field_simp

theorem powerSpeedSq_eq (C d p M r : ℝ) (hC : 0 < C) (hM : 0 < M) (hr : 0 < r) :
    r * powerField C d p M r = (M / C) ^ (1 / p) * r ^ (1 - d / p) := by
  have e : M / (C * r ^ d) = M / C * r ^ (-d) := by
    rw [Real.rpow_neg hr.le, div_mul_eq_div_div, div_eq_mul_inv (M / C)]
  unfold powerField
  rw [e, Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  have e2 : 1 - d / p = 1 + -d * (1 / p) := by ring
  rw [e2, Real.rpow_add hr, Real.rpow_one]; ring

/-- Rotation curves are flat iff the response exponent equals the entropy exponent. -/
theorem flat_iff_response_eq_dimension (C d p M : ℝ) (hC : 0 < C) (hM : 0 < M) (hp : p ≠ 0) :
    (∀ r > 0, r * powerField C d p M r = 1 * powerField C d p M 1) ↔ p = d := by
  have hk : 0 < (M / C) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  constructor
  · intro h
    have h2 := h 2 two_pos
    rw [powerSpeedSq_eq C d p M 2 hC hM two_pos, powerSpeedSq_eq C d p M 1 hC hM one_pos,
      Real.one_rpow] at h2
    have h3 : (2 : ℝ) ^ (1 - d / p) = 1 := mul_left_cancel₀ hk.ne' h2
    have h4 : (1 - d / p) * Real.log 2 = 0 := by
      rw [← Real.log_rpow two_pos, h3, Real.log_one]
    have h5 : 1 - d / p = 0 :=
      (mul_eq_zero.mp h4).resolve_right (Real.log_pos one_lt_two).ne'
    have h6 : d / p = 1 := by linarith
    exact ((div_eq_one_iff_eq hp).mp h6).symm
  · rintro rfl r hr
    rw [powerSpeedSq_eq C p p M r hC hM hr, powerSpeedSq_eq C p p M 1 hC hM one_pos,
      div_self hp, sub_self, Real.rpow_zero, Real.rpow_zero]

/-- Slope–entropy relation: when curves are flat (p = d), M = C·(v²)^d = C·v^(2d). -/
theorem tully_fisher_slope (C d M r : ℝ) (hC : 0 < C) (hM : 0 < M) (hr : 0 < r) (hd : d ≠ 0) :
    M = C * (r * powerField C d d M r) ^ d := by
  rw [powerSpeedSq_eq C d d M r hC hM hr, div_self hd, sub_self, Real.rpow_zero, mul_one,
    ← Real.rpow_mul (by positivity), one_div_mul_cancel hd, Real.rpow_one]
  field_simp

/-- The measured slope 3.85 ± 0.09 puts the entropy exponent d = β/2 between 1.88 and 1.97. -/
theorem entropy_exponent_from_slope (β d : ℝ) (hβ : β = 2 * d) (h1 : 3.85 - 0.09 ≤ β)
    (h2 : β ≤ 3.85 + 0.09) : 1.88 ≤ d ∧ d ≤ 1.97 := by
  constructor <;> norm_num at * <;> linarith

/-- Struts that are ordinary at strong field and soft below a₀: flux ∝ g²/(g + a₀). Given the
    Newtonian field gN, this is the resulting field. -/
noncomputable def softField (gN a₀ : ℝ) : ℝ := (gN + Real.sqrt (gN ^ 2 + 4 * gN * a₀)) / 2

/-- `softField` is the only positive solution of g²/(g + a₀) = gN. -/
theorem softField_iff (gN a₀ g : ℝ) (hN : 0 < gN) (ha : 0 < a₀) (hg : 0 < g) :
    g ^ 2 / (g + a₀) = gN ↔ g = softField gN a₀ := by
  have hD : 0 ≤ gN ^ 2 + 4 * gN * a₀ := by positivity
  rw [div_eq_iff (by positivity)]
  unfold softField
  constructor
  · intro h
    have h1 : (2 * g - gN) ^ 2 = gN ^ 2 + 4 * gN * a₀ := by nlinarith
    have h2 : 0 ≤ 2 * g - gN := by
      by_contra hn
      push Not at hn
      nlinarith [mul_pos hN ha, mul_pos hg hg]
    rw [← h1, Real.sqrt_sq h2]; ring
  · intro h
    have hs := Real.sq_sqrt hD
    have : Real.sqrt (gN ^ 2 + 4 * gN * a₀) = 2 * g - gN := by rw [h]; ring
    rw [this] at hs; linarith

/-- Exact rotation law for soft struts: v⁴ = GM(a₀ + v²/r). The slope-4 law v⁴ = GMa₀ holds far
    out; once this response is chosen, the correction at finite radius is fixed. -/
theorem soft_rotation_law (G M a₀ r g : ℝ) (hr : 0 < r) (ha : 0 < a₀) (hg : 0 < g)
    (law : g ^ 2 / (g + a₀) = G * M / r ^ 2) :
    (g * r) ^ 2 = G * M * (a₀ + g * r / r) := by
  rw [div_eq_div_iff (by positivity) (by positivity)] at law
  rw [mul_div_assoc, div_self hr.ne', mul_one, mul_pow, law]; ring

end QTS

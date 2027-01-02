/-
  QTS · Red and blue shift
  Motion, gravity and stretching space, from one definition of shift.
  Section §110 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Origins.HandsCancel
import QTS.Origins.HolesAndCosmos
import QTS.Origins.Time

open Real

namespace QTS

/-! ## §110 Red and blue shift

Light is a train of crests. Its shift is the time your clock shows between two crests, over the time the sender's clock
showed: `shift`, `shift_is_ratio`. Three things change it, and all three come from this one definition.

* **Motion.** Each crest has farther to go: `motion_shift`, for any direction. Away is red and closer is blue, `away_is_red`;
  sideways is red too, `sideways_is_red`. The full Doppler formula, with lamp and eye both moving in any direction: `doppler`. Only relative motion counts: `shift_hides_who_moves`.
* **Gravity.** On a truss that does not change, no beat is lost on the way, `same_beat_everywhere`. So only the clocks differ,
  and a lower clock runs slow: `climbing_is_red`. From the edge of a black hole there is no limit: `horizon_shift`.
* **Stretching.** When space grows on the way, the shift is the growth: `stretch_shift`. §17 wrote this rule down; here it
  follows from light crossing a fixed number of stretching struts.

Passed on from station to station, shifts multiply: `shifts_multiply`, `all_three`.

What is assumed. Light runs at speed one, a moving clock shows √(1 − v²) (§94), and a resting clock shows 1 + φ in weak gravity
(§86) or the time in the metric near a hole (§107). Space stretches evenly. The results for motion and stretching use smooth
space, so they leave out the tiny lag of light on a truss (§68). None of this tells QTS from Einstein's theory. -/

namespace Shifts
open Filter Topology

/-! ### One definition -/

/-- **The shift.** Light sent at time t arrives at time `arr t`. `sent` and `heard` are what the two clocks show. The shift is
    the time heard between two crests over the time sent between them: above 1 is red, below 1 is blue. -/
noncomputable def shift (sent heard arr : ℝ → ℝ) (t : ℝ) : ℝ := deriv (fun s => heard (arr s)) t / deriv sent t

theorem shift_eq {sent heard arr : ℝ → ℝ} {t p q r : ℝ} (hs : HasDerivAt sent p t) (hh : HasDerivAt heard q (arr t))
    (ha : HasDerivAt arr r t) : shift sent heard arr t = q * r / p := by
  have h : HasDerivAt (fun s => heard (arr s)) (q * r) t := hh.comp t ha
  rw [shift, h.deriv, hs.deriv]

/-- It is the ratio of the times between crests, for crests close together. -/
theorem shift_is_ratio {sent heard arr : ℝ → ℝ} {t : ℝ} (hs : DifferentiableAt ℝ sent t)
    (hh : DifferentiableAt ℝ (fun s => heard (arr s)) t) (h0 : deriv sent t ≠ 0) :
    Tendsto (fun s => (heard (arr s) - heard (arr t)) / (sent s - sent t)) (𝓝[≠] t) (𝓝 (shift sent heard arr t)) := by
  have a := hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt
  have b := hasDerivAt_iff_tendsto_slope.mp hs.hasDerivAt
  refine (a.div b h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have : s - t ≠ 0 := sub_ne_zero.mpr hs'
  simp only [Pi.div_apply, slope_def_field]
  exact div_div_div_cancel_right₀ this _ _

/-- **Shifts multiply.** Pass the light on at once from a station on the way: the whole shift is the product. So motion,
    gravity and stretching combine by multiplying. -/
theorem shifts_multiply {sent mid heard arr₁ arr₂ : ℝ → ℝ} {t p q r a b : ℝ} (hs : HasDerivAt sent p t)
    (hm : HasDerivAt mid q (arr₁ t)) (hh : HasDerivAt heard r (arr₂ (arr₁ t))) (h1 : HasDerivAt arr₁ a t)
    (h2 : HasDerivAt arr₂ b (arr₁ t)) (q0 : q ≠ 0) :
    shift sent heard (fun s => arr₂ (arr₁ s)) t = shift sent mid arr₁ t * shift mid heard arr₂ (arr₁ t) := by
  rw [shift_eq hs hm h1, shift_eq hm hh h2, shift_eq (arr := fun s => arr₂ (arr₁ s)) hs hh (h2.comp t h1)]
  by_cases p0 : p = 0
  · simp [p0]
  · field_simp

/-! ### Motion -/

section Motion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The shift from motion, in any direction.** A lamp at X + t·v sends light to someone at rest at the origin. Each crest
    has a little farther to go, and the lamp's clock runs slow. -/
theorem motion_shift (X v : E) (t : ℝ) (away : X + t • v ≠ 0) :
    shift (fun s => s * √(1 - ‖v‖ ^ 2)) id (fun s => s + ‖X + s • v‖) t
      = (1 + inner ℝ (X + t • v) v / ‖X + t • v‖) / √(1 - ‖v‖ ^ 2) := by
  have hl : HasDerivAt (fun s : ℝ => X + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add X
  have hn : HasDerivAt (fun s : ℝ => ‖X + s • v‖) (inner ℝ (X + t • v) v / ‖X + t • v‖) t := by
    have h2 := (hl.norm_sq).sqrt (by positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    convert h2 using 1
    field_simp
  have hs : HasDerivAt (fun s : ℝ => s * √(1 - ‖v‖ ^ 2)) (√(1 - ‖v‖ ^ 2)) t := by
    simpa using (hasDerivAt_id t).mul_const (√(1 - ‖v‖ ^ 2))
  have ha : HasDerivAt (fun s => s + ‖X + s • v‖) (1 + inner ℝ (X + t • v) v / ‖X + t • v‖) t := (hasDerivAt_id t).fun_add hn
  rw [shift_eq hs (hasDerivAt_id _) ha, one_mul]

/-- **Sideways motion is red too.** When the lamp passes straight across, only its slow clock is left. -/
theorem sideways_is_red (X v : E) (t : ℝ) (away : X + t • v ≠ 0) (across : inner ℝ (X + t • v) v = 0) (v0 : v ≠ 0)
    (v1 : ‖v‖ < 1) : 1 < shift (fun s => s * √(1 - ‖v‖ ^ 2)) id (fun s => s + ‖X + s • v‖) t := by
  have hv := norm_pos_iff.mpr v0
  rw [motion_shift X v t away, across, zero_div, add_zero,
    one_lt_div (Real.sqrt_pos.mpr (by nlinarith))]
  rw [Real.sqrt_lt' one_pos]; nlinarith

end Motion

section Both
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- How arrival times change when both move. Light leaves the lamp, at X + s·v, and meets the eye, at Y + r·w, at the time
    r = `arr s`. Here D is the line from the lamp to the eye along which the light ran. -/
theorem arrival_rate {X Y v w : E} {arr : ℝ → ℝ} (w1 : ‖w‖ < 1) (t : ℝ)
    (light : ∀ s, arr s - s = ‖(Y + arr s • w) - (X + s • v)‖) {D : E} (hD : D = (Y + arr t • w) - (X + t • v)) (D0 : D ≠ 0) :
    HasDerivAt arr ((1 - inner ℝ D v / ‖D‖) / (1 - inner ℝ D w / ‖D‖)) t := by
  have b : 0 < 1 - ‖w‖ := by linarith
  have dn : 0 < ‖D‖ := norm_pos_iff.mpr D0
  have le1 : inner ℝ D w / ‖D‖ ≤ ‖w‖ := by
    rw [div_le_iff₀ dn, mul_comm]; exact real_inner_le_norm D w
  have c : 0 < 1 - inner ℝ D w / ‖D‖ := by linarith
  -- arrival times cannot jump
  have lip : ∀ s, |arr s - arr t| ≤ (1 + ‖v‖) / (1 - ‖w‖) * |s - t| := by
    intro s
    have h := abs_norm_sub_norm_le ((Y + arr s • w) - (X + s • v)) ((Y + arr t • w) - (X + t • v))
    rw [← light s, ← light t, show (Y + arr s • w) - (X + s • v) - ((Y + arr t • w) - (X + t • v))
      = (arr s - arr t) • w - (s - t) • v by module] at h
    have h2 := norm_sub_le ((arr s - arr t) • w) ((s - t) • v)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have h3 : |arr s - arr t| ≤ |arr s - s - (arr t - t)| + |s - t| := by
      have := abs_add_le (arr s - s - (arr t - t)) (s - t)
      rwa [show arr s - s - (arr t - t) + (s - t) = arr s - arr t by ring] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ b]; nlinarith
  have big : (fun s => arr s - arr t) =O[𝓝 t] fun s => s - t :=
    Asymptotics.IsBigO.of_bound _ (Eventually.of_forall lip)
  have cont : Tendsto arr (𝓝 t) (𝓝 (arr t)) := by
    have z : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto (x := t) (f := fun s : ℝ => s - t)
    simpa using (big.trans_tendsto z).add_const (arr t)
  -- the distance, as a function of both times
  have dN : HasFDerivAt (fun p : ℝ × ℝ => ‖(Y + p.1 • w) - (X + p.2 • v)‖)
      ((1 / ‖D‖) • (innerSL ℝ D).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight w - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v))
      (arr t, t) := by
    have l : HasFDerivAt (fun p : ℝ × ℝ => (Y + p.1 • w) - (X + p.2 • v))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight w - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) (arr t, t) :=
      ((hasFDerivAt_fst.smul_const w).const_add Y).fun_sub ((hasFDerivAt_snd.smul_const v).const_add X)
    have q := (l.norm_sq).sqrt (by rw [← hD]; positivity)
    simp only [Real.sqrt_sq (norm_nonneg _), ← hD] at q
    convert q using 1
    ext <;> simp <;> field_simp
  have both : Tendsto (fun s => (arr s, s)) (𝓝 t) (𝓝 (arr t, t)) := cont.prodMk_nhds tendsto_id
  have pair : (fun s => ((arr s, s) : ℝ × ℝ) - (arr t, t)) =O[𝓝 t] fun s => s - t :=
    big.prod_left (Asymptotics.isBigO_refl _ _)
  have small := ((hasFDerivAt_iff_isLittleO.mp dN).comp_tendsto both).trans_isBigO pair
  rw [hasDerivAt_iff_isLittleO]
  have := small.const_mul_left (1 - inner ℝ D w / ‖D‖)⁻¹
  refine this.congr_left fun s => ?_
  simp only [Function.comp, ← light]
  simp
  have c' : ‖D‖ - inner ℝ D w ≠ 0 := by
    have := (div_lt_one dn).mp (show inner ℝ D w / ‖D‖ < 1 by linarith)
    linarith
  field_simp
  ring

/-- **The full Doppler formula.** Lamp and eye both move, at any speeds below light and in any directions. With n the
    direction in which the light runs,
    1 + z = (1 − n·v)/√(1 − v²) · √(1 − w²)/(1 − n·w). -/
theorem doppler {X Y v w : E} {arr : ℝ → ℝ} (w1 : ‖w‖ < 1) (t : ℝ)
    (light : ∀ s, arr s - s = ‖(Y + arr s • w) - (X + s • v)‖) {D : E} (hD : D = (Y + arr t • w) - (X + t • v)) (D0 : D ≠ 0) :
    shift (fun s => s * √(1 - ‖v‖ ^ 2)) (fun s => s * √(1 - ‖w‖ ^ 2)) arr t
      = (1 - inner ℝ D v / ‖D‖) / √(1 - ‖v‖ ^ 2) * (√(1 - ‖w‖ ^ 2) / (1 - inner ℝ D w / ‖D‖)) := by
  have h : ∀ u s : ℝ, HasDerivAt (fun s : ℝ => s * u) u s := fun u s => by simpa using (hasDerivAt_id s).mul_const u
  rw [shift_eq (h _ t) (h _ _) (arrival_rate w1 t light hD D0), mul_div_assoc', div_mul_div_comm, div_div,
    mul_comm (√(1 - ‖w‖ ^ 2)), mul_comm (√(1 - ‖v‖ ^ 2))]

/-- **Moving together shows no shift.** Lamp and eye with the same velocity see each other's true colours, whatever the
    speed and direction. So a shared motion through the truss leaves no trace here. -/
theorem together_no_shift {X Y v : E} {arr : ℝ → ℝ} (v1 : ‖v‖ < 1) (t : ℝ)
    (light : ∀ s, arr s - s = ‖(Y + arr s • v) - (X + s • v)‖) (D0 : (Y + arr t • v) - (X + t • v) ≠ 0) :
    shift (fun s => s * √(1 - ‖v‖ ^ 2)) (fun s => s * √(1 - ‖v‖ ^ 2)) arr t = 1 := by
  rw [doppler v1 t light rfl D0, div_mul_div_cancel₀ (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg v])).ne', div_self]
  have dn := norm_pos_iff.mpr D0
  have : inner ℝ ((Y + arr t • v) - (X + t • v)) v / ‖(Y + arr t • v) - (X + t • v)‖ ≤ ‖v‖ := by
    rw [div_le_iff₀ dn, mul_comm]; exact real_inner_le_norm _ v
  linarith

end Both

/-- The shift along the line of sight, at speed v away (v < 0: coming closer). -/
noncomputable def away (v : ℝ) : ℝ := √((1 + v) / (1 - v))

theorem away_eq {v : ℝ} (h0 : -1 < v) (h1 : v < 1) : (1 + v) / √(1 - v ^ 2) = away v := by
  have a : 0 < 1 + v := by linarith
  have b : 0 < 1 - v := by linarith
  rw [away, show 1 - v ^ 2 = (1 + v) * (1 - v) by ring, Real.sqrt_mul a.le, Real.sqrt_div a.le]
  have sa := Real.sqrt_pos.mpr a
  have sb := Real.sqrt_pos.mpr b
  rw [div_eq_div_iff (by positivity) sb.ne']
  nlinarith [Real.mul_self_sqrt a.le]

/-- The lamp moves away and the eye rests. -/
theorem lamp_moves {v : ℝ} (h0 : -1 < v) (h1 : v < 1) (t : ℝ) :
    shift (fun s => s * √(1 - v ^ 2)) id (fun s => s + v * s) t = away v := by
  have hs : HasDerivAt (fun s : ℝ => s * √(1 - v ^ 2)) (√(1 - v ^ 2)) t := by
    simpa using (hasDerivAt_id t).mul_const (√(1 - v ^ 2))
  have ha : HasDerivAt (fun s : ℝ => s + v * s) (1 + v) t := by
    simpa using (hasDerivAt_id t).fun_add ((hasDerivAt_id t).const_mul v)
  rw [shift_eq hs (hasDerivAt_id _) ha, one_mul, away_eq h0 h1]

/-- The eye moves away and the lamp rests. Light sent at s reaches the eye, at v·t, at the time t with t − s = v·t. -/
theorem eye_moves {v : ℝ} (h0 : -1 < v) (h1 : v < 1) {arr : ℝ → ℝ} (light : ∀ s, arr s - s = v * arr s) (t : ℝ) :
    shift id (fun s => s * √(1 - v ^ 2)) arr t = away v := by
  have b : 0 < 1 - v := by linarith
  have e : arr = fun s => s / (1 - v) := by
    funext s; rw [eq_div_iff b.ne']; linarith [light s]
  have hh : HasDerivAt (fun s : ℝ => s * √(1 - v ^ 2)) (√(1 - v ^ 2)) (arr t) := by
    simpa using (hasDerivAt_id (arr t)).mul_const (√(1 - v ^ 2))
  have ha : HasDerivAt arr (1 / (1 - v)) t := by rw [e]; exact (hasDerivAt_id t).div_const _
  rw [shift_eq (hasDerivAt_id t) hh ha, ← away_eq h0 h1, div_one, mul_one_div]
  have p : 0 < 1 - v ^ 2 := by nlinarith
  rw [div_eq_div_iff b.ne' (Real.sqrt_pos.mpr p).ne', Real.mul_self_sqrt p.le]; ring

/-- **Only relative motion counts.** The shift does not say who moves. So it cannot show the truss's own frame. -/
theorem shift_hides_who_moves {v : ℝ} (h0 : -1 < v) (h1 : v < 1) {arr : ℝ → ℝ}
    (light : ∀ s, arr s - s = v * arr s) (t t' : ℝ) :
    shift (fun s => s * √(1 - v ^ 2)) id (fun s => s + v * s) t = shift id (fun s => s * √(1 - v ^ 2)) arr t' := by
  rw [lamp_moves h0 h1, eye_moves h0 h1 light]

/-- **Away is red, closer is blue.** -/
theorem away_is_red {v : ℝ} (h0 : -1 < v) (h1 : v < 1) : (1 < away v ↔ 0 < v) ∧ (away v < 1 ↔ v < 0) := by
  have b : 0 < 1 - v := by linarith
  have a : 0 < 1 + v := by linarith
  constructor
  · rw [away, Real.lt_sqrt zero_le_one, one_pow, one_lt_div b]; constructor <;> intro <;> linarith
  · rw [away, Real.sqrt_lt' one_pos, one_pow, div_lt_one b]; constructor <;> intro <;> linarith

/-- Coming and going at the same speed undo each other. -/
theorem there_and_back {v : ℝ} (h0 : -1 < v) (h1 : v < 1) : away v * away (-v) = 1 := by
  have b : 0 < 1 - v := by linarith
  have a : 0 < 1 + v := by linarith
  rw [away, away, ← Real.sqrt_mul (by positivity), sub_neg_eq_add, ← sub_eq_add_neg, div_mul_div_cancel₀ b.ne', div_self a.ne',
    Real.sqrt_one]

/-- **Speeds add so that shifts multiply.** -/
theorem speeds_add {v w : ℝ} (v0 : -1 < v) (v1 : v < 1) (w0 : -1 < w) (w1 : w < 1) :
    away ((v + w) / (1 + v * w)) = away v * away w := by
  have a : 0 < 1 + v := by linarith
  have b : 0 < 1 - v := by linarith
  have c : 0 < 1 + w := by linarith
  have d : 0 < 1 - w := by linarith
  have e : 0 < 1 + v * w := by nlinarith [mul_pos a c, mul_pos b d]
  rw [away, away, away, ← Real.sqrt_mul (by positivity)]
  congr 1
  have f : 1 - (v + w) / (1 + v * w) = (1 - v) * (1 - w) / (1 + v * w) := by field_simp; ring
  have g : 1 + (v + w) / (1 + v * w) = (1 + v) * (1 + w) / (1 + v * w) := by field_simp; ring
  rw [f, g, div_div_div_cancel_right₀ e.ne', div_mul_div_comm]

/-! ### Gravity -/

/-- **On a truss that stays the same, every node keeps the beat.** Let each tick follow from the two before it by a rule that
    does not change with time. If the wave repeats after P ticks once, it does so at every node for ever. Light climbing
    out of a well gains or loses no beats; only the length of a tick differs. -/
theorem same_beat_everywhere {V A : Type*} (rule : (V → A) → (V → A) → V → A) (u : ℕ → V → A)
    (wave : ∀ n, u (n + 2) = rule (u (n + 1)) (u n)) (P : ℕ) (h0 : u P = u 0) (h1 : u (P + 1) = u 1) (n : ℕ) :
    u (n + P) = u n := by
  have key : ∀ n, u (n + P) = u n ∧ u (n + 1 + P) = u (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [zero_add, h0], by rw [zero_add, add_comm, h1]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 + P = (n + P) + 2 by ring, wave, show n + P + 1 = n + 1 + P by ring, ih.1, ih.2, ← wave]
  exact (key n).1

/-- The same for light rays in smooth space: where nothing changes with time, a ray sent later is the same ray later. -/
theorem late_copy {c x : ℝ → ℝ} (ray : ∀ t, HasDerivAt x (c (x t)) t) (d t : ℝ) :
    HasDerivAt (fun s => x (s - d)) (c (x (t - d))) t := by
  simpa using (ray (t - d)).comp_sub_const t d

/-- **The shift from gravity.** Every crest takes equally long, D, so only the clocks differ: N₁ is how fast the lamp's clock
    runs and N₂ the eye's. -/
theorem gravity_shift (N₁ N₂ D t : ℝ) :
    shift (fun s => s * N₁) (fun s => s * N₂) (fun s => s + D) t = N₂ / N₁ := by
  have h : ∀ N s : ℝ, HasDerivAt (fun s : ℝ => s * N) N s := fun N s => by simpa using (hasDerivAt_id s).mul_const N
  have ha : HasDerivAt (fun s => s + D) 1 t := (hasDerivAt_id t).add_const D
  rw [shift_eq (h N₁ t) (h N₂ _) ha, mul_one]

/-- **Climbing is red, falling is blue.** With the resting clocks of §94: light from potential φ₁ seen at φ₂. -/
theorem climbing_is_red {φ₁ φ₂ : ℝ} (h1 : -1 < φ₁) (D t : ℝ) :
    (1 < shift (restingClock φ₁) (restingClock φ₂) (fun s => s + D) t ↔ φ₁ < φ₂) ∧
      (shift (restingClock φ₁) (restingClock φ₂) (fun s => s + D) t < 1 ↔ φ₂ < φ₁) := by
  have p : 0 < 1 + φ₁ := by linarith
  have e : shift (restingClock φ₁) (restingClock φ₂) (fun s => s + D) t = (1 + φ₂) / (1 + φ₁) := gravity_shift _ _ D t
  rw [e, one_lt_div p, div_lt_one p]
  constructor <;> constructor <;> intro <;> linarith

/-- In weak gravity the shift is the difference in potential, with an error of second order. -/
theorem gravity_shift_weak {φ₁ φ₂ : ℝ} (h1 : |φ₁| ≤ 1 / 2) :
    |(1 + φ₂) / (1 + φ₁) - 1 - (φ₂ - φ₁)| ≤ 2 * |φ₁| * |φ₂ - φ₁| := by
  have p : 1 / 2 ≤ 1 + φ₁ := by linarith [(abs_le.mp h1).1]
  have q : 0 < 1 + φ₁ := by linarith
  rw [show (1 + φ₂) / (1 + φ₁) - 1 - (φ₂ - φ₁) = -(φ₁ * (φ₂ - φ₁)) / (1 + φ₁) by field_simp; ring, abs_div, abs_neg, abs_mul,
    abs_of_pos q, div_le_iff₀ q]
  nlinarith [mul_nonneg (abs_nonneg φ₁) (abs_nonneg (φ₂ - φ₁))]

/-- How fast a clock at rest runs at distance r from a hole with horizon at 2m: the square root of the
    `holeRate` in §107's metric. -/
noncomputable def holeClock (m r : ℝ) : ℝ := √(SmoothLimit.HolesAndCosmos.holeRate m 0 r)

theorem holeClock_eq (m r : ℝ) : holeClock m r = √(1 - 2 * m / r) := by
  simp [holeClock, SmoothLimit.HolesAndCosmos.holeRate]

/-- **From the edge of a black hole the redshift has no limit.** Light sent from ever closer to the horizon reaches any fixed
    eye outside ever redder. -/
theorem horizon_shift {m R : ℝ} (hm : 0 < m) (hR : 2 * m < R) (D t : ℝ) :
    Tendsto (fun r => shift (fun s => s * holeClock m r) (fun s => s * holeClock m R) (fun s => s + D) t) (𝓝[>] (2 * m))
      atTop := by
  have hR0 : 0 < R := by linarith
  have top : 0 < holeClock m R := holeClock_eq m R ▸ Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hR0]; exact hR)
  simp only [gravity_shift, div_eq_mul_inv]
  refine Tendsto.const_mul_atTop top (tendsto_inv_nhdsGT_zero.comp ?_)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have c : ContinuousAt (holeClock m) (2 * m) := by
      rw [show holeClock m = fun r => √(1 - 2 * m / r) from funext (holeClock_eq m)]
      exact (continuousAt_const.sub (continuousAt_const.div continuousAt_id (by simp; exact hm.ne'))).sqrt
    have z : holeClock m (2 * m) = 0 := by simp [holeClock_eq, div_self (show 2 * m ≠ 0 by positivity)]
    simpa only [ContinuousAt, z] using c.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 2 * m < r := hr
    exact holeClock_eq m r ▸ Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one (by linarith)]; exact hr)

/-- Up a tower of 22.5 metres light reddens by gh/c², about 2.5 parts in 10¹⁵. Pound and Rebka measured this in 1960. -/
theorem tower_shift : 2.45e-15 < 9.80665 * 22.5 / SI.c ^ 2 ∧ 9.80665 * 22.5 / SI.c ^ 2 < 2.46e-15 := by
  constructor <;> norm_num [SI]

/-! ### Stretching space -/

/-- **The shift from stretching.** Space grows as a(t) during the time S. Each crest sets out at s and runs at the speed of
    light, a·x' = 1, over the same number χ of stretching struts. Then the shift is the growth on the way:
    1 + z = a(arrival)/a(departure). Nothing is assumed about how arrival times change. -/
theorem stretch_shift {a : ℝ → ℝ} {S : Set ℝ} (So : IsOpen S) (Sc : Convex ℝ S) (ca : ContinuousOn a S) (pa : ∀ s ∈ S, 0 < a s)
    {arr : ℝ → ℝ} {χ t : ℝ} (ht : t ∈ S) (hS : ∀ s ∈ S, arr s ∈ S) (x : ℝ → ℝ → ℝ)
    (light : ∀ s ∈ S, ∀ r ∈ S, HasDerivAt (x s) (1 / a r) r) (start : ∀ s ∈ S, x s s = 0) (stop : ∀ s ∈ S, x s (arr s) = χ) :
    shift id id arr t = a (arr t) / a t := by
  set F := x t
  have dF : ∀ r ∈ S, HasDerivAt F (1 / a r) r := light t ht
  -- two rays differ by a constant
  have same : ∀ s ∈ S, F (arr s) = F s + χ := by
    intro s hs
    have k : ∀ r ∈ S, HasDerivWithinAt (fun r => F r - x s r) 0 S r := fun r hr => by
      simpa using ((dF r hr).fun_sub (light s hs r hr)).hasDerivWithinAt
    have := Sc.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun r => F r - x s r)
      (fun r hr => (k r hr).differentiableWithinAt)
      (fun r hr => by
        have := (k r hr).hasFDerivWithinAt.fderivWithin (So.uniqueDiffWithinAt hr)
        rw [this]; ext; simp) (hS s hs) hs
    simp only [start s hs, stop s hs] at this
    linarith
  have inj : Set.InjOn F S := by
    refine (strictMonoOn_of_deriv_pos Sc (fun r hr => (dF r hr).continuousAt.continuousWithinAt) ?_).injOn
    intro r hr
    have hr := interior_subset hr
    rw [(dF r hr).deriv]; exact one_div_pos.mpr (pa r hr)
  have h1 := hS t ht
  have p0 := pa _ ht
  have p1 := pa _ h1
  have st : HasStrictDerivAt F (1 / a (arr t)) (arr t) := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun r => 1 / a r) ?_ ?_
    · filter_upwards [So.mem_nhds h1] with r hr using dF r hr
    · exact continuousAt_const.div (ca.continuousAt (So.mem_nhds h1)) p1.ne'
  have n0 : 1 / a (arr t) ≠ 0 := (one_div_pos.mpr p1).ne'
  set g := st.localInverse F _ _ n0
  have dg : HasDerivAt g (1 / a (arr t))⁻¹ (F (arr t)) := (st.to_localInverse n0).hasDerivAt
  have right : ∀ᶠ y in 𝓝 (F (arr t)), F (g y) = y := (st.hasStrictFDerivAt_equiv n0).eventually_right_inverse
  have g0 : g (F (arr t)) = arr t := (st.hasStrictFDerivAt_equiv n0).localInverse_apply_image
  have inS : ∀ᶠ y in 𝓝 (F (arr t)), g y ∈ S := dg.continuousAt.eventually (by rw [g0]; exact So.mem_nhds h1)
  have go : Tendsto (fun s => F s + χ) (𝓝 t) (𝓝 (F (arr t))) := by
    rw [same t ht]; exact (dF t ht).continuousAt.tendsto.add_const χ
  have e : arr =ᶠ[𝓝 t] fun s => g (F s + χ) := by
    filter_upwards [So.mem_nhds ht, go.eventually right, go.eventually inS] with s hs h h'
    exact inj (hS s hs) h' (by rw [same s hs, h])
  have da : HasDerivAt arr ((1 / a (arr t))⁻¹ * (1 / a t)) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    refine HasDerivAt.comp t (h₂ := g) (h := fun s => F s + χ) ?_ ((dF t ht).add_const χ)
    rw [← same t ht]; exact dg
  rw [shift_eq (hasDerivAt_id t) (hasDerivAt_id _) da]
  field_simp

/-- **Growing space reddens, shrinking space turns light blue.** -/
theorem stretching_is_red {a₀ a₁ : ℝ} (h : 0 < a₀) : (1 < a₁ / a₀ ↔ a₀ < a₁) ∧ (a₁ / a₀ < 1 ↔ a₁ < a₀) :=
  ⟨one_lt_div h, div_lt_one h⟩

/-- **Light can be sent too late.** In space that grows as e^(Ht), a crest sent at s covers e^(−Hs)/H struts at most, however
    long it runs. Past that distance its redshift has no meaning: it never arrives. -/
theorem never_arrives {H : ℝ} (hH : 0 < H) {x : ℝ → ℝ} {s : ℝ}
    (light : ∀ r, HasDerivAt x (1 / Real.exp (H * r)) r) (start : x s = 0) (r : ℝ) : x r < Real.exp (-(H * s)) / H := by
  have k : ∀ r, HasDerivAt (fun r => x r + Real.exp (-(H * r)) / H) 0 r := fun r => by
    have h := (((hasDerivAt_id r).const_mul H).fun_neg.exp).div_const H
    have e : 1 / Real.exp (H * r) + Real.exp (-(H * id r)) * -(H * 1) / H = 0 := by
      rw [one_div, ← Real.exp_neg, id, mul_one, mul_neg, neg_div, mul_div_cancel_right₀ _ hH.ne', add_neg_cancel]
    exact e ▸ (light r).fun_add h
  have := is_const_of_deriv_eq_zero (fun r => (k r).differentiableAt) (fun r => (k r).deriv) r s
  simp only [start, zero_add] at this
  have : 0 < Real.exp (-(H * r)) / H := by positivity
  linarith

/-! ### All three together -/

/-- **All three at once.** A lamp moving away at v, in a well at φ, far off in growing space: each factor is above 1, and so
    is the product, which is the whole shift when the light is passed on between stations (`shifts_multiply`). -/
theorem all_three {v φ a₀ a₁ : ℝ} (v0 : 0 < v) (v1 : v < 1) (p0 : -1 < φ) (p1 : φ < 0) (h0 : 0 < a₀) (h1 : a₀ < a₁) :
    1 < away v * (1 / (1 + φ)) * (a₁ / a₀) := by
  have A := ((away_is_red (by linarith) v1).1).mpr v0
  have B : 1 < 1 / (1 + φ) := by rw [one_lt_div (by linarith)]; linarith
  have C := (one_lt_div h0).mpr h1
  exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le A B.le) C.le

end Shifts

end QTS

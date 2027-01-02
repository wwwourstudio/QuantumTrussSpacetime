/-
  QTS · Edge computing on a truss
  What devices that talk only to their neighbours can do, and how fast.
  Section §111 of the Quantum Truss Spacetime formalization.
  Every theorem is proved from its stated hypotheses; physical assumptions are listed in
  `QTS.Assumptions.Assumptions`.
-/
import QTS.Algorithms.ArrowOfTime

open Real

namespace QTS

/-! ## §111 Edge computing on a truss

Read node as device and strut as link. Each device updates itself from its neighbours only, with no server. Then a local rule
(§61) is a program, and the speed limit of the truss is a limit on computing.

* **The fewest rounds.** A device can know an answer after n rounds if and only if everything the answer depends on is within n
  links: `fewest_rounds`. No program beats this (`too_few_rounds`) and plain gossip reaches it (`gossip_reaches`).
* **Counting needs names.** Identical devices on a ring that all start alike can never tell how many they are: `cannot_count`.
* **Agreeing without a server, over links that fail.** Sharing evenly keeps the total exact, `lossy_total`, and brings every
  device to the true average, with a proved error: `lossy_agree`. A program checks an example, `brokenRing_total`.

What is assumed. Devices work in step. A link that fails does so for both sides at once. Devices do not crash or lie. Gossip
may need a lot of memory. These results are close to known ones on distributed computing (Linial, Angluin, Tsitsiklis), and
they hold for any network, whether or not space is a truss. -/

namespace EdgeComputing
open Filter Topology

/-! ### How many rounds an answer needs -/

section Rounds
variable {V I β : Type*}

/-- The answer g depends on the input at y: changing that input alone can change the answer. -/
def DependsOn (g : (V → I) → β) (y : V) : Prop := ∃ p q : V → I, (∀ z, z ≠ y → p z = q z) ∧ g p ≠ g q

/-- Device x can know the answer g after n rounds: some local program, with any memory α per device, gives it there from
    every input. `load` puts a device's own input into its memory and `read` takes the answer out. -/
def Knows.{u} {V : Type u} {I : Type u} {β : Type*} (link : V → V → Prop) (g : (V → I) → β) (n : ℕ) (x : V) : Prop :=
  ∃ (α : Type u) (load : V → I → α) (F : (V → α) → V → α) (read : α → β), IsLocal link F ∧
    ∀ p : V → I, read (F^[n] (fun y => load y (p y)) x) = g p

/-- **Too few rounds.** If device x gives the answer after n rounds, every device the answer depends on is within n links.
    This holds for any program and any amount of memory. -/
theorem too_few_rounds {α : Type*} (link : V → V → Prop) (g : (V → I) → β) (load : V → I → α) (F : (V → α) → V → α)
    (read : α → β) (hF : IsLocal link F) (n : ℕ) (x : V) (right : ∀ p : V → I, read (F^[n] (fun y => load y (p y)) x) = g p)
    (y : V) (hy : DependsOn g y) : Within link n x y := by
  obtain ⟨p, q, same, diff⟩ := hy
  by_contra far
  refine diff ?_
  rw [← right p, ← right q]
  congr 1
  refine speed_limit link F hF n _ _ x fun z hz => ?_
  have : z ≠ y := fun e => far (e ▸ hz)
  rw [same z this]

open Classical in
/-- The program that reaches the limit: every round, each device copies all that its neighbours know. -/
noncomputable def gossip (link : V → V → Prop) (know : V → V → Option I) (x y : V) : Option I :=
  if (know x y).isSome then know x y
  else if h : ∃ z, link x z ∧ (know z y).isSome then know h.choose y else none

theorem gossip_local (link : V → V → Prop) : IsLocal link (gossip (V := V) (I := I) link) := by
  classical
  intro p q x hx hl
  funext y
  have e : (∃ z, link x z ∧ (p z y).isSome) ↔ ∃ z, link x z ∧ (q z y).isSome :=
    exists_congr fun z => and_congr_right fun hz => by rw [hl z hz]
  have e' : (fun z => link x z ∧ (p z y).isSome = true) = fun z => link x z ∧ (q z y).isSome = true := by
    funext z; exact propext (and_congr_right fun hz => by rw [hl z hz])
  unfold gossip
  rw [hx]
  split_ifs with h1 h2 h3 h3
  · rfl
  · have c : h2.choose = h3.choose := by congr 1
    rw [hl _ h2.choose_spec.1, c]
  · exact absurd (e.mp h2) h3
  · exact absurd (e.mpr h3) h2
  · rfl

open Classical in
/-- **After n rounds of gossip a device knows exactly what is within n links.** -/
theorem gossip_reaches (link : V → V → Prop) (p : V → I) (n : ℕ) :
    (gossip link)^[n] (fun a b => if a = b then some (p a) else none)
      = fun x y => if Within link n x y then some (p y) else none := by
  induction n with
  | zero =>
    funext x y
    by_cases h : x = y
    · subst h; simp [Within]
    · simp [Within, h]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x y
    unfold gossip
    dsimp only
    have k : ∀ z, (if Within link n z y then some (p y) else none).isSome = true ↔ Within link n z y := fun z => by
      by_cases c : Within link n z y <;> simp [c]
    by_cases h : Within link n x y
    · rw [ite_eq_left ((k x).mpr h), ite_eq_left h, ite_eq_left h.succ]
    · rw [ite_eq_right (mt (k x).mp h)]
      by_cases h2 : ∃ z, link x z ∧ (if Within link n z y then some (p y) else none).isSome = true
      · obtain ⟨z, a, b⟩ := h2
        have h2 : ∃ z, link x z ∧ (if Within link n z y then some (p y) else none).isSome = true := ⟨z, a, b⟩
        rw [dite_eq_left h2, ite_eq_left ((k _).mp h2.choose_spec.2),
          ite_eq_left (show Within link (n + 1) x y from Or.inr ⟨z, a, (k z).mp b⟩)]
      · rw [dite_eq_right h2, ite_eq_right]
        rintro (e | ⟨z, a, b⟩)
        · exact h (e ▸ Within.self link n x)
        · exact h2 ⟨z, a, (k z).mpr b⟩

/-- **The fewest rounds, exactly.** Device x can know an answer after n rounds if and only if every device the answer
    depends on is within n links. No cleverness beats the distance, and gossip always meets it. -/
theorem fewest_rounds.{u} {V I : Type u} {β : Type*} [Finite V] [Nonempty I] (link : V → V → Prop) (g : (V → I) → β) (n : ℕ)
    (x : V) : Knows link g n x ↔ ∀ y, DependsOn g y → Within link n x y := by
  classical
  constructor
  · rintro ⟨α, load, F, read, hF, right⟩ y hy
    exact too_few_rounds link g load F read hF n x right y hy
  · intro near
    have := Fintype.ofFinite V
    let d : I := Classical.arbitrary I
    refine ⟨V → Option I, fun a i b => if a = b then some i else none, gossip link, fun k => g fun y => (k y).getD d,
      gossip_local link, fun p => ?_⟩
    simp only [gossip_reaches link p n]
    -- inputs that g does not depend on may be replaced one at a time
    have swap : ∀ s : Finset V, (∀ y ∈ s, ¬ DependsOn g y) → g (fun y => if y ∈ s then d else p y) = g p := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [← ih fun y hy => hs y (Finset.mem_insert_of_mem hy)]
        by_contra k
        refine hs a (Finset.mem_insert_self a s) ⟨_, _, fun z hz => ?_, k⟩
        simp [Finset.mem_insert, hz]
    rw [← swap (Finset.univ.filter fun y => ¬ Within link n x y)
      fun y hy h => (Finset.mem_filter.mp hy).2 (near y h)]
    congr 1
    funext y
    by_cases h : Within link n x y <;> simp [h]

/-- The total of all devices' numbers depends on every device. So no device can know it before news from the farthest one
    has arrived. -/
theorem total_needs_all [Fintype V] (y : V) : DependsOn (fun p : V → ℝ => ∑ z, p z) y := by
  classical
  refine ⟨0, Pi.single y 1, fun z hz => by simp [hz], by simp⟩

end Rounds

/-! ### Identical devices cannot count -/

/-- **Identical devices cannot count themselves.** On a ring, every device runs the same program f on its own state and its
    neighbours', and all start alike. After any number of rounds each is in a state that does not depend on the size of the
    ring. So they need names, chance or a leader. -/
theorem cannot_count {α : Type*} (f : α → α → α → α) (s : α) (N M n : ℕ) (x : ZMod N) (y : ZMod M) :
    (fun u : ZMod N → α => fun i => f (u (i - 1)) (u i) (u (i + 1)))^[n] (fun _ => s) x
      = (fun u : ZMod M → α => fun i => f (u (i - 1)) (u i) (u (i + 1)))^[n] (fun _ => s) y := by
  have k : ∀ K : ℕ, (fun u : ZMod K → α => fun i => f (u (i - 1)) (u i) (u (i + 1)))^[n] (fun _ => s)
      = fun _ => (fun a => f a a a)^[n] s := by
    intro K
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; funext i; rw [Function.iterate_succ_apply']
  rw [k, k]

/-! ### Agreeing when links fail -/

section Lossy
variable {V : Type*} [Fintype V]

/-- Devices share with their neighbours, and the links may differ from round to round: w n holds the links that work in
    round n, 0 where a link is down. -/
def lossy (w : ℕ → V → V → ℝ) (u : V → ℝ) : ℕ → V → ℝ
  | 0 => u
  | n + 1 => heat (w n) (lossy w u n)

/-- **Failing links lose nothing.** If a link fails for both sides at once, the total stays exact, whatever fails and when. -/
theorem lossy_total (w : ℕ → V → V → ℝ) (hs : ∀ n x y, w n x y = w n y x) (u : V → ℝ) (n : ℕ) :
    ∑ x, lossy w u n x = ∑ x, u x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lossy, heat_total _ (hs n), ih]

variable [DecidableEq V] in
/-- News from z at round s has reached x by round s + n, over links that worked at the time. Each step passes on at least the
    share η. -/
def Heard (w : ℕ → V → V → ℝ) (η : ℝ) (s : ℕ) (z : V) : ℕ → V → Prop
  | 0, x => x = z
  | n + 1, x => ∃ y, Heard w η s z n y ∧ η ≤ share (w (s + n)) x y

variable [DecidableEq V]

theorem heard_share {w : ℕ → V → V → ℝ} (hw : ∀ n x y, 0 ≤ w n x y) (h1 : ∀ n x, ∑ y, w n x y ≤ 1) {η : ℝ} (h0 : 0 ≤ η)
    (s : ℕ) (z : V) (f : ℕ → V → ℝ) (step : ∀ n x, f (n + 1) x = ∑ y, share (w (s + n)) x y * f n y) (pos : ∀ n x, 0 ≤ f n x)
    (n : ℕ) (x : V) (h : Heard w η s z n x) : η ^ n * f 0 z ≤ f n x := by
  induction n generalizing x with
  | zero => rw [show x = z from h]; simp
  | succ n ih =>
    obtain ⟨y, hy, le⟩ := h
    rw [step, pow_succ, mul_comm (η ^ n), mul_assoc]
    calc η * (η ^ n * f 0 z) ≤ share (w (s + n)) x y * f n y :=
          mul_le_mul le (ih y hy) (mul_nonneg (pow_nonneg h0 n) (pos 0 z)) (share_nonneg _ (hw _) (h1 _) x y)
      _ ≤ _ := Finset.single_le_sum (f := fun y => share (w (s + n)) x y * f n y)
          (fun i _ => mul_nonneg (share_nonneg _ (hw _) (h1 _) x i) (pos n i)) (Finset.mem_univ y)

theorem lossy_step (w : ℕ → V → V → ℝ) (u : V → ℝ) (n : ℕ) (x : V) :
    lossy w u (n + 1) x = ∑ y, share (w n) x y * lossy w u n y := by rw [lossy, heat_eq]

/-- **Devices agree on the average even when links keep failing.** It is enough that in every stretch of K rounds some
    device's news gets through to all the others. After j stretches every device is within (1 − η^K)^j · D of the true
    average, where D is the widest gap at the start. No server and no count of the devices are needed. -/
theorem lossy_agree [Nonempty V] (w : ℕ → V → V → ℝ) (hw : ∀ n x y, 0 ≤ w n x y) (hs : ∀ n x y, w n x y = w n y x)
    (h1 : ∀ n x, ∑ y, w n x y ≤ 1) {η : ℝ} (h0 : 0 ≤ η) (K : ℕ)
    (through : ∀ j, ∃ z, ∀ x, Heard w η (j * K) z K x) (u : V → ℝ) {D : ℝ} (gap : ∀ x y, u x - u y ≤ D) (j : ℕ) (x : V) :
    |lossy w u (j * K) x - (∑ y, u y) / Fintype.card V| ≤ (1 - η ^ K) ^ j * D := by
  have key : ∀ j, ∃ lo hi : ℝ, hi - lo ≤ (1 - η ^ K) ^ j * D ∧ ∀ x, lo ≤ lossy w u (j * K) x ∧ lossy w u (j * K) x ≤ hi := by
    intro j
    induction j with
    | zero =>
      obtain ⟨a, ha⟩ := Finite.exists_min u
      obtain ⟨b, hb⟩ := Finite.exists_max u
      exact ⟨u a, u b, by simpa using gap b a, fun x => by simpa [lossy] using ⟨ha x, hb x⟩⟩
    | succ j ih =>
      obtain ⟨lo, hi, d, r⟩ := ih
      obtain ⟨z, hz⟩ := through j
      set s := j * K
      have range : ∀ n x, lo ≤ lossy w u (s + n) x ∧ lossy w u (s + n) x ≤ hi := by
        intro n
        induction n with
        | zero => exact r
        | succ n ih => exact fun x => ⟨le_heat _ (hw _) (h1 _) _ _ (fun y => (ih y).1) x, heat_le _ (hw _) (h1 _) _ _ (fun y => (ih y).2) x⟩
      have up := fun x => heard_share hw h1 h0 s z (fun n x => lossy w u (s + n) x - lo)
        (fun n x => by
          simp only [← add_assoc, lossy_step, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, share_sum, one_mul])
        (fun n x => sub_nonneg.mpr (range n x).1) K x (hz x)
      have down := fun x => heard_share hw h1 h0 s z (fun n x => hi - lossy w u (s + n) x)
        (fun n x => by
          simp only [← add_assoc, lossy_step, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, share_sum, one_mul])
        (fun n x => sub_nonneg.mpr (range n x).2) K x (hz x)
      simp only [add_zero] at up down
      have q : 0 ≤ 1 - η ^ K := by
        have a := fun x => heard_share hw h1 h0 s z (fun _ _ => 1)
          (fun n x => by simp [share_sum]) (fun _ _ => zero_le_one) K x (hz x)
        have := a z; linarith
      refine ⟨lo + η ^ K * (lossy w u s z - lo), hi - η ^ K * (hi - lossy w u s z), ?_, fun x => ?_⟩
      · have := mul_le_mul_of_nonneg_left d q
        rw [pow_succ]; linarith
      · rw [show (j + 1) * K = s + K by simp only [s]; ring]
        exact ⟨by linarith [up x], by linarith [down x]⟩
  obtain ⟨lo, hi, d, r⟩ := key j
  have c : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have tot := lossy_total w hs u (j * K)
  have a : lo ≤ (∑ y, u y) / Fintype.card V := by
    rw [le_div_iff₀ c, ← tot, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.card_nsmul_le_sum _ _ _ fun x _ => (r x).1
  have b : (∑ y, u y) / Fintype.card V ≤ hi := by
    rw [div_le_iff₀ c, ← tot, mul_comm hi, ← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun x _ => (r x).2
  rw [abs_le]
  constructor <;> linarith [(r x).1, (r x).2]

end Lossy

/-! Programs, run in exact arithmetic each time the file is checked. -/

/-- Six devices in a ring. Each round they share a third with each neighbour, but link n mod 6 is down in round n. -/
def brokenRing (n : ℕ) (x y : Fin 6) : ℚ :=
  if (x.val + 1) % 6 = y.val then if n % 6 = x.val then 0 else 1 / 3
  else if (y.val + 1) % 6 = x.val then if n % 6 = y.val then 0 else 1 / 3 else 0

def brokenRun : ℕ → Vector ℚ 6 → Vector ℚ 6
  | 0, v => v
  | n + 1, v => let p := brokenRun n v; Vector.ofFn (heat (brokenRing n) p.get)

/-- One device starts with 6 and the rest with nothing. After 30 rounds with a broken link every time, the total is still
    exactly 6 and all are within 1/100 of the average, 1. -/
theorem brokenRing_total : (brokenRun 30 #v[6, 0, 0, 0, 0, 0]).toList.sum = 6 ∧
    ∀ q ∈ (brokenRun 30 #v[6, 0, 0, 0, 0, 0]).toList, |q - 1| < 1 / 100 := by
  decide +kernel

end EdgeComputing

end QTS

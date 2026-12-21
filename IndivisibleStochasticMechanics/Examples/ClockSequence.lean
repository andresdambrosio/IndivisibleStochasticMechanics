/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.ClockError

/-!
# One initial compression versus fresh errors in a clock record

Chapter 20. The current site and observed history are public. The initial encoder
sends a single label. Total variation is tested by all events on finite trees.
-/

@[expose] public section
namespace ISM.ClockSequence
open ClockAlphabet ClockAlphabet.Ray ClockError
noncomputable section

def point (a : Ray) : Point := (channel a, right a)

/-- The bit records whether the site stayed the same in a two-step block. -/
def turn (same : Bool) (p : Point) : Point :=
  if same then (1-p.2,p.1) else (p.2,1-p.1)

theorem turn_update (b : Bool) (a : Ray) : turn b (point a) = point (update b a) := by
  cases b <;> cases a <;> norm_num [point, update, turn, channel, right]

theorem valid (a : Ray) : square (point a) := by
  cases a <;> norm_num [point, square, channel, right]

theorem turn_valid (b : Bool) {p : Point} (h : square p) : square (turn b p) := by
  unfold square at *
  cases b <;> simp [turn] <;> grind

/-- A protocol with a marked subset of leaves. Site nodes are fair, channel
nodes retain their result, neighbor tests terminate. -/
inductive Tree
  | yes | no | rightward | leftward
  | site (stay move : Tree)
  | resolve (zero one : Tree)

def accept : Tree → Point → ℝ
  | .yes, _ => 1
  | .no, _ => 0
  | .rightward, p => p.2
  | .leftward, p => 1-p.2
  | .site s m, p => (accept s (turn true p) + accept m (turn false p))/2
  | .resolve s m, p => p.1 * accept s (point z0) + (1-p.1) * accept m (point z1)

theorem range (T : Tree) {p : Point} (h : square p) :
    0 ≤ accept T p ∧ accept T p ≤ 1 := by
  induction T generalizing p with
  | yes | no => norm_num [accept]
  | leftward | rightward => simp [accept]; unfold square at h; grind
  | site s m ih ik =>
    rw [accept]
    constructor <;> linarith [ih (turn_valid true h), ik (turn_valid false h)]
  | resolve s m ih ik =>
    rw [accept]
    have hu := ih (valid z0)
    have hv := ik (valid z1)
    have hq := sub_nonneg.mpr h.2.1
    constructor
    · exact add_nonneg (mul_nonneg h.1 hu.1) (mul_nonneg hq hv.1)
    · linarith [mul_le_mul_of_nonneg_left hu.2 h.1, mul_le_mul_of_nonneg_left hv.2 hq]

def Close (e : ℝ) (p q : Point) := |p.1-q.1| ≤ e ∧ |p.2-q.2| ≤ e

theorem isometry (b : Bool) (p q : Point) (e : ℝ) :
    Close e (turn b p) (turn b q) ↔ Close e p q := by
  cases b <;> simp [Close, turn, abs_sub_comm, and_comm]

/-- All finite record events are controlled by the two coordinate errors. -/
theorem contraction (T : Tree) {p q : Point} {e : ℝ} (h : Close e p q) :
    |accept T p - accept T q| ≤ e := by
  have he := le_trans (abs_nonneg _) h.1
  induction T generalizing p q with
  | yes | no => simpa [accept]
  | rightward => exact h.2
  | leftward => simpa [accept, abs_sub_comm] using h.2
  | site s m ih ik =>
    have hs := abs_le.mp (ih ((isometry true p q e).mpr h))
    have hm := abs_le.mp (ik ((isometry false p q e).mpr h))
    rw [accept, accept, abs_le]
    constructor <;> linarith
  | resolve s m _ _ =>
    have hs := range s (valid z0)
    have hm := range m (valid z1)
    have hv : |accept s (point z0) - accept m (point z1)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show accept (.resolve s m) p - accept (.resolve s m) q =
      (p.1-q.1)*(accept s (point z0) - accept m (point z1)) by simp only [accept]; ring,
      abs_mul]
    exact (mul_le_mul h.1 hv (abs_nonneg _) he).trans (by simp)

theorem event_iff (p q : Point) (e : ℝ) :
    (∀ T, |accept T p - accept T q| ≤ e) ↔ Close e p q := by
  constructor
  · intro h
    exact ⟨by simpa [accept] using h (.resolve .yes .no), h .rightward⟩
  · intro h T
    exact contraction T h

variable {n : ℕ}

def mean (w : Fin n → ℝ) (p : Fin n → Point) : Point :=
  (∑ i, w i * (p i).1, ∑ i, w i * (p i).2)

theorem mixed (T : Tree) (p : Fin n → Point) {w : Fin n → ℝ} (h : IsProbDist w) :
    ∑ i, w i * accept T (p i) = accept T (mean w p) := by
  have comp (f : Fin n → ℝ) : ∑ i, w i * (1-f i) = 1 - ∑ i, w i * f i := by
    simp [mul_sub, Finset.sum_sub_distrib, h.sum_eq_one]
  have tr (p : Fin n → Point) (b : Bool) :
      mean w (fun i => turn b (p i)) = turn b (mean w p) := by
    cases b <;> simp [mean, turn, comp]
  induction T generalizing p with
  | yes => simp [accept, h.sum_eq_one]
  | no => simp [accept]
  | rightward => rfl
  | leftward => exact comp (fun i => (p i).2)
  | resolve s m _ _ =>
    simp only [accept, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
      comp, mean]
  | site s m ih ik =>
    simp only [accept, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [ih (fun i => turn true (p i)), ik (fun i => turn false (p i)), tr, tr]

/-- A single choice of encoding and decoding works for every finite decision tree. -/
def Sequential (n : ℕ) (e : ℝ) : Prop :=
  ∃ (p : Fin n → Point) (w : Ray → Fin n → ℝ),
    (∀ i, square (p i)) ∧ ∀ a, IsProbDist (w a) ∧
      ∀ T, |(∑ i, w a i * accept T (p i)) - accept T (point a)| ≤ e

theorem sequential_iff (n : ℕ) (e : ℝ) : Sequential n e ↔ Achieves n e := by
  unfold Sequential Achieves
  apply exists_congr
  intro p
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply and_congr_right
  intro h
  simp only [mixed _ _ h, event_iff]
  rfl


/-- Each public block records stay/switch and optionally a channel result. -/
def post (p : Point) (b : Event) : Point :=
  match b.2 with
  | none => turn b.1 p
  | some c => if c then point z1 else point z0

def follow (p : Point) (w : List Event) := w.foldl post p

/-- Select precisely the given prefix, then test a continuation. -/
def pin : List Event → Tree → Tree
  | [], T => T
  | (s,c) :: w, T =>
    let t := pin w T
    let u := match c with
      | none => t
      | some false => Tree.resolve t .no
      | some true => Tree.resolve .no t
    if s then .site u .no else .site .no u

theorem joint (w : List Event) (T : Tree) (p : Point) :
    accept (pin w T) p = accept (pin w .yes) p * accept T (follow p w) := by
  induction w generalizing p with
  | nil => simp [pin, accept, follow]
  | cons b w ih =>
    rcases b with ⟨s, _ | (_ | _)⟩ <;> cases s <;>
      simp only [pin, Bool.false_eq_true, ite_false, ite_true, accept,
        follow, List.foldl_cons, post] <;>
      simp only [ih, follow] <;> ring

/-- Absolute sites for the physical walk, from a public stay/switch history. -/
def absolute (j : Bool) : List Event → List Event
  | [] => []
  | (s,c) :: w =>
    let i := if s then j else !j
    (i,c) :: absolute i w

theorem bridge (w : List Event) (j : Bool) (a : Ray) (T : Tree) :
    accept (pin w T) (point a) =
      run simulate (fun l => accept T (point l.2)) (j,a) (absolute j w) := by
  induction w generalizing j a with
  | nil => rfl
  | cons b w ih =>
    rcases b with ⟨s,c⟩
    simp only [absolute, run, simulate, ← ih]
    rcases c with _ | (_ | _) <;> cases s <;> cases j <;>
      simp [pin, accept, collapse, keep, turn_update] <;> simp [point] <;> ring

/-- Joint law for a channel test at the end of a specified history. -/
theorem from_packet (w : List Event) (j : Bool) (a : Ray) {k : ℤ} (hk : k ≠ 0) :
    run physical (readPacket .first) (state j a k) (absolute j w) =
      accept (pin w (.resolve .yes .no)) (point a) := by
  rw [path_law _ _ _ _ hk, bridge]
  have hf : readLabel .first =
      (fun l => accept (.resolve .yes .no) (point l.2)) := by
    funext l
    simp [readLabel, direct, accept, point]
  rw [hf]

/-- Condition only on prefixes with nonzero probability. -/
theorem conditional (w : List Event) (T : Tree) (p : Point)
    (hp : 0 < accept (pin w .yes) p) :
    accept (pin w T) p / accept (pin w .yes) p = accept T (follow p w) := by
  rw [joint]; field_simp

/-- The worst remaining discrepancy is unchanged until a channel is read,
then zero. For conditional probabilities both prefix masses must be positive. -/
theorem remaining (p q : Point) (w : List Event) {e : ℝ} (he : 0 ≤ e) :
    (∀ T, |accept T (follow p w) - accept T (follow q w)| ≤ e) ↔
      Close e p q ∨ ∃ b ∈ w, b.2 ≠ none := by
  rw [event_iff]
  induction w generalizing p q with
  | nil => simp [follow]
  | cons b w ih =>
    change Close e (follow (post p b) w) (follow (post q b) w) ↔ _
    rw [ih]
    rcases b with ⟨s, _ | c⟩
    · simp [post, isometry]
    · simp [post, Close, he]

/-- After two site inspections the channel is predictable from a basis ray.
A wrong initial channel probability e becomes exactly e probability of violating
that prediction. The second coordinate is irrelevant. -/
theorem cycle_error (a b : Bool) (z x : ℝ) :
    (turn b (turn a (z,x))).1 = if a = b then 1-z else z := by
  cases a <;> cases b <;> simp [turn]

/-- Payoff of an event on a binary record with independent error flags.
False is the expected result, true a departure. -/
def flags (e : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | k+1, f => (1-e) * flags e k (fun w => f (false :: w)) +
                e * flags e k (fun w => f (true :: w))

theorem flag_range {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1) (k : ℕ)
    (f : List Bool → ℝ) (hf : ∀ w, f w ∈ Set.Icc (0:ℝ) 1) :
    flags e k f ∈ Set.Icc (0:ℝ) 1 := by
  induction k generalizing f with
  | zero => exact hf []
  | succ k ih =>
    rw [flags]
    have h₀ := ih (fun w => f (false :: w)) (fun w => hf _)
    have h₁ := ih (fun w => f (true :: w)) (fun w => hf _)
    have hp := sub_nonneg.mpr hu
    exact ⟨add_nonneg (mul_nonneg hp h₀.1) (mul_nonneg he h₁.1),
      by linarith [mul_le_mul_of_nonneg_left h₀.2 hp, mul_le_mul_of_nonneg_left h₁.2 he]⟩

/-- A bound for every event, even with a randomized final decision. -/
theorem repeated_bound {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1) (k : ℕ)
    (f : List Bool → ℝ) (hf : ∀ w, f w ∈ Set.Icc (0:ℝ) 1) :
    |flags e k f - f (List.replicate k false)| ≤ 1-(1-e)^k := by
  induction k generalizing f with
  | zero => simp [flags]
  | succ k ih =>
    have h₀ := abs_le.mp (ih (fun w => f (false :: w)) (fun w => hf _))
    have h₁ := flag_range he hu k (fun w => f (true :: w)) (fun w => hf _)
    have hx := hf (false :: List.replicate k false)
    have hp := sub_nonneg.mpr hu
    rw [flags, List.replicate_succ, pow_succ, abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₀.1 hp,
      mul_le_mul_of_nonneg_left h₀.2 hp, mul_le_mul_of_nonneg_left h₁.1 he,
      mul_le_mul_of_nonneg_left h₁.2 he, mul_le_mul_of_nonneg_left hx.1 he,
      mul_le_mul_of_nonneg_left hx.2 he]

theorem repeated_sharp (e : ℝ) (k : ℕ) :
    flags e k (fun w => if true ∈ w then 1 else 0) = 1-(1-e)^k := by
  have one (n : ℕ) : flags e n (fun _ => 1) = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [flags, ih]; ring
  induction k with
  | zero => simp [flags]
  | succ k ih =>
    rw [flags, pow_succ]
    simp only [List.mem_cons, Bool.true_eq_false, false_or, true_or, ite_true, ih, one]
    ring

end
end ISM.ClockSequence

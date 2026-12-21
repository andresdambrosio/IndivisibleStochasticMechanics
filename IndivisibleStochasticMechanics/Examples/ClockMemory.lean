/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.WalkClock

/-!
# Independent clock records with a nondividing position cut

Barandes (arXiv:2302.10778), Yalçınkaya and Gedik (arXiv:1407.0689, table 2),
Bourgain et al. (arXiv:1302.7286). Chapter 20 compares two antipodal starts,
a two-channel position detector and a channel-resolving refinement.
-/

@[expose] public section

namespace ISM.ClockMemory
open IntegerWalk WalkClock Matrix
noncomputable section

section Instrument

variable {S A I : Type*} [Fintype I]

/-- A symbol a can arise via several unobserved branches i. Weights include both
the symbol and the branch, and next carries the conditional physical state. -/
def words (weight : S → A → I → ℝ) (next : S → A → I → S) (s : S) : List A → ℝ
  | [] => 1
  | a :: w => ∑ i, weight s a i * words weight next (next s a i) w

/-- On a closed family of preparations, a common product law is equivalent to
constant one-step output probabilities. Zero-weight branches are unrestricted. -/
theorem product_iff (p : A → ℝ) (weight : S → A → I → ℝ) (next : S → A → I → S)
    (ready : S → Prop)
    (closed : ∀ s, ready s → ∀ a i, weight s a i ≠ 0 → ready (next s a i)) :
    (∀ s, ready s → ∀ w, words weight next s w = (w.map p).prod) ↔
      ∀ s, ready s → ∀ a, ∑ i, weight s a i = p a := by
  constructor
  · intro h s hs a
    simpa [words] using h s hs [a]
  · intro h s hs w
    induction w generalizing s with
    | nil => simp [words]
    | cons a w ih =>
      rw [words, List.map_cons, List.prod_cons, ← h s hs a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : weight s a i = 0
      · rw [hi, zero_mul, zero_mul]
      · rw [ih _ (closed s hs a i hi)]

end Instrument

/-- Probability of a finite register word. A lost click still takes the hit branch. -/
def recordLaw (reset : Bool) (η : ℝ) (u : RingState 4) : List Bool → ℝ
  | [] => 1
  | b :: w =>
    let p := detector (step (step u)) 0
    let hit := recordLaw reset η (afterHit reset u) w
    if b then p * η * hit else
      (1-p) * recordLaw reset η (project 2 u) w + p * (1-η) * hit

/-- Joint law, including every ordering of hits and misses. -/
theorem independent (reset : Bool) (η : ℝ) {u : RingState 4} (hu : Ready u)
    (w : List Bool) :
    recordLaw reset η u w = (w.map fun b => if b then η/2 else 1-η/2).prod := by
  induction w generalizing u with
  | nil => simp [recordLaw]
  | cons b w ih =>
    have hh : Ready (afterHit reset u) := by
      cases reset
      · exact again hu 0 (.inl rfl)
      · exact initial
    cases b <;> simp only [List.map_cons, List.prod_cons, Bool.false_eq_true,
      ite_false, ite_true, recordLaw, (half hu).2, ih hh, ih (again hu 2 (.inr rfl))] <;> ring

/-- Antipodal preparations with the same input channel. -/
def start (j : Bool) := packet (if j then 2 else 0) 1 0

/-- Columns are the two starts, rows the four sites. -/
def freeLaw (n : ℕ) : Matrix (ZMod 4) Bool ℝ :=
  fun x j => detector (step^[n] (start j)) x

theorem cut (x : ZMod 4) (j : Bool) :
    freeLaw 2 x j = if x = 0 ∨ x = 2 then 1/2 else 0 := by
  have w : weight (step^[2] (start j)) x = if x = 0 ∨ x = 2 then 2 else 0 := by
    revert x j
    decide
  simp only [freeLaw, detector, w, total]
  have m : ∑ y, weight (start j) y = 1 := by rw [start, mass]; norm_num
  rw [m]
  split <;> norm_num

/-- Discrete Barandes factorization through the time-two position distribution. -/
def Factors (B : Matrix (ZMod 4) Bool ℝ) : Prop :=
  ∃ K ∈ colStochastic ℝ (ZMod 4), B = K * freeLaw 2

theorem equal {B : Matrix (ZMod 4) Bool ℝ} (h : Factors B) (x : ZMod 4) :
    B x false = B x true := by
  obtain ⟨K, _, rfl⟩ := h
  simp only [Matrix.mul_apply, cut]

theorem constant (p : ZMod 4 → ℝ) (hp : IsProbDist p) :
    Factors (fun x _ => p x) := by
  refine ⟨fun i _ => p i, mem_colStochastic_iff_sum.mpr
    ⟨fun i _ => hp.nonneg i, fun _ => hp.sum_eq_one⟩, ?_⟩
  ext i j
  have h := (law (start j) (by rw [start, mass]; norm_num) 2).sum_eq_one
  change ∑ x, freeLaw 2 x j = 1 at h
  change p i = ∑ x, p i * freeLaw 2 x j
  rw [← Finset.mul_sum, h, mul_one]

/-- Any two indistinguishable cut distributions force this lower bound for a
common prediction. The midpoint attains it for a binary event. -/
theorem midpoint (a b : ℝ) :
    (∀ p : ℝ, |a-b| / 2 ≤ max |a-p| |b-p|) ∧
    max |a-(a+b)/2| |b-(a+b)/2| = |a-b| / 2 := by
  constructor
  · intro p
    have h₁ := le_max_left |a-p| |b-p|
    have h₂ := le_max_right |a-p| |b-p|
    linarith [abs_sub_le a p b, abs_sub_comm p b]
  · rw [show a-(a+b)/2 = (a-b)/2 by ring, show b-(a+b)/2 = -((a-b)/2) by ring,
      abs_neg, max_self, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem free_failure : ¬ Factors (freeLaw 4) := by
  intro h
  have e := equal h 0
  have a : weight (step^[4] (start false)) 0 = 0 := by decide
  have b : weight (step^[4] (start true)) 0 = 16 := by decide
  simp only [freeLaw, detector, a, b, total] at e
  simp only [start, mass] at e
  norm_num at e

/-- Position measurement at two without active reset, followed by n free steps. -/
def coarse (n : ℕ) : Matrix (ZMod 4) Bool ℝ := fun x j =>
  (detector (step^[n] (project 0 (start j))) x +
    detector (step^[n] (project 2 (start j))) x) / 2

theorem reveal (j : Bool) : coarse 1 1 j = if j then 0 else 1 := by
  have w (i : ZMod 4) (hi : i = 0 ∨ i = 2) :
      weight (step (project i (start j))) 1 = if j then 0 else 4 := by
    rcases hi with rfl | rfl <;> cases j <;> decide
  have m (i : ZMod 4) (hi : i = 0 ∨ i = 2) :
      ∑ x, weight (project i (start j)) x = 2 := by
    rw [project, mass]
    rcases hi with rfl | rfl <;> cases j <;> decide
  simp only [coarse, Function.iterate_one, detector, double, w 0 (.inl rfl), w 2 (.inr rfl),
    m 0 (.inl rfl), m 2 (.inr rfl)]
  cases j <;> norm_num

/-- Each resolved component has unit squared amplitude out of total weight four. -/
theorem channel_weights (j : Bool) (x : ZMod 4) (hx : x = 0 ∨ x = 2) :
    let v := step^[2] (start j) x
    v.1^2 = 1 ∧ v.2^2 = 1 := by
  rcases hx with rfl | rfl <;> cases j <;> decide

/-- Equal mixture of the four resolved site-channel outcomes, propagated separately. -/
def resolved (n : ℕ) (x : ZMod 4) : ℝ :=
  (detector (step^[n] (packet 0 1 0)) x + detector (step^[n] (packet 0 0 1)) x +
   detector (step^[n] (packet 2 1 0)) x + detector (step^[n] (packet 2 0 1)) x) / 4

theorem resolved_law (n : ℕ) : IsProbDist (resolved n) := by
  have a := law (packet 0 1 0) (by rw [mass]; norm_num) n
  have b := law (packet 0 0 1) (by rw [mass]; norm_num) n
  have c := law (packet 2 1 0) (by rw [mass]; norm_num) n
  have d := law (packet 2 0 1) (by rw [mass]; norm_num) n
  constructor
  · intro i
    exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (a.nonneg i) (b.nonneg i))
      (c.nonneg i)) (d.nonneg i)) (by norm_num)
  · simp only [resolved, ← Finset.sum_div, Finset.sum_add_distrib, a.sum_eq_one,
      b.sum_eq_one, c.sum_eq_one, d.sum_eq_one]
    norm_num

/-- With probability r retain the channels coherently within the measured site. -/
def observed (r : ℝ) (n : ℕ) : Matrix (ZMod 4) Bool ℝ :=
  fun x j => r * coarse n x j + (1-r) * resolved n x

/-- The step-three witness detects any residual fraction. -/
theorem gap (r : ℝ) : observed r 1 1 false - observed r 1 1 true = r := by
  simp [observed, reveal]

/-- Best worst-case error for the binary test at site one after the cut. -/
theorem minimax {r : ℝ} (hr : 0 ≤ r) :
    IsLeast (Set.range fun p : ℝ =>
      max |observed r 1 1 false - p| |observed r 1 1 true - p|) (r/2) := by
  have h := midpoint (observed r 1 1 false) (observed r 1 1 true)
  rw [gap, abs_of_nonneg hr] at h
  refine ⟨⟨_, h.2⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact h.1 p

/-- Exactly when do all subsequent free position laws factor through step two? -/
theorem division (r : ℝ) : (∀ n : ℕ, Factors (observed r n)) ↔ r = 0 := by
  constructor
  · intro h
    rw [← gap r, equal (h 1), sub_self]
  · rintro rfl n
    have e : observed 0 n = fun x _ => resolved n x := by
      ext x j
      simp [observed]
    rw [e]
    exact constant _ (resolved_law n)

end
end ISM.ClockMemory

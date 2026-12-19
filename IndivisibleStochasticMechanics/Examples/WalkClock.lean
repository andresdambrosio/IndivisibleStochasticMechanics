/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.WalkSource

/-!
# A monitored four-site clock

Apply monitored subspace recurrence (Bourgain, Grünbaum, Velázquez and Wilkening,
arXiv:1302.7286) to the integer walk. An external step schedules a binary position
measurement. The register can lose a click after the physical reset.
-/

@[expose] public section

namespace ISM.WalkClock
open IntegerWalk WalkSource

/-- At block boundaries a packet occupies either the origin or its antipode. -/
def packet (j : ZMod 4) (a b : ℤ) : RingState 4 :=
  fun x => if x = j then (a, b) else (0, 0)

theorem free :
    weight (walk 4 4) 0 = 0 ∧ walk 4 8 = packet 0 16 0 := by
  constructor
  · decide
  · funext x
    fin_cases x <;> decide

/-- A four-step inspection moves a localized packet intact to the opposite site. -/
theorem transfer (j : ZMod 4) (a b : ℤ) :
    step^[4] (packet j a b) = packet (j + 2) (4*a) (4*b) := by
  funext x
  have sites (y : ZMod 4) : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by revert y; decide
  rcases sites j with rfl | rfl | rfl | rfl <;>
    rcases sites x with rfl | rfl | rfl | rfl <;>
    simp +decide [Function.iterate_succ_apply', step, packet] <;> ring_nf <;> simp

/-- The two physical branches at the end of a pair of steps. -/
def project (j : ZMod 4) (u : RingState 4) : RingState 4 :=
  packet j (step (step u) j).1 (step (step u) j).2

/-- Nonzero localized input to the next pair of steps. -/
def Ready (u : RingState 4) : Prop :=
  ∃ j a b, (j = 0 ∨ j = 2) ∧ 0 < a^2 + b^2 ∧ u = packet j a b

theorem initial : Ready (pulse 4) := ⟨0, 1, 0, .inl rfl, by decide, rfl⟩

theorem mass (j : ZMod 4) (a b : ℤ) :
    ∑ x, weight (packet j a b) x = a^2 + b^2 := by
  rw [Finset.sum_eq_single j]
  · simp [weight, packet]
  · intro x _ hx; simp [weight, packet, hx]
  · simp

theorem split {u : RingState 4} (h : Ready u) :
    weight (step u) 0 = 0 ∧
    ∀ j : ZMod 4, j = 0 ∨ j = 2 →
      weight (step (step u)) j = 2 * ∑ x, weight u x := by
  obtain ⟨i, a, b, hi, _, rfl⟩ := h
  constructor
  · rcases hi with rfl | rfl <;> simp +decide [weight, step, packet]
  · intro j hj
    rw [mass]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp +decide [weight, step, packet] <;> ring

theorem positive {u : RingState 4} (h : Ready u) : 0 < ∑ x, weight u x := by
  obtain ⟨i, a, b, _, hp, rfl⟩ := h
  rwa [mass]

theorem again {u : RingState 4} (h : Ready u) (j : ZMod 4) (hj : j = 0 ∨ j = 2) :
    Ready (project j u) := by
  refine ⟨j, _, _, hj, ?_, rfl⟩
  change 0 < weight (step (step u)) j
  rw [(split h).2 j hj]
  exact mul_pos (by decide) (positive h)

theorem half {u : RingState 4} (h : Ready u) :
    detector (step u) 0 = 0 ∧ detector (step (step u)) 0 = 1 / 2 := by
  have hp : (0 : ℝ) < ↑(∑ x, weight u x) := by exact_mod_cast positive h
  simp only [detector, (split h).1, (split h).2 0 (.inl rfl), double]
  push_cast at hp ⊢
  constructor
  · simp
  · field_simp

/-- Exactly timed inspections at 4 and 8 have deterministic, opposite outcomes. -/
theorem strobe :
    detector (walk 4 4) 0 = 0 ∧ detector (walk 4 8) 0 = 1 := by
  rw [detector, detector, budget, budget, free.1, free.2]
  norm_num [weight, packet]

/-- After a negative result the entire surviving packet is at the antipode. -/
theorem negative {u : RingState 4} (h : Ready u) (x : ZMod 4) :
    project 2 u x = if x = 0 then (0, 0) else step (step u) x := by
  obtain ⟨i, a, b, hi, _, rfl⟩ := h
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
  rcases hi with rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl <;>
    simp +decide [project, packet, step]

/-- Optional active reset after a click, even when the register loses it. -/
def afterHit (reset : Bool) (u : RingState 4) : RingState 4 :=
  if reset then pulse 4 else project 0 u

noncomputable section

/-- First physical click at step 2(k+1). Each failure projects before continuing. -/
def first (u : RingState 4) : ℕ → ℝ
  | 0 => detector (step (step u)) 0
  | k+1 => (1 - detector (step (step u)) 0) * first (project 2 u) k

theorem waiting {u : RingState 4} (h : Ready u) (k : ℕ) :
    first u k = (1 / 2 : ℝ) ^ (k+1) := by
  induction k generalizing u with
  | zero => simpa [first] using (half h).2
  | succ k ih =>
    rw [first, (half h).2, ih (again h 2 (.inr rfl)), pow_succ _ (k+1)]
    ring

/-- Compare a terminal test with both the first click and the unconditional monitored click. -/
theorem disturbance :
    detector (walk 4 4) 0 = 0 ∧ first (pulse 4) 1 = 1 / 4 ∧
    detector (step (step (project 0 (pulse 4)))) 0 = 1 / 2 ∧
    detector (step (step (project 2 (pulse 4)))) 0 = 1 / 2 := by
  rw [detector, free.1, waiting initial, (half (again initial 0 (.inl rfl))).2,
    (half (again initial 2 (.inr rfl))).2]
  norm_num

/-- Expected z^count after n two-step blocks. The register retains a fraction η
of clicks independently. The physical branch is unaffected by erasure. -/
def counter (reset : Bool) (η z : ℝ) (u : RingState 4) (c : ℕ) : ℕ → ℝ
  | 0 => z^c
  | n+1 =>
    let p := detector (step (step u)) 0
    (1 - p) * counter reset η z (project 2 u) c n +
      p * ((1 - η) * counter reset η z (afterHit reset u) c n +
        η * counter reset η z (afterHit reset u) (c+1) n)

/-- Binomial count law, including zero efficiency and either reset convention. -/
theorem count_law (reset : Bool) (η z : ℝ) {u : RingState 4} (h : Ready u) (c n : ℕ) :
    counter reset η z u c n = z^c * (1 - η/2 + η/2*z)^n := by
  induction n generalizing u c with
  | zero => simp [counter]
  | succ n ih =>
    have hr : Ready (afterHit reset u) := by
      cases reset
      · exact again h 0 (.inl rfl)
      · exact initial
    simp only [counter, (half h).2, ih (again h 2 (.inr rfl)), ih hr, pow_succ]
    ring

theorem silent (reset : Bool) (η : ℝ) (n : ℕ) :
    counter reset η 0 (pulse 4) 0 n = (1 - η/2)^n := by
  simp [count_law reset η 0 initial]

end
end ISM.WalkClock

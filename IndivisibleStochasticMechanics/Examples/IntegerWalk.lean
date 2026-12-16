/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Stochastic.Basic

/-!
# An integer walk and a conditional derivation of its detector weights

Use the Hadamard walk (Nayak and Vishwanath, quant-ph/0010117) on a ring,
keeping integer counts with signs. The following two-channel ansatz is a
restricted test for this project. We assume linear mixing with unit coefficients
in a fixed sign convention and a common additive weight with fixed gain.
The parallelogram equation forces the square on the integers. This does not
derive the mixing ansatz, general quantum mechanics or a law of spacetime.
-/

@[expose] public section

namespace ISM.IntegerWalk

/-- The first row and first column have sign + by convention. The fourth sign
and the channel weight are to be determined. The gain is independent of the inputs. -/
theorem rigidity (w : ℤ → ℝ) (s : ℤ) (g : ℝ)
    (h0 : w 0 = 0) (h1 : w 1 = 1) (hs : s = 1 ∨ s = -1) (hw : ∀ i, 0 ≤ w i)
    (balance : ∀ x y : ℤ, w (x+y) + w (x+s*y) = g * (w x + w y)) :
    s = -1 ∧ g = 2 ∧ ∀ z : ℤ, w z = (z : ℝ)^2 := by
  have gain : g = 2 := by
    have h := balance 1 0
    simp [h0,h1] at h
    linarith
  have sign : s = -1 := by
    rcases hs with h|h
    · have hf := balance 1 (-1)
      simp [h, h0, h1, gain] at hf
      linarith [hw (-1)]
    · exact h
  subst s
  refine ⟨rfl, gain, ?_⟩
  have even (z : ℤ) : w (-z) = w z := by
    have h := balance 0 z
    simp [gain,h0] at h
    linarith
  have hn (n : ℕ) : w n = (n : ℝ)^2 ∧ w ((n : ℤ)+1) = ((n : ℝ)+1)^2 := by
    induction n with
    | zero => simp [h0,h1]
    | succ n ih =>
      push_cast
      refine ⟨ih.2, ?_⟩
      have h := balance ((n : ℤ)+1) 1
      rw [show (n : ℤ)+1 + -1*1 = n by ring, gain, h1, ih.1, ih.2] at h
      linarith
  intro z
  rcases Int.eq_nat_or_neg z with ⟨n,rfl|rfl⟩
  · simpa using (hn n).1
  · rw [even]
    simpa using (hn n).1

variable {N : ℕ} [NeZero N]

/-- Two signed integer channels per site, with periodic boundary conditions. -/
abbrev RingState (N : ℕ) := ZMod N → ℤ × ℤ

/-- Mix locally, then transport the sum to the right and the difference to the left. -/
def step (u : RingState N) (x : ZMod N) : ℤ × ℤ :=
  ((u (x-1)).1 + (u (x-1)).2, (u (x+1)).1 - (u (x+1)).2)

/-- Integer weight of a position detector, ignoring the outgoing direction. -/
def weight (u : RingState N) (x : ZMod N) : ℤ := (u x).1^2 + (u x).2^2

theorem double (u : RingState N) :
    ∑ x, weight (step u) x = 2 * ∑ x, weight u x := by
  simp only [weight, step]
  rw [Finset.sum_add_distrib]
  erw [Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun x => ((u x).1 + (u x).2)^2),
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun x => ((u x).1 - (u x).2)^2),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem total (u : RingState N) (t : ℕ) :
    ∑ x, weight (step^[t] u) x = 2^t * ∑ x, weight u x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', double, ih, pow_succ']; ring

/-- Detector probabilities require a nonzero preparation. -/
noncomputable def detector (u : RingState N) (x : ZMod N) : ℝ :=
  (weight u x : ℝ) / (↑(∑ y, weight u y) : ℝ)

theorem law (u : RingState N) (hu : 0 < ∑ y, weight u y) (t : ℕ) :
    IsProbDist (detector (step^[t] u)) := by
  have h : (0 : ℝ) < ↑(∑ y, weight (step^[t] u) y) := by
    rw [total]
    exact_mod_cast (show (0 : ℤ) < 2^t * ∑ y, weight u y from by positivity)
  constructor
  · intro i
    apply div_nonneg _ h.le
    exact_mod_cast (show 0 ≤ weight (step^[t] u) i by unfold weight; positivity)
  · unfold detector
    rw [← Finset.sum_div, ← Int.cast_sum, div_self h.ne']

omit [NeZero N] in
/-- The dependence cone has speed at most one site per tick, including wraparound. -/
theorem cone (u v : RingState N) (x : ZMod N) (t : ℕ)
    (h : ∀ j : ℤ, |j| ≤ (t : ℤ) → u (x+j) = v (x+j)) :
    step^[t] u x = step^[t] v x := by
  induction t generalizing x with
  | zero => simpa using h 0 (by simp)
  | succ t ih =>
    have left : step^[t] u (x-1) = step^[t] v (x-1) := by
      apply ih
      intro j hj
      have e := h (j-1) (by rw [abs_le] at hj ⊢; omega)
      push_cast at e
      rwa [show x-1+(j : ZMod N) = x+(j-1) by ring]
    have right : step^[t] u (x+1) = step^[t] v (x+1) := by
      apply ih
      intro j hj
      have e := h (j+1) (by rw [abs_le] at hj ⊢; omega)
      push_cast at e
      rwa [show x+1+(j : ZMod N) = x+(j+1) by ring]
    simp only [Function.iterate_succ_apply', step, left, right]

/-- Two packets at site zero on three sites. Even their individual channel
weights agree, but one tick routes them to opposite sides with certainty. -/
theorem interference :
    let u : RingState 3 := fun x => if x = 0 then (1,1) else (0,0)
    let v : RingState 3 := fun x => if x = 0 then (1,-1) else (0,0)
    (∀ x, (u x).1^2 = (v x).1^2 ∧ (u x).2^2 = (v x).2^2) ∧
    detector u = detector v ∧
    detector (step u) 1 = 1 ∧ detector (step v) 1 = 0 ∧ detector (step v) 2 = 1 := by
  intro u v
  have eq : ∀ x, (u x).1^2 = (v x).1^2 ∧ (u x).2^2 = (v x).2^2 := by
    intro x
    by_cases hx : x = 0 <;> norm_num [u, v, hx]
  have ew : weight u = weight v := by
    funext x
    rw [weight, weight, (eq x).1, (eq x).2]
  refine ⟨eq, by funext x; simp only [detector, ew], ?_⟩
  have hu : ∑ x, weight u x = 2 := by
    rw [Finset.sum_eq_single 0]
    · norm_num [weight, u]
    · intro i _ hi; simp [weight, u, hi]
    · simp
  have h1 : weight (step u) 1 = 4 := by unfold u; decide
  have h2 : weight (step v) 1 = 0 := by unfold v; decide
  have h3 : weight (step v) 2 = 4 := by unfold v; decide
  norm_num [detector, double, h1, h2, h3, ← ew, hu]

end ISM.IntegerWalk

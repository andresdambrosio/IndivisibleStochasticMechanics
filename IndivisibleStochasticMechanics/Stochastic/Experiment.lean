/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Stochastic.Basic

/-!
# Experimental equivalence under controlled continuations

Following Littman, Sutton and Singh, *Predictive Representations of State* (2001),
compare preparations by the predictions of possible future tests. Here a test is
a finite word of deterministic controls followed by a single finite readout.
The empty word is allowed. There is no joint distribution on alternative tests.
The quotient and its universal property are elementary consequences of this choice.
-/

@[expose] public section

namespace ISM

/-- A preparation, a control alphabet and a terminal record. Each control is total.
The preparation may itself encode a history. -/
structure Experiment (S C O : Type*) [Fintype O] where
  step : S → C → S
  readout : S → O → ℝ
  law : ∀ x, IsProbDist (readout x)

namespace Experiment

variable {S C O : Type*} [Fintype O] (E : Experiment S C O)

/-- Controls in execution order. -/
def run (x : S) (w : List C) : S := w.foldl E.step x

theorem run_append (x : S) (u v : List C) :
    E.run x (u ++ v) = E.run (E.run x u) v := List.foldl_append

/-- One experiment per word, on a fresh preparation. -/
def Same (x y : S) : Prop := ∀ w, E.readout (E.run x w) = E.readout (E.run y w)

theorem same_equivalence : Equivalence E.Same where
  refl _ _ := rfl
  symm h w := (h w).symm
  trans h g w := (h w).trans (g w)

/-- Every continuation after the update was already a test before it. -/
theorem same_run {x y : S} (h : E.Same x y) (u : List C) :
    E.Same (E.run x u) (E.run y u) := by
  intro v
  simp only [← E.run_append]
  exact h (u ++ v)

/-- A stable equality of summaries that fixes the present law suffices for all tests. -/
theorem sufficient {M : Type*} (f : S → M)
    (observe : ∀ x y, f x = f y → E.readout x = E.readout y)
    (update : ∀ x y c, f x = f y → f (E.step x c) = f (E.step y c))
    {x y : S} (h : f x = f y) : E.Same x y := by
  intro w
  induction w generalizing x y with
  | nil => exact observe x y h
  | cons c w ih => exact ih (update x y c h)

/-- Preparations modulo all possible readout tests. -/
def indistinguishable : Setoid S := ⟨E.Same, E.same_equivalence⟩

/-- Each predictive state represents a class of histories. -/
def state (x : S) : Quotient E.indistinguishable := Quotient.mk _ x

/-- Both evolution and observation descend to the classes. -/
def reduced : Experiment (Quotient E.indistinguishable) C O where
  step x c := Quotient.lift (fun y => E.state (E.step y c))
    (fun _ _ h => Quotient.sound (show E.Same _ _ from E.same_run h [c])) x
  readout := Quotient.lift E.readout (fun _ _ h => h [])
  law := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact E.law x

theorem reduced_run (x : S) (w : List C) :
    E.reduced.run (E.state x) w = E.state (E.run x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => exact ih (E.step x c)

/-- Equal predictive states are exactly the pairs no continuation can distinguish. -/
theorem state_eq_iff (x y : S) : E.state x = E.state y ↔ E.Same x y :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- Any exact simulator must separate all pairs separated by the quotient. -/
theorem necessary {M : Type*} (f : S → M) (predict : M → List C → O → ℝ)
    (correct : ∀ x w, predict (f x) w = E.readout (E.run x w))
    {x y : S} (h : f x = f y) : E.state x = E.state y := by
  apply (E.state_eq_iff x y).mpr
  intro w
  rw [← correct, ← correct, h]

end Experiment
end ISM

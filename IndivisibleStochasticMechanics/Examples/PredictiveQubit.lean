/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Stochastic.Experiment

/-!
# A predictor for a qubit with one rotation axis

Stage III.0, chapter 13. A specialization of predictive states (Littman, Sutton
and Singh, 2001). Two alternative experiments store the probabilities of zero
now and after a reference quarter turn. Store them centered, in the order z,y.
The disk constraint and the control laws are model inputs. Their relationship
to the Bloch coordinates is checked separately in PredictiveComparison.
-/

@[expose] public section

namespace ISM.Predictive
noncomputable section

/-- The two centered predictions on a disk. -/
@[ext] structure Disk where
  z : ℝ
  y : ℝ
  bound : z^2 + y^2 ≤ 1

/-- Controls that do not require a particular random outcome. -/
inductive Control where
  | turn (c s : ℝ) (unit : c^2 + s^2 = 1)
  | forget
  | reset (i : Fin 2)

/-- Prepare a known configuration. -/
def basis (i : Fin 2) : Disk :=
  ⟨if i = 0 then 1 else -1, 0, by split <;> norm_num⟩

/-- A signed affine update on centered probabilities. -/
def step (x : Disk) : Control → Disk
  | .turn c s h => ⟨c*x.z + s*x.y, -s*x.z + c*x.y, by
      calc
        _ = (c^2 + s^2) * (x.z^2 + x.y^2) := by ring
        _ ≤ 1 := by rw [h, one_mul]; exact x.bound⟩
  | .forget => ⟨x.z, 0, by nlinarith [x.bound, sq_nonneg x.y]⟩
  | .reset i => basis i

/-- Binary readout in the configuration basis. -/
def read (x : Disk) (i : Fin 2) : ℝ :=
  if i = 0 then (1 + x.z)/2 else (1 - x.z)/2

/-- All words can be run without invoking a quantum representation. -/
def model : Experiment Disk Control (Fin 2) where
  step := step
  readout := read
  law x := by
    constructor
    · intro i
      unfold read
      split <;> nlinarith [x.bound, sq_nonneg x.y, sq_nonneg (x.z + 1), sq_nonneg (x.z - 1)]
    · norm_num [Fin.sum_univ_two, read]
      ring

/-- A quarter turn in the convention of the reference test. -/
def quarter : Control := .turn 0 1 (by norm_num)

/-- Read now or after one reference turn, on separate copies. -/
def tests (x : Disk) := (read x 0, read (step x quarter) 0)

theorem tests_eq (x : Disk) : tests x = ((1+x.z)/2, (1+x.y)/2) := by
  simp [tests, read, step, quarter]

/-- Initialization from admissible calibration probabilities alone. -/
def prepare (p q : ℝ) (h : (2*p-1)^2 + (2*q-1)^2 ≤ 1) : Disk :=
  ⟨2*p-1, 2*q-1, h⟩

theorem prepare_tests (p q : ℝ) (h : (2*p-1)^2 + (2*q-1)^2 ≤ 1) :
    tests (prepare p q h) = (p, q) := by
  rw [tests_eq]
  simp only [prepare]
  congr 1 <;> ring

theorem tests_injective : Function.Injective tests := by
  intro x y h
  rw [tests_eq, tests_eq, Prod.mk.injEq] at h
  ext <;> linarith

/-- The two tests completely characterize equivalence under the allowed controls. -/
theorem same_iff (x y : Disk) : model.Same x y ↔ tests x = tests y := by
  constructor
  · intro h
    exact Prod.ext (congrFun (h []) 0) (congrFun (h [quarter]) 0)
  · intro h
    rw [tests_injective h]
    exact model.same_equivalence.refl y

/-- Select an actual outcome only if its probability is positive. -/
def select (x : Disk) (i : Fin 2) : Option Disk :=
  if 0 < read x i then some (basis i) else none

theorem select_eq (x : Disk) (i : Fin 2) (u : Disk) :
    select x i = some u ↔ 0 < read x i ∧ basis i = u := by
  unfold select
  split <;> simp_all

/-- Each terminal prediction is affine in the initial pair, even with resets. -/
theorem affine (w : List Control) (i : Fin 2) (a : ℝ) (x u v : Disk)
    (hz : x.z = a*u.z + (1-a)*v.z) (hy : x.y = a*u.y + (1-a)*v.y) :
    read (model.run x w) i =
      a * read (model.run u w) i + (1-a) * read (model.run v w) i := by
  induction w generalizing x u v with
  | nil =>
    change read x i = a * read u i + (1-a) * read v i
    unfold read
    rw [hz]
    split <;> ring
  | cons c w ih =>
    apply ih (step x c) (step u c) (step v c)
    all_goals cases c <;> simp [step, hz, hy] <;> ring

/-- Measuring and discarding the result mixes the two conditional futures.
A branch of weight zero contributes nothing. -/
theorem forget_law (x : Disk) (w : List Control) (i : Fin 2) :
    read (model.run x (.forget :: w)) i =
      ∑ j, read x j * read (model.run (basis j) w) i := by
  rw [Fin.sum_univ_two]
  have h : read x 1 = 1 - read x 0 := by norm_num [read]; ring
  rw [h]
  apply affine w i (read x 0) (step x .forget)
  · norm_num [basis, step, read]; ring
  · simp [basis, step]

/-- A possible selected record gives the usual conditional probability.
Unlike a reset, it incurs the probability of seeing the record. -/
theorem conditional {x u : Disk} {i : Fin 2} (h : select x i = some u)
    (w : List Control) (j : Fin 2) :
    read x i * read (model.run (basis i) w) j / read x i = read (model.run u w) j := by
  obtain ⟨hp, rfl⟩ := (select_eq x i u).mp h
  field_simp

/-- Test a rational rotation and its inverse without numerical rounding. -/
theorem undo (x : Disk) (c s : ℝ) (h : c^2 + s^2 = 1) :
    step (step x (.turn c s h)) (.turn c (-s) (by simpa using h)) = x := by
  ext <;> simp only [step]
  · linear_combination x.z * h
  · linear_combination x.y * h

theorem rational_turn (x : Disk) :
    step (step x (.turn (3/5) (4/5) (by norm_num)))
      (.turn (3/5) (- (4/5)) (by norm_num)) = x := undo x (3/5) (4/5) (by norm_num)

/-- Same current record, opposite predictions, and agreement after erasure. -/
theorem reversal :
    let a := step (basis 0) quarter
    let b := step (basis 0) (.turn 0 (-1) (by norm_num))
    read a = read b ∧ tests a = (1/2, 0) ∧ tests b = (1/2, 1) ∧
      step a .forget = step b .forget ∧ read (step (step a .forget) quarter) 0 = 1/2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [read, step, basis, quarter]
  · norm_num [tests_eq, step, basis, quarter]
  · norm_num [tests_eq, step, basis, quarter]
  · ext <;> simp [step, basis, quarter]
  · norm_num [read, step, basis, quarter]

/-- No prediction based solely on the present binary law can pass the next test. -/
theorem no_present_rule :
    ¬ ∃ f : (Fin 2 → ℝ) → ℝ, ∀ x, f (read x) = (tests x).2 := by
  rintro ⟨f, hf⟩
  obtain ⟨hr, ha, hb, _⟩ := reversal
  have h := (hf _).symm.trans ((congrArg f hr).trans (hf _))
  rw [ha, hb] at h
  exact zero_ne_one h

/-- No single fixed word followed by the binary readout separates the whole disk.
This is a bound on test settings, not on the number of trials or real parameters. -/
theorem one_test (w : List Control) :
    ∃ x y, read (model.run x w) = read (model.run y w) ∧ ¬ model.Same x y := by
  let a := step (basis 0) quarter
  let b := step (basis 0) (.turn 0 (-1) (by norm_num))
  obtain ⟨hr, ha, hb, hf, _⟩ := reversal
  have diff : ¬ model.Same a b := by
    rw [same_iff, show tests a = _ from ha, show tests b = _ from hb]
    norm_num
  induction w with
  | nil => exact ⟨a, b, hr, diff⟩
  | cons c w ih =>
    cases c with
    | forget =>
      refine ⟨a, b, ?_, diff⟩
      change read (model.run (step a .forget) w) = read (model.run (step b .forget) w)
      rw [show step a .forget = step b .forget from hf]
    | reset i => exact ⟨a, b, rfl, diff⟩
    | turn c s h =>
      obtain ⟨x, y, he, hn⟩ := ih
      let inv := Control.turn c (-s) (by simpa using h)
      have back (v : Disk) : step (step v inv) (.turn c s h) = v := by
        simpa [inv] using undo v c (-s) (by simpa using h)
      refine ⟨step x inv, step y inv, ?_, ?_⟩
      · change read (model.run (step (step x inv) (.turn c s h)) w) =
          read (model.run (step (step y inv) (.turn c s h)) w)
        rwa [back, back]
      · intro heq
        have e := model.same_run heq [.turn c s h]
        change model.Same (step (step x inv) (.turn c s h)) (step (step y inv) (.turn c s h)) at e
        rw [back, back] at e
        exact hn e

end
end ISM.Predictive

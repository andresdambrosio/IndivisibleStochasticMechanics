/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Stochastic.Indivisible

/-!
# Generalized stochastic processes on continuous configuration spaces

For a particle in `ℝ` or `ℝ³` the configuration space is not finite, and a transition
"matrix" becomes a **Markov kernel**: for each starting configuration `x`, a probability
measure `Γ t x` on configurations at time `t`. Mathlib's `ProbabilityTheory.Kernel` provides
these, with composition `∘ₖ`. Barandes' definitions carry over verbatim
(arXiv:2302.10778 allows general configuration spaces): a `KernelProcess` is a family of
Markov kernels with `Γ 0 = id`, and a division event is a time `t'` with
`Γ t = Δ t ∘ₖ Γ t'`.

## Main results

* `ISM.GenStochasticProcess.isDivisionEvent_toKernel_iff`: on a finite configuration space
  the kernel definitions **agree** with the matrix ones, so everything proved for finite
  processes (for example the indivisibility of the qubit) holds for their kernel versions.
* `ISM.KernelProcess.translation_isDivisible`: uniform motion on `ℝ` is a divisible process.

What is still missing on continuous spaces is the quantum side: the Born representation
`Γ = |Θ|²` with `Θ` an integral kernel, which needs unbounded operators (Stage II.2).

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace ISM

/-- A generalized stochastic process on a measurable configuration space `X`: Markov kernels
`Γ t = Γ(t ← 0)`, with `Γ t x` the distribution at time `t` given `x` at time `0`. -/
structure KernelProcess (X : Type*) [MeasurableSpace X] where
  /-- `Γ t x A = P(configuration in A at time t | x at time 0)`. -/
  Γ : ℝ → Kernel X X
  markov : ∀ t, 0 ≤ t → IsMarkovKernel (Γ t)
  init : Γ 0 = Kernel.id

namespace KernelProcess

variable {X : Type*} [MeasurableSpace X] (P : KernelProcess X)

/-- `t'` is a division event: `Γ t = Δ t ∘ₖ Γ t'` with Markov `Δ t`, for every `t ≥ t'`. -/
def IsDivisionEvent (t' : ℝ) : Prop :=
  0 ≤ t' ∧ ∃ Δ : ℝ → Kernel X X, ∀ t, t' ≤ t → IsMarkovKernel (Δ t) ∧ P.Γ t = Δ t ∘ₖ P.Γ t'

/-- Every time is a division event. -/
def IsDivisible : Prop := ∀ t', 0 ≤ t' → P.IsDivisionEvent t'

/-- Not divisible. -/
def IsIndivisible : Prop := ¬ P.IsDivisible

/-- The initial time is a division event. -/
theorem isDivisionEvent_zero : P.IsDivisionEvent 0 :=
  ⟨le_rfl, P.Γ, fun t ht => ⟨P.markov t ht, by rw [P.init, Kernel.comp_id]⟩⟩

end KernelProcess

variable {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
  [MeasurableSingletonClass n]

/-- The kernel of a matrix: from `j`, go to `i` with weight `A i j`. -/
noncomputable def matrixKernel (A : Matrix n n ℝ) : Kernel n n :=
  Kernel.ofFunOfCountable fun j => ∑ i, ENNReal.ofReal (A i j) • Measure.dirac i

/-- The matrix of a kernel on a finite space: `κ j {i}`. -/
noncomputable def kernelMatrix (κ : Kernel n n) : Matrix n n ℝ :=
  Matrix.of fun i j => (κ j {i}).toReal

/-- `matrixKernel A j {i} = A i j`. -/
theorem matrixKernel_singleton (A : Matrix n n ℝ) (i j : n) :
    matrixKernel A j {i} = ENNReal.ofReal (A i j) := by
  simp [matrixKernel, Kernel.ofFunOfCountable, Measure.dirac_apply', Set.indicator_apply,
    Finset.sum_ite_eq']

/-- For a nonnegative matrix, `kernelMatrix ∘ matrixKernel` is the identity. -/
theorem kernelMatrix_matrixKernel {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    kernelMatrix (matrixKernel A) = A := by
  ext i j
  simp [kernelMatrix, matrixKernel_singleton, ENNReal.toReal_ofReal (hA i j)]

omit [DecidableEq n] in
/-- Composition of kernels on a finite space is a sum over the intermediate configuration. -/
theorem comp_singleton (η κ : Kernel n n) (i j : n) :
    (η ∘ₖ κ) j {i} = ∑ k, η k {i} * κ j {k} := by
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton i), lintegral_fintype]

omit [DecidableEq n] in
/-- Composition of kernels is multiplication of matrices. -/
theorem kernelMatrix_comp (η κ : Kernel n n) [IsFiniteKernel η] [IsFiniteKernel κ] :
    kernelMatrix (η ∘ₖ κ) = kernelMatrix η * kernelMatrix κ := by
  ext i j
  simp only [kernelMatrix, of_apply, Matrix.mul_apply, comp_singleton]
  rw [ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp [ENNReal.toReal_mul]

omit [DecidableEq n] in
/-- On a finite space, the total mass is the sum of the masses of the points. -/
theorem sum_singleton_eq_univ (μ : Measure n) : ∑ a, μ {a} = μ Set.univ := by
  rw [sum_measure_singleton, Finset.coe_univ]

/-- A Markov kernel gives a stochastic matrix. -/
theorem kernelMatrix_mem_colStochastic (κ : Kernel n n) [IsMarkovKernel κ] :
    kernelMatrix κ ∈ colStochastic ℝ n := by
  refine mem_colStochastic_iff_sum.mpr ⟨fun i j => ENNReal.toReal_nonneg, fun j => ?_⟩
  simp only [kernelMatrix, of_apply]
  rw [← ENNReal.toReal_sum fun i _ => measure_ne_top _ _, sum_singleton_eq_univ, measure_univ,
    ENNReal.toReal_one]

/-- A stochastic matrix gives a Markov kernel. -/
theorem matrixKernel_isMarkovKernel {A : Matrix n n ℝ} (hA : A ∈ colStochastic ℝ n) :
    IsMarkovKernel (matrixKernel A) := by
  refine ⟨fun j => ⟨?_⟩⟩
  rw [← sum_singleton_eq_univ]
  simp_rw [matrixKernel_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg_of_mem_colStochastic hA,
    sum_col_of_mem_colStochastic hA, ENNReal.ofReal_one]

/-- Multiplication of nonnegative matrices is composition of kernels. -/
theorem matrixKernel_mul {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    matrixKernel (A * B) = matrixKernel A ∘ₖ matrixKernel B := by
  ext j : 1
  refine Measure.ext_of_singleton fun i => ?_
  rw [comp_singleton, matrixKernel_singleton, Matrix.mul_apply,
    ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)]
  simp [matrixKernel_singleton, ENNReal.ofReal_mul (hA _ _)]

/-- The identity matrix is the identity kernel. -/
theorem matrixKernel_one : matrixKernel (1 : Matrix n n ℝ) = Kernel.id := by
  ext j : 1
  refine Measure.ext_of_singleton fun i => ?_
  rw [matrixKernel_singleton, Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton i),
    Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

namespace GenStochasticProcess

/-- A finite process as a kernel process on its (discrete) configuration space. -/
noncomputable def toKernel (P : GenStochasticProcess n) : KernelProcess n where
  Γ t := matrixKernel (P.Γ t)
  markov t ht := matrixKernel_isMarkovKernel (P.stochastic t ht)
  init := by rw [P.init, matrixKernel_one]

/-- **The two notions of division event agree on finite spaces.** -/
theorem isDivisionEvent_toKernel_iff (P : GenStochasticProcess n) (t' : ℝ) :
    P.toKernel.IsDivisionEvent t' ↔ P.IsDivisionEvent t' := by
  constructor
  · rintro ⟨ht', Δ, hΔ⟩
    refine ⟨ht', fun t => kernelMatrix (Δ t), fun t ht => ?_⟩
    have := (hΔ t ht).1
    have hP : ∀ s, 0 ≤ s → ∀ i j, 0 ≤ P.Γ s i j := fun s hs i j =>
      nonneg_of_mem_colStochastic (P.stochastic s hs)
    refine ⟨kernelMatrix_mem_colStochastic _, ?_⟩
    have hk := congr_arg kernelMatrix (hΔ t ht).2
    have := P.toKernel.markov t' ht'
    rw [kernelMatrix_comp] at hk
    simp only [toKernel] at hk
    rwa [kernelMatrix_matrixKernel (hP t (ht'.trans ht)), kernelMatrix_matrixKernel (hP t' ht')]
      at hk
  · rintro ⟨ht', Δ, hΔ⟩
    refine ⟨ht', fun t => matrixKernel (Δ t), fun t ht => ⟨matrixKernel_isMarkovKernel (hΔ t ht).1,
      ?_⟩⟩
    simp only [toKernel]
    rw [(hΔ t ht).2, matrixKernel_mul (fun i j => nonneg_of_mem_colStochastic (hΔ t ht).1)
      (fun i j => nonneg_of_mem_colStochastic (P.stochastic t' ht'))]

/-- Divisibility agrees on finite spaces. -/
theorem isDivisible_toKernel_iff (P : GenStochasticProcess n) :
    P.toKernel.IsDivisible ↔ P.IsDivisible := by
  simp only [KernelProcess.IsDivisible, IsDivisible, isDivisionEvent_toKernel_iff]

end GenStochasticProcess

namespace KernelProcess

/-- Uniform motion on the line: every configuration `x` moves to `x + v t`. -/
noncomputable def translation (v : ℝ) : KernelProcess ℝ where
  Γ t := Kernel.deterministic (fun x => x + v * t) (measurable_id.add_const _)
  markov _ _ := inferInstance
  init := by
    ext x : 1
    simp only [mul_zero, add_zero, Kernel.id]
    rfl

/-- Uniform motion is divisible. -/
theorem translation_isDivisible (v : ℝ) : (translation v).IsDivisible := by
  intro t' ht'
  refine ⟨ht', fun t => Kernel.deterministic (fun x => x + v * (t - t'))
    (measurable_id.add_const _), fun t _ => ⟨inferInstance, ?_⟩⟩
  simp only [translation]
  rw [Kernel.deterministic_comp_deterministic]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

end KernelProcess

end ISM

/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Stochastic.Kernel
public import IndivisibleStochasticMechanics.ForMathlib.Analysis.DensityOperator

/-!
# The Born representation on countable configuration spaces

Barandes' stochastic-quantum correspondence (arXiv:2302.10778) reads the transition
probabilities of an indivisible process off a unitary evolution: `Γ(t) i j = |Θ(t) i j|²` with
`Θ(t) i j = ⟪e i, U t (e j)⟫`. Here the configurations index a Hilbert basis of a Hilbert
space of any dimension, so the configuration space may be **countably infinite** (energy
levels of an oscillator, bound states, sites of a lattice).

## Main results

* `ISM.tsum_bornWeight_col`, `ISM.tsum_bornWeight_row`: for a unitary `V` the Born weights
  `|⟪e i, V (e j)⟫|²` form a doubly stochastic infinite matrix (by Parseval).
* `ISM.bornProcess`: a unitary evolution with `U 0 = 1` gives a generalized stochastic process
  (`ISM.KernelProcess`) with `Γ t j {i} = |⟪e i, U t (e j)⟫|²` (`ISM.bornProcess_apply`).

## Not here

Continuous configuration spaces such as `ℝ`. There a unitary on `L²(ℝ)` need not have a
kernel `Θ(x, y)` for which `|Θ|²` is a probability density in `x` (for the Fourier transform
`|Θ|²` is constant), so the continuum version needs a different formulation.

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal

namespace ISM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

/-- The Born weight `|⟪b i, V (b j)⟫|²`: the probability of configuration `i` at time `t`
given `j` at time `0`, when `V = U t`. -/
noncomputable def bornWeight (b : HilbertBasis ι ℂ E) (V : E →L[ℂ] E) (i j : ι) : ℝ :=
  ‖⟪b i, V (b j)⟫_ℂ‖ ^ 2

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] in
/-- For a unitary `V`, every column of Born weights sums to one. -/
theorem tsum_bornWeight_col (b : HilbertBasis ι ℂ E) {V : E →L[ℂ] E}
    (hV : V ∈ unitary (E →L[ℂ] E)) (j : ι) :
    ∑' i, ENNReal.ofReal (bornWeight b V i j) = 1 := by
  simp only [bornWeight]
  rw [← b.ofReal_norm_sq_eq_tsum, ContinuousLinearMap.norm_map_of_mem_unitary hV,
    b.orthonormal.1 j]
  simp

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] in
/-- For a unitary `V`, every row of Born weights sums to one too: the infinite matrix is
doubly stochastic. -/
theorem tsum_bornWeight_row (b : HilbertBasis ι ℂ E) {V : E →L[ℂ] E}
    (hV : V ∈ unitary (E →L[ℂ] E)) (i : ι) :
    ∑' j, ENNReal.ofReal (bornWeight b V i j) = 1 := by
  have hs : star V ∈ unitary (E →L[ℂ] E) := Unitary.star_mem hV
  have e : ∀ j, bornWeight b V i j = ‖⟪b j, star V (b i)⟫_ℂ‖ ^ 2 := fun j => by
    rw [bornWeight, ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
  simp only [e]
  rw [← b.ofReal_norm_sq_eq_tsum, ContinuousLinearMap.norm_map_of_mem_unitary hs,
    b.orthonormal.1 i]
  simp

/-- The Born kernel of `V`: from `j`, configuration `i` with probability `|⟪b i, V (b j)⟫|²`. -/
noncomputable def bornKernel (b : HilbertBasis ι ℂ E) (V : E →L[ℂ] E) : Kernel ι ι where
  toFun j := Measure.sum fun i => ENNReal.ofReal (bornWeight b V i j) • Measure.dirac i
  measurable' := measurable_of_countable _

omit [CompleteSpace E] in
theorem bornKernel_singleton (b : HilbertBasis ι ℂ E) (V : E →L[ℂ] E) (i j : ι) :
    bornKernel b V j {i} = ENNReal.ofReal (bornWeight b V i j) := by
  classical
  change (Measure.sum fun k => ENNReal.ofReal (bornWeight b V k j) • Measure.dirac k) {i} = _
  rw [Measure.sum_apply _ (measurableSet_singleton i)]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton i),
    Set.indicator, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [tsum_ite_eq]

theorem isMarkovKernel_bornKernel (b : HilbertBasis ι ℂ E) {V : E →L[ℂ] E}
    (hV : V ∈ unitary (E →L[ℂ] E)) : IsMarkovKernel (bornKernel b V) := by
  refine ⟨fun j => ⟨?_⟩⟩
  change (Measure.sum fun i => ENNReal.ofReal (bornWeight b V i j) • Measure.dirac i)
    Set.univ = 1
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact tsum_bornWeight_col b hV j

omit [CompleteSpace E] in
theorem bornKernel_one (b : HilbertBasis ι ℂ E) : bornKernel b 1 = Kernel.id := by
  classical
  ext j s hs
  change (Measure.sum fun i => ENNReal.ofReal (bornWeight b 1 i j) • Measure.dirac i) s = _
  rw [Measure.sum_apply _ hs, Kernel.id_apply, Measure.dirac_apply' _ hs]
  have hw : ∀ i, ENNReal.ofReal (bornWeight b 1 i j) = if i = j then 1 else 0 := fun i => by
    change ENNReal.ofReal (‖⟪b i, b j⟫_ℂ‖ ^ 2) = _
    rw [orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs <;> simp
  simp only [smul_apply, hw, smul_eq_mul, ite_mul, one_mul, zero_mul]
  rw [tsum_ite_eq, Measure.dirac_apply' _ hs]

/-- **Born representation on a countable configuration space.** A unitary evolution `U`
with `U 0 = 1` and a Hilbert basis indexed by the configurations give a generalized
stochastic process, with `Γ t j {i} = |⟪b i, U t (b j)⟫|²`. -/
noncomputable def bornProcess (b : HilbertBasis ι ℂ E) (U : ℝ≥0 → E →L[ℂ] E)
    (hU : ∀ t, U t ∈ unitary (E →L[ℂ] E)) (h0 : U 0 = 1) : KernelProcess ι where
  Γ t := bornKernel b (U t.toNNReal)
  markov t _ := isMarkovKernel_bornKernel b (hU _)
  init := by rw [Real.toNNReal_zero, h0, bornKernel_one]

theorem bornProcess_apply (b : HilbertBasis ι ℂ E) (U : ℝ≥0 → E →L[ℂ] E)
    (hU : ∀ t, U t ∈ unitary (E →L[ℂ] E)) (h0 : U 0 = 1) (t : ℝ≥0) (i j : ι) :
    (bornProcess b U hU h0).Γ t j {i} = ENNReal.ofReal (‖⟪b i, U t (b j)⟫_ℂ‖ ^ 2) := by
  simp only [bornProcess, Real.toNNReal_coe]
  exact bornKernel_singleton b _ i j

end ISM

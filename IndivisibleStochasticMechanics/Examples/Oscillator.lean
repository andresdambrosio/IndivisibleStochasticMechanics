/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.ForMathlib.Analysis.PointSpectrum
public import IndivisibleStochasticMechanics.Quantum.BornKernel

/-!
# The harmonic oscillator

The quantum harmonic oscillator in the number representation: a Hilbert space with a Hilbert
basis `(eₙ)ₙ` (the number states) and the self-adjoint Hamiltonian `H eₙ = ω (n + ½) eₙ`
(`ISM.exists_oscillator`), with equally spaced levels (`ISM.oscEnergy_succ_sub`). Its unitary
group is `e^{-i t H} eₙ = e^{-i t ω (n + ½)} eₙ` (`HilbertBasis.diagGroup`).

For indivisible stochastic mechanics:

* after one period `T = 2π / ω` the evolution is `-1` (`ISM.oscillator_period`), so in **every**
  countable configuration basis the Born transition kernels are periodic,
  `Γ(t + T) = Γ(t)`, and `Γ(T)` is the identity (`ISM.oscillator_bornKernel_periodic`,
  `ISM.oscillator_bornKernel_period`);
* in the energy basis itself the process is trivial: stationary states never jump
  (`ISM.bornKernel_diagOp_self`).

## Not here

The position representation (`L²(ℝ)`, Hermite functions, `H = -½ d²/dx² + ½ ω² x²`) and its
continuum Born process; the equivalence with the number representation (Stone–von Neumann);
ladder operators.

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
-/

@[expose] public section

namespace ISM

open MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem bornKernel_congr {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Countable κ] (f : HilbertBasis κ ℂ E) {V W : E →L[ℂ] E}
    (h : bornWeight f V = bornWeight f W) : bornKernel f V = bornKernel f W := by
  ext1 j; simp only [bornKernel, Kernel.coe_mk, h]

theorem bornWeight_neg {κ : Type*} (f : HilbertBasis κ ℂ E) (V : E →L[ℂ] E) :
    bornWeight f (-V) = bornWeight f V := by
  ext i j; simp [bornWeight, inner_neg_right]

/-- The oscillator energies `ω (n + ½)`. -/
noncomputable def oscEnergy (ω : ℝ) (n : ℕ) : ℝ := ω * (n + 1 / 2)

/-- The levels are equally spaced, by `ω`. -/
theorem oscEnergy_succ_sub (ω : ℝ) (n : ℕ) : oscEnergy ω (n + 1) - oscEnergy ω n = ω := by
  simp [oscEnergy]; ring

/-- **The harmonic oscillator** in the number representation: on a Hilbert space with a
Hilbert basis `(eₙ)` there is a self-adjoint `H` with `H eₙ = ω (n + ½) eₙ`, and its unitary
group is `e^{-i t H} eₙ = e^{-i t ω (n + ½)} eₙ`. -/
theorem exists_oscillator [CompleteSpace E] (b : HilbertBasis ℕ ℂ E) (ω : ℝ) :
    ∃ H : E →ₗ.[ℂ] E, IsSelfAdjoint H ∧ (b.diagGroup (oscEnergy ω)).generator = (-Complex.I) • H ∧
      ∀ n, ∃ hn : b n ∈ H.domain, H ⟨b n, hn⟩ = ((ω * (n + 1 / 2) : ℝ) : ℂ) • b n :=
  b.exists_isSelfAdjoint_diag (oscEnergy ω)

theorem phase_oscEnergy_period {ω : ℝ} (hω : 0 < ω) (n : ℕ) :
    HilbertBasis.phase (oscEnergy ω) (2 * Real.pi / ω) n = -1 := by
  have e : (((-(2 * Real.pi / ω * oscEnergy ω n)) : ℝ) : ℂ) * Complex.I =
      -((n : ℂ) * (2 * Real.pi * Complex.I)) + -(Real.pi * Complex.I) := by
    have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    simp only [oscEnergy]; push_cast; field_simp; ring
  rw [HilbertBasis.phase, e, Complex.exp_add, Complex.exp_neg, Complex.exp_neg,
    Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  norm_num

/-- After one period `2π / ω` the oscillator evolution is `-1`. -/
theorem oscillator_period (b : HilbertBasis ℕ ℂ E) {ω : ℝ} (hω : 0 < ω) :
    b.diagOp (oscEnergy ω) (2 * Real.pi / ω) = -1 := by
  ext x
  apply b.repr.injective
  ext n
  rw [HilbertBasis.repr_diagOp, phase_oscEnergy_period hω]
  simp

theorem oscillator_add_period (b : HilbertBasis ℕ ℂ E) {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    b.diagOp (oscEnergy ω) (t + 2 * Real.pi / ω) = -b.diagOp (oscEnergy ω) t := by
  rw [HilbertBasis.diagOp_add, oscillator_period b hω, mul_neg_one]

variable {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ] [Countable κ]

/-- **The oscillator's indivisible process is periodic**: in every configuration basis `f`, the
Born transition kernels satisfy `Γ(t + 2π/ω) = Γ(t)`. -/
theorem oscillator_bornKernel_periodic (b : HilbertBasis ℕ ℂ E) {ω : ℝ} (hω : 0 < ω)
    (f : HilbertBasis κ ℂ E) (t : ℝ) :
    bornKernel f (b.diagOp (oscEnergy ω) (t + 2 * Real.pi / ω)) =
      bornKernel f (b.diagOp (oscEnergy ω) t) := by
  rw [oscillator_add_period b hω]
  exact bornKernel_congr f (bornWeight_neg f _)

/-- At `t = 2π/ω` the oscillator's process returns to the identity: `Γ(2π/ω) = id`. -/
theorem oscillator_bornKernel_period (b : HilbertBasis ℕ ℂ E) {ω : ℝ} (hω : 0 < ω)
    (f : HilbertBasis κ ℂ E) :
    bornKernel f (b.diagOp (oscEnergy ω) (2 * Real.pi / ω)) = Kernel.id := by
  rw [oscillator_period b hω, bornKernel_congr f (bornWeight_neg f 1), bornKernel_one]

/-- In the energy (number) basis the process is trivial: stationary states never jump. -/
theorem bornKernel_diagOp_self {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (t : ℝ) :
    bornKernel b (b.diagOp lam t) = Kernel.id := by
  rw [← bornKernel_one b]
  refine bornKernel_congr b ?_
  ext i j
  simp [bornWeight, HilbertBasis.diagOp_apply_self, HilbertBasis.norm_phase]

end ISM

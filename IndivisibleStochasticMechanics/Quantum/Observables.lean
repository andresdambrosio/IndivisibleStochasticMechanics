/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Measurement
public import IndivisibleStochasticMechanics.Quantum.DensityMatrix

/-!
# Noncommutative observables from the Hilbert-space representation

In indivisible stochastic mechanics the physical quantities are random variables of the
configuration, represented by **diagonal** matrices, which all commute. Non-diagonal,
noncommuting self-adjoint matrices appear only through the Hilbert-space representation.
Barandes calls them *emergeables*: patterns of the stochastic dynamics of measurement
processes, rather than quantities the system has (arXiv:2302.10778, §4.1). We formalize
two ways they arise.

* `sum_mul_mulVec_eq_trace`: expectation values are traces, `⟨A(t)⟩ = tr(A ρ(t))`
  (Barandes, eq. 18), and `trace_diagonal_mul_bornDensity` rewrites them with the
  non-diagonal operator `Θ† A Θ`.
* `IsIdealMeasurement.pointer_expect`: the expected reading of an ideal measurement in the
  basis `V` is `⟨ψ, V diag(c) V† ψ⟩`.

The qubit (`Examples/Qubit`) shows the noncommutation: `U(π/4)† σ_z U(π/4) = σ_y`, which
does not commute with `σ_z`. The Heisenberg-form rewriting is ours; Barandes keeps `ρ(t)`
time-dependent.

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
-/

@[expose] public section

open Matrix

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Expectation values as traces** (Barandes, arXiv:2302.10778, eq. 18): the expectation
of a random variable `a` of the configuration at time `t` is `tr(A ρ(t))`, with
`A = diag(a)` and Barandes' density matrix `ρ(t) = Θ(t) diag(p) Θ(t)†`. -/
theorem sum_mul_mulVec_eq_trace {Γ : Matrix n n ℝ} {Θ : Matrix n n ℂ} (h : IsBornRep Γ Θ)
    (a p : n → ℝ) :
    ((∑ i, a i * (Γ *ᵥ p) i : ℝ) : ℂ) =
      trace (diagonal (fun i => (a i : ℂ)) * bornDensity Θ p) := by
  rw [trace]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, diagonal_mul, bornDensity_apply_self h]

/-- The same expectation in "Heisenberg" form, `∑ⱼ pⱼ (Θ† A Θ)ⱼⱼ`. The operator `Θ† A Θ` is
in general not diagonal: this is how non-diagonal matrices enter. -/
theorem trace_diagonal_mul_bornDensity (Θ : Matrix n n ℂ) (a p : n → ℝ) :
    trace (diagonal (fun i => (a i : ℂ)) * bornDensity Θ p) =
      ∑ j, (p j : ℂ) * (Θᴴ * diagonal (fun i => (a i : ℂ)) * Θ) j j := by
  rw [bornDensity, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, mul_diagonal, mul_comm, Matrix.mul_assoc]

/-- The observable with eigenbasis the columns of `V` and eigenvalues `c`:
`V diag(c) V†`. For `V ≠ 1` it is in general not diagonal: an *emergeable*, in Barandes'
terminology (arXiv:2302.10778, §4.1). -/
noncomputable def observable (V : Matrix n n ℂ) (c : n → ℝ) : Matrix n n ℂ :=
  V * diagonal (fun a => (c a : ℂ)) * Vᴴ

/-- `V diag(c) V†` is Hermitian. -/
theorem observable_isHermitian (V : Matrix n n ℂ) (c : n → ℝ) :
    (observable V c).IsHermitian := by
  rw [IsHermitian, observable, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  have : (star fun a => (c a : ℂ)) = fun a => (c a : ℂ) := by
    ext; simp [Complex.conj_ofReal]
  rw [this]

/-- **Emergeables from configurations.** The expected pointer reading of an ideal
measurement in the basis `V`, with values `c`, is `⟨ψ, V diag(c) V† ψ⟩`. A non-diagonal,
generally noncommuting operator arises from nothing but the pointer's configuration
statistics. -/
theorem IsIdealMeasurement.pointer_expect {V : Matrix n n ℂ}
    {M : Matrix (n × Option n) (n × Option n) ℂ} (hV : V ∈ unitaryGroup n ℂ)
    (hM : IsIdealMeasurement V M) (ψ : n → ℂ) (c : n → ℝ) :
    ((∑ a, c a * ∑ i, ‖(M *ᵥ readyState ψ) (i, some a)‖ ^ 2 : ℝ) : ℂ) =
      star ψ ⬝ᵥ (observable V c *ᵥ ψ) := by
  simp_rw [hM.pointer_prob hV ψ]
  rw [observable, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← conjTranspose_conjTranspose V, ← star_mulVec, conjTranspose_conjTranspose]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.conj_mul', Complex.star_def]
  ring

end ISM

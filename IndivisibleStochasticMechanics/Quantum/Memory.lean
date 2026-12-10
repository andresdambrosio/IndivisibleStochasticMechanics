/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.DensityMatrix

/-!
# What a process must remember beyond `Γ`

Let `A = Θ(t₁)` be a unitary Born representation at time `t₁`, and let the evolution after
`t₁` be any unitary `B`, so that later `Γ = |B A|²`. `Examples/FieldReversal` shows that
`|A|² = Γ(t₁)` does not determine `|B A|²`. Here we find exactly what does.

`ISM.forall_normSq_mul_eq_iff`: `A` and `A'` give the same `|B A|²` for **every** `B` if and
only if `A' = A D` with `D` diagonal of phases. Phases on the right (one per initial
configuration) are invisible forever; everything else in `A` shows up for some `B`. In
terms of states (`ISM.forall_normSq_mul_eq_iff_bornDensity`), what must be remembered is
the family of density matrices `ρⱼ = Θ eⱼ eⱼᴴ Θᴴ` conditioned on each initial configuration
`j`: Barandes' density matrix (`ISM.bornDensity`) for a sharp initial configuration.

Counting real parameters: each `ρⱼ` is a pure state on `n` configurations (`2(n - 1)`
numbers), of which `Γ(t₁)` gives the column `|Θ ·ⱼ|²` (`n - 1` numbers). So when the future
dynamics is arbitrary, the memory beyond `Γ` is exactly `n - 1` relative phases per initial
configuration. How much less suffices for one *fixed* future dynamics is open.

The mathematics is standard: a pure state is fixed up to a phase by its Born probabilities
in all bases (the basis of quantum state tomography). Reading it as the minimal memory of an
indivisible process (arXiv:2302.10778) is ours.

## Main results

* `ISM.exists_diagonal_of_normSq_conjTranspose_mul`: the single test `B = A†` suffices.
* `ISM.forall_normSq_mul_eq_iff`: same `|B A|²` for all `B` iff `A' = A D`.
* `ISM.forall_normSq_mul_eq_iff_bornDensity`: same `|B A|²` for all `B` iff same `ρⱼ`.

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
-/

@[expose] public section

open Matrix

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `|A† A'|² = 𝟙` entrywise, then `A' = A D` for a diagonal `D` of phases. One test
unitary, `B = A†`, already detects every difference that is not a column phase. -/
theorem exists_diagonal_of_normSq_conjTranspose_mul {A A' : Matrix n n ℂ}
    (hA : A ∈ unitaryGroup n ℂ)
    (h : ∀ i j, ‖(Aᴴ * A') i j‖ ^ 2 = ‖(1 : Matrix n n ℂ) i j‖ ^ 2) :
    ∃ d : n → ℂ, (∀ j, ‖d j‖ = 1) ∧ A' = A * diagonal d := by
  set M := Aᴴ * A'
  refine ⟨fun j => M j j, fun j => ?_, ?_⟩
  · have := h j j
    simp only [one_apply_eq, norm_one, one_pow] at this
    have h0 := norm_nonneg (M j j)
    nlinarith
  · have hM : M = diagonal fun j => M j j := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · have := h i j
        simp only [one_apply_ne hij, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, pow_eq_zero_iff, norm_eq_zero] at this
        simp [this, hij]
    have h1 : A * Aᴴ = 1 := mem_unitaryGroup_iff.1 hA
    rw [← hM, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **What `Γ` must remember.** Two unitaries `A`, `A'` give the same `|B A|²` for every later
unitary `B` if and only if `A' = A D` with `D` a diagonal matrix of phases. -/
theorem forall_normSq_mul_eq_iff {A A' : Matrix n n ℂ} (hA : A ∈ unitaryGroup n ℂ) :
    (∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ j, ‖d j‖ = 1) ∧ A' = A * diagonal d := by
  constructor
  · intro h
    refine exists_diagonal_of_normSq_conjTranspose_mul hA fun i j => ?_
    have h2 : Aᴴ * A = 1 := mem_unitaryGroup_iff'.1 hA
    have := h Aᴴ (Unitary.star_mem hA) i j
    rw [← this, h2]
  · rintro ⟨d, hd, rfl⟩ B _ i j
    rw [← Matrix.mul_assoc, mul_diagonal, norm_mul, hd, mul_one]

/-- The state conditioned on the initial configuration `j`: `ρⱼ = Θ eⱼ eⱼᴴ Θᴴ`, the projector
on the `j`-th column of `Θ`. -/
theorem bornDensity_single (Θ : Matrix n n ℂ) (j i k : n) :
    bornDensity Θ (Pi.single j 1) i k = Θ i j * star (Θ k j) := by
  rw [bornDensity, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [Matrix.mul_apply, diagonal_apply, Pi.single_apply]
  · intro b _ hb
    simp [Matrix.mul_apply, diagonal_apply, Pi.single_apply, hb]
  · simp

/-- **The minimal memory is the conditioned states.** Two unitaries give the same `|B A|²`
for every later `B` if and only if they give the same density matrices `ρⱼ` conditioned on
each initial configuration `j`. -/
theorem forall_normSq_mul_eq_iff_bornDensity {A A' : Matrix n n ℂ} (hA : A ∈ unitaryGroup n ℂ) :
    (∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2) ↔
      ∀ j, bornDensity A (Pi.single j 1) = bornDensity A' (Pi.single j 1) := by
  rw [forall_normSq_mul_eq_iff hA]
  constructor
  · rintro ⟨d, hd, rfl⟩ j
    ext i k
    rw [bornDensity_single, bornDensity_single]
    simp only [mul_diagonal, star_mul']
    have : d j * star (d j) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]; simp
    linear_combination (-(A i j * star (A k j))) * this
  · intro h
    refine exists_diagonal_of_normSq_conjTranspose_mul hA fun i j => ?_
    have key : ∀ C : Matrix n n ℂ, (Aᴴ * bornDensity C (Pi.single j 1) * A) i i =
        ((‖(Aᴴ * C) i j‖ ^ 2 : ℝ) : ℂ) := by
      intro C
      have e : Aᴴ * bornDensity C (Pi.single j 1) * A =
          bornDensity (Aᴴ * C) (Pi.single j 1) := by
        simp only [bornDensity, conjTranspose_mul, conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [e, bornDensity_single, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    have h2 : Aᴴ * A = 1 := mem_unitaryGroup_iff'.1 hA
    have := key A'
    rw [← h j, key A, h2] at this
    exact_mod_cast this.symm

end ISM

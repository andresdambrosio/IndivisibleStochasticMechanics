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
configuration.

For one *fixed* future, a set `S` of later unitaries, less suffices
(`ISM.forall_normSq_mul_eq_iff_futureObservables`): only the expectations in each `ρⱼ` of the
observables `U† Pᵢ U` (`U ∈ S`) and their span, `ISM.futureObservables S`. Directions of `ρⱼ`
conserved by the dynamics and off the diagonal are invisible
(`ISM.trace_mul_eq_zero_of_commute`).

The mathematics is standard: a pure state is fixed up to a phase by its Born probabilities
in all bases (the basis of quantum state tomography). Reading it as the minimal memory of an
indivisible process (arXiv:2302.10778) is ours.

## Main results

* `ISM.exists_diagonal_of_normSq_conjTranspose_mul`: the single test `B = A†` suffices.
* `ISM.forall_normSq_mul_eq_iff`: same `|B A|²` for all `B` iff `A' = A D`.
* `ISM.forall_normSq_mul_eq_iff_bornDensity`: same `|B A|²` for all `B` iff same `ρⱼ`.
* `ISM.forall_normSq_mul_eq_iff_futureObservables`: for a fixed set `S` of later evolutions,
  same future iff same expectations of `ISM.futureObservables S` in each `ρⱼ`.
* `ISM.trace_mul_eq_zero_of_commute`, `ISM.forall_normSq_mul_eq_of_sub_conserved`: conserved
  off-diagonal directions are invisible to the future.
* `ISM.forall_trace_mul_eq_zero_iff`: invisibility tested on the generators `U† Pᵢ U`.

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

/-! ### A fixed future dynamics -/

/-- **The observables a fixed future reveals.** For a set `S` of later evolutions, the span
of the Heisenberg-evolved configuration projectors `U† Pᵢ U` (`U ∈ S`, `Pᵢ = eᵢ eᵢᴴ`). Every
`Γ` entry the future can produce is the expectation of one of these in some `ρⱼ`
(`ISM.normSq_mul_apply_eq_trace`). -/
noncomputable def futureObservables (S : Set (Matrix n n ℂ)) : Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ {X | ∃ U ∈ S, ∃ i, X = Uᴴ * single i i 1 * U}

/-- The expectation of an evolved projector: `tr(U† Pᵢ U X) = (U X U†)ᵢᵢ`. -/
theorem trace_conjTranspose_single_mul (U X : Matrix n n ℂ) (i : n) :
    (Uᴴ * single i i 1 * U * X).trace = (U * X * Uᴴ) i i := by
  rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ Uᴴ,
    trace_mul_comm, Matrix.mul_assoc, trace_single_mul, one_smul]

/-- A later transition probability as an expectation: `|(U A)ᵢⱼ|² = tr(U† Pᵢ U ρⱼ)`. -/
theorem normSq_mul_apply_eq_trace (U A : Matrix n n ℂ) (i j : n) :
    ((‖(U * A) i j‖ ^ 2 : ℝ) : ℂ) =
      (Uᴴ * single i i 1 * U * bornDensity A (Pi.single j 1)).trace := by
  have e : U * bornDensity A (Pi.single j 1) * Uᴴ = bornDensity (U * A) (Pi.single j 1) := by
    simp only [bornDensity, conjTranspose_mul, Matrix.mul_assoc]
  rw [trace_conjTranspose_single_mul, e, bornDensity_single, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **The memory for a fixed future.** `A` and `A'` give the same `|U A|²` for every `U ∈ S`
if and only if each pair of conditioned states `ρⱼ`, `ρ'ⱼ` has the same expectation for every
observable in `futureObservables S`. What must be remembered is the part of each `ρⱼ` that
these observables see; the rest is invisible to that future. -/
theorem forall_normSq_mul_eq_iff_futureObservables (S : Set (Matrix n n ℂ))
    (A A' : Matrix n n ℂ) :
    (∀ U ∈ S, ∀ i j, ‖(U * A) i j‖ ^ 2 = ‖(U * A') i j‖ ^ 2) ↔
      ∀ j, ∀ X ∈ futureObservables S,
        (X * bornDensity A (Pi.single j 1)).trace =
          (X * bornDensity A' (Pi.single j 1)).trace := by
  constructor
  · intro h j X hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨U, hU, i, rfl⟩ := hX
      rw [← normSq_mul_apply_eq_trace, ← normSq_mul_apply_eq_trace, h U hU i j]
    | zero => simp
    | add X Y _ _ hX hY => simp [Matrix.add_mul, trace_add, hX, hY]
    | smul c X _ hX => simp [trace_smul, hX]
  · intro h U hU i j
    have := h j _ (Submodule.subset_span ⟨U, hU, i, rfl⟩)
    rw [← normSq_mul_apply_eq_trace, ← normSq_mul_apply_eq_trace] at this
    exact_mod_cast this

/-- `X` is invisible to the future iff every evolved configuration probability of it vanishes:
`(U X U†)ᵢᵢ = 0` for all `U ∈ S` and all `i`. -/
theorem forall_trace_mul_eq_zero_iff (S : Set (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    (∀ Y ∈ futureObservables S, (Y * X).trace = 0) ↔ ∀ U ∈ S, ∀ i, (U * X * Uᴴ) i i = 0 := by
  constructor
  · intro h U hU i
    rw [← trace_conjTranspose_single_mul]
    exact h _ (Submodule.subset_span ⟨U, hU, i, rfl⟩)
  · intro h Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨U, hU, i, rfl⟩ := hY
      rw [trace_conjTranspose_single_mul, h U hU i]
    | zero => simp
    | add X Y _ _ hX hY => simp [Matrix.add_mul, trace_add, hX, hY]
    | smul c X _ hX => simp [trace_smul, hX]

/-- **Conserved quantities are invisible.** If `X` commutes with every unitary in `S` and has
zero diagonal (no component along the configuration projectors), then `X` is orthogonal,
`tr(Y X) = 0`, to every observable `Y` the future reveals. -/
theorem trace_mul_eq_zero_of_commute {S : Set (Matrix n n ℂ)} (hS : S ⊆ unitaryGroup n ℂ)
    {X : Matrix n n ℂ} (hX : ∀ U ∈ S, Commute U X) (hd : ∀ i, X i i = 0) :
    ∀ Y ∈ futureObservables S, (Y * X).trace = 0 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨U, hU, i, rfl⟩ := hY
    have h1 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 (hS hU)
    rw [trace_conjTranspose_single_mul, (hX U hU).eq, Matrix.mul_assoc, h1, Matrix.mul_one,
      hd]
  | zero => simp
  | add X Y _ _ hX hY => simp [Matrix.add_mul, trace_add, hX, hY]
  | smul c X _ hX => simp [trace_smul, hX]

/-- If each `ρ'ⱼ - ρⱼ` is conserved by `S` and has zero diagonal, then `A` and `A'` have the
same future under `S`: no `Γ` the future produces tells them apart. -/
theorem forall_normSq_mul_eq_of_sub_conserved {S : Set (Matrix n n ℂ)}
    (hS : S ⊆ unitaryGroup n ℂ) {A A' : Matrix n n ℂ}
    (h : ∀ j, (∀ U ∈ S, Commute U (bornDensity A' (Pi.single j 1) -
        bornDensity A (Pi.single j 1))) ∧
      ∀ i, bornDensity A' (Pi.single j 1) i i = bornDensity A (Pi.single j 1) i i) :
    ∀ U ∈ S, ∀ i j, ‖(U * A) i j‖ ^ 2 = ‖(U * A') i j‖ ^ 2 := by
  rw [forall_normSq_mul_eq_iff_futureObservables]
  intro j X hX
  have := trace_mul_eq_zero_of_commute hS (h j).1 (fun i => by simp [(h j).2 i]) X hX
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero] at this
  exact this.symm

end ISM

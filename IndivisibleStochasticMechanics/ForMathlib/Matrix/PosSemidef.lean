/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Positive semidefinite matrices are of the form `Xᴴ X`

Candidate for upstreaming to Mathlib. Mathlib proves the converse
(`Matrix.posSemidef_conjTranspose_mul_self`), and this direction inside the proof of
`Matrix.instStarOrderedRing`, but does not state it.

## Main results

* `Matrix.PosSemidef.exists_eq_conjTranspose_mul_self`: a positive semidefinite complex
  matrix `E` can be written `E = Xᴴ * X`.
-/

@[expose] public section

open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positive semidefinite complex matrix is `Xᴴ X` for some `X` (its square root). -/
theorem PosSemidef.exists_eq_conjTranspose_mul_self {E : Matrix n n ℂ} (hE : E.PosSemidef) :
    ∃ X : Matrix n n ℂ, E = Xᴴ * X := by
  open scoped MatrixOrder in
  obtain ⟨X, hX, -, rfl⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hE.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hE.nonneg)
  exact ⟨X, by rw [← star_eq_conjTranspose, hX.star_eq]⟩

end Matrix

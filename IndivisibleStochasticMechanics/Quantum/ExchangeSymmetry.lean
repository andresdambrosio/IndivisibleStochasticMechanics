/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Analysis.Complex.Basic

/-!
# Why only bosons and fermions: the algebraic half

The configurations of `N` identical particles are unordered: relabeling the particles gives
the same configuration (`Quantum/IdenticalParticles`). A wavefunction written on *ordered*
tuples `x : Fin N → n` must then change under a relabeling `x ↦ x ∘ σ` by at most a phase, the
same for every tuple. We show that these phases can only be all `1` or the sign of `σ`:

* `ISM.monoidHom_perm_eq_one_or_sign`: a multiplicative map `χ : Sₙ → ℂ` is trivial or the
  sign. All transpositions are conjugate, so `χ` takes one value `c` on them, and `c² = 1`;
  transpositions generate `Sₙ`.
* `ISM.exchange_symmetric_or_antisymmetric`: a nonzero `ψ` on ordered tuples whose relabelings
  act by phases is symmetric (bosons) or antisymmetric (fermions).

## The topological half (not formalized)

Why should relabelings act through the permutation group at all? Leinaas and Myrheim
(Nuovo Cimento B 37, 1 (1977)) answer with the topology of the configuration space of `N`
identical particles in `ℝᵈ`: the phases form a one-dimensional representation of its
fundamental group. For `d ≥ 3` that group is `Sₙ`, and the result above gives bosons and
fermions. For `d = 2` it is the braid group, whose one-dimensional representations
`σᵢ ↦ e^{iθ}` allow any phase: anyons. We cite this; computing fundamental groups of
configuration spaces is beyond what Mathlib offers today.

The classification of the one-dimensional representations of `Sₙ` is standard; the statement
for wavefunctions on ordered tuples is the textbook argument. The formalization is ours.
-/

@[expose] public section

open Equiv

namespace ISM

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The one-dimensional characters of the symmetric group.** A multiplicative map from the
permutations to `ℂ` is either trivial or the sign. -/
theorem monoidHom_perm_eq_one_or_sign (χ : Perm α →* ℂ) :
    (∀ σ, χ σ = 1) ∨ (∀ σ, χ σ = (Perm.sign σ : ℤ)) := by
  by_cases hα : ∃ a b : α, a ≠ b
  · obtain ⟨a, b, hab⟩ := hα
    -- All transpositions take the value of `swap a b`.
    have hconj : ∀ x y, x ≠ y → χ (swap x y) = χ (swap a b) := fun x y hxy =>
      isConj_iff_eq.1 (χ.map_isConj (Perm.isConj_swap hxy hab))
    have hsq : χ (swap a b) * χ (swap a b) = 1 := by
      rw [← map_mul, swap_mul_self, map_one]
    have hc : χ (swap a b) = 1 ∨ χ (swap a b) = -1 := by
      rcases mul_self_eq_one_iff.1 hsq with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hc with hc | hc
    · left
      intro σ
      induction σ using Perm.swap_induction_on with
      | one => exact map_one χ
      | swap_mul f x y hxy ih => rw [map_mul, hconj x y hxy, hc, ih, one_mul]
    · right
      intro σ
      induction σ using Perm.swap_induction_on with
      | one => simp
      | swap_mul f x y hxy ih =>
        rw [map_mul, hconj x y hxy, hc, ih, Perm.sign_mul, Perm.sign_swap hxy]
        push_cast
        ring
  · push Not at hα
    left
    intro σ
    have : σ = 1 := Perm.ext fun x => hα _ _
    rw [this, map_one]

/-- **Bosons or fermions.** Let `ψ` be a wavefunction on ordered tuples of `N` configurations,
not identically zero, such that each relabeling `x ↦ x ∘ σ` multiplies it by a phase `c σ`
(the same for every tuple). Then `ψ` is symmetric or antisymmetric under every relabeling. -/
theorem exchange_symmetric_or_antisymmetric {n : Type*} {N : ℕ} {ψ : (Fin N → n) → ℂ}
    (hψ : ∃ x₀, ψ x₀ ≠ 0) (hex : ∀ σ : Perm (Fin N), ∃ c : ℂ, ∀ x, ψ (x ∘ σ) = c * ψ x) :
    (∀ σ : Perm (Fin N), ∀ x, ψ (x ∘ σ) = ψ x) ∨
      (∀ σ : Perm (Fin N), ∀ x, ψ (x ∘ σ) = (Perm.sign σ : ℤ) * ψ x) := by
  obtain ⟨x₀, hx₀⟩ := hψ
  choose c hc using hex
  have hmul : ∀ σ τ : Perm (Fin N), c (σ * τ) = c σ * c τ := by
    intro σ τ
    have e1 := hc (σ * τ) x₀
    have e2 : ψ (x₀ ∘ ⇑(σ * τ)) = c τ * (c σ * ψ x₀) := by
      rw [show x₀ ∘ ⇑(σ * τ) = (x₀ ∘ σ) ∘ τ from rfl, hc τ, hc σ]
    exact mul_right_cancel₀ hx₀ (by rw [← e1, e2]; ring)
  have hone : c 1 = 1 := by
    have e := hc 1 x₀
    exact mul_right_cancel₀ hx₀ (by rw [one_mul, ← e]; rfl)
  let χ : Perm (Fin N) →* ℂ := ⟨⟨c, hone⟩, hmul⟩
  rcases monoidHom_perm_eq_one_or_sign χ with h | h
  · exact Or.inl fun σ x => by rw [hc, show c σ = χ σ from rfl, h, one_mul]
  · exact Or.inr fun σ x => by rw [hc, show c σ = χ σ from rfl, h]

end ISM

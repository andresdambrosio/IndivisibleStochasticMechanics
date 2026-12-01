/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.ForMathlib.Analysis.Stone

/-!
# The Cayley transform of a self-adjoint operator

Candidate for upstreaming to Mathlib. First step of von Neumann's proof of the spectral theorem
for unbounded self-adjoint operators (J. von Neumann, *Allgemeine Eigenwerttheorie
Hermitescher Funktionaloperatoren*, Math. Ann. 102, 49 (1930)): the Cayley transform

`U = (H - i)(H + i)⁻¹ = 1 - 2 (1 - i H)⁻¹`

turns a self-adjoint `H` into a unitary operator, to which the spectral theory of bounded
normal operators (Mathlib's continuous functional calculus) applies.

## Main results

* `IsSelfAdjoint.cayley_mem_unitary`: `U` is unitary.
* `IsSelfAdjoint.eq_zero_of_cayley_apply_eq`: `1` is not an eigenvalue of `U`.
* `IsSelfAdjoint.cayley_inverse`, `IsSelfAdjoint.exists_eq_sub_cayley`: the domain of `H` is the
  range of `1 - U`, and `H ((1 - U) y) = i (1 + U) y`, so `U` determines `H`.

The resolvent `(1 - i H)⁻¹` comes from `ForMathlib/Analysis/Stone.lean`.
-/

@[expose] public section

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : E →ₗ.[ℂ] E}

namespace IsSelfAdjoint

theorem re_I : (Complex.I).re = 0 := Complex.I_re
theorem re_neg_I : (-Complex.I).re = 0 := by simp

/-- `(1 - i H)⁻¹`. -/
noncomputable def cayleyR (hH : IsSelfAdjoint H) : E →L[ℂ] E :=
  resolventSA hH re_I Complex.I_ne_zero 1

theorem cayleyR_spec (hH : IsSelfAdjoint H) (y : E) :
    ∃ x : H.domain, hH.cayleyR y = x ∧ (x : E) - Complex.I • H x = y := by
  obtain ⟨x, hx, hy⟩ := subSmul_resolventAux hH re_I Complex.I_ne_zero one_pos y
  refine ⟨x, by rw [cayleyR, resolventSA_apply _ _ _ one_pos, hx], ?_⟩
  rw [← hy, subSmul_apply]; simp

/-- The **Cayley transform** `U = (H - i)(H + i)⁻¹ = 1 - 2 (1 - i H)⁻¹`. -/
noncomputable def cayley (hH : IsSelfAdjoint H) : E →L[ℂ] E := 1 - (2 : ℂ) • hH.cayleyR

/-- `‖x + i H x‖ = ‖x - i H x‖`. -/
theorem norm_add_I_smul (hH : IsSelfAdjoint H) (x : H.domain) :
    ‖(x : E) + Complex.I • H x‖ = ‖(x : E) - Complex.I • H x‖ := by
  have hre : RCLike.re ⟪(x : E), Complex.I • H x⟫_ℂ = 0 := by
    rw [inner_smul_right]
    have := hH.inner_map_self_im x
    simp [this]
  have h1 := norm_add_sq (𝕜 := ℂ) (x : E) (Complex.I • H x)
  have h2 := norm_sub_sq (𝕜 := ℂ) (x : E) (Complex.I • H x)
  rw [hre, mul_zero, add_zero] at h1
  rw [hre, mul_zero, sub_zero] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1.trans h2.symm)

theorem cayley_apply_sub (hH : IsSelfAdjoint H) (x : H.domain) :
    hH.cayley ((x : E) - Complex.I • H x) = -((x : E) + Complex.I • H x) := by
  obtain ⟨x', hx', hy⟩ := hH.cayleyR_spec ((x : E) - Complex.I • H x)
  have hinj := (bijective_subSmul hH re_I Complex.I_ne_zero one_pos).1
  have : x' = x := hinj (by simp only [subSmul_apply]; simpa using hy)
  subst this
  simp only [cayley, sub_apply, one_apply_eq_self, smul_apply, hx']
  module

theorem surjective_cayley (hH : IsSelfAdjoint H) : Function.Surjective hH.cayley := by
  intro z
  obtain ⟨x, hx⟩ := (bijective_subSmul hH re_neg_I (neg_ne_zero.mpr Complex.I_ne_zero)
    one_pos).2 (-z)
  refine ⟨(x : E) - Complex.I • H x, ?_⟩
  rw [hH.cayley_apply_sub, ← neg_neg z, ← hx, subSmul_apply]
  simp

theorem norm_cayley_apply (hH : IsSelfAdjoint H) (y : E) : ‖hH.cayley y‖ = ‖y‖ := by
  obtain ⟨x, -, hy⟩ := hH.cayleyR_spec y
  rw [← hy, hH.cayley_apply_sub, norm_neg, hH.norm_add_I_smul]

/-- **The Cayley transform of a self-adjoint operator is unitary.** -/
theorem cayley_mem_unitary (hH : IsSelfAdjoint H) : hH.cayley ∈ unitary (E →L[ℂ] E) := by
  set U := hH.cayley
  have h1 : star U * U = 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).mp hH.norm_cayley_apply
  refine ⟨h1, ?_⟩
  ext z
  obtain ⟨w, rfl⟩ := hH.surjective_cayley z
  change U (star U (U w)) = U w
  rw [← mul_apply_eq_comp (star U) U, h1, one_apply_eq_self]

/-- `1` is not an eigenvalue of the Cayley transform. -/
theorem eq_zero_of_cayley_apply_eq (hH : IsSelfAdjoint H) {y : E} (h : hH.cayley y = y) :
    y = 0 := by
  obtain ⟨x, hx, hy⟩ := hH.cayleyR_spec y
  have h2 : (2 : ℂ) • hH.cayleyR y = 0 := by
    have : y - (2 : ℂ) • hH.cayleyR y = y := by simpa [cayley] using h
    simpa using this
  have hx0 : (x : E) = 0 := by
    rw [← hx]; simpa using h2
  rw [← hy, hx0]
  have : x = 0 := Subtype.ext hx0
  simp [this]

/-- `(1 - U) y = 2 (1 - i H)⁻¹ y` lies in the domain and `H ((1 - U) y) = i (1 + U) y`:
the Cayley transform determines `H`. -/
theorem cayley_inverse (hH : IsSelfAdjoint H) (y : E) :
    ∃ x : H.domain, (x : E) = y - hH.cayley y ∧ H x = Complex.I • (y + hH.cayley y) := by
  obtain ⟨x, hx, hy⟩ := hH.cayleyR_spec y
  refine ⟨(2 : ℂ) • x, ?_, ?_⟩
  · have hU : hH.cayley y = y - (2 : ℂ) • (x : E) := by
      simp only [cayley, sub_apply, one_apply_eq_self, smul_apply, hx]
    rw [hU, Submodule.coe_smul]; abel
  · rw [LinearPMap.map_smul]
    have hU : hH.cayley y = y - (2 : ℂ) • (x : E) := by
      simp only [cayley, sub_apply, one_apply_eq_self, smul_apply, hx]
    rw [hU]
    have e : Complex.I • (y + (y - (2 : ℂ) • (x : E))) =
        (-(2 : ℂ) * (Complex.I * Complex.I)) • H x := by
      rw [← hy]; module
    rw [e, Complex.I_mul_I]; module

/-- Every vector of the domain of `H` is of the form `(1 - U) y`. -/
theorem exists_eq_sub_cayley (hH : IsSelfAdjoint H) (x : H.domain) :
    ∃ y : E, (x : E) = y - hH.cayley y := by
  refine ⟨(2 : ℂ)⁻¹ • ((x : E) - Complex.I • H x), ?_⟩
  rw [map_smul, hH.cayley_apply_sub]
  module

end IsSelfAdjoint

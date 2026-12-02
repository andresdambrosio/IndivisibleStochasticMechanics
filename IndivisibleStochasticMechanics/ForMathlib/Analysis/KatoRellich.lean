/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.ForMathlib.Analysis.Stone

/-!
# The Kato–Rellich theorem

Candidate for upstreaming to Mathlib.

* **Basic criterion for self-adjointness** (`LinearPMap.isSelfAdjoint_of_surjective`): a densely
  defined symmetric operator `T` such that `μ - i T` and `μ + i T` are onto for some `μ > 0` is
  self-adjoint (equivalently `T ∓ iμ` onto; compare Reed–Simon I, Thm. VIII.3).
* **Kato–Rellich** (`LinearPMap.isSelfAdjoint_add`): if `A` is self-adjoint, `B` is symmetric
  with `dom A ⊆ dom B` and `‖B x‖ ≤ a ‖A x‖ + b ‖x‖` with `a < 1`, then `A + B` is self-adjoint
  on `dom A`. For `μ` large, `B (μ - c A)⁻¹` has norm `≤ a + b / μ < 1`, so
  `μ - c (A + B) = (1 - c B (μ - c A)⁻¹)(μ - c A)` is onto by the Neumann series
  (`Units.oneSub`).

## References

* T. Kato, *Fundamental properties of Hamiltonian operators of Schrödinger type*,
  Trans. Amer. Math. Soc. 70 (1951), 195–211.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II*, Thm. X.12.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace LinearPMap

/-- **Basic criterion for self-adjointness**: a densely defined symmetric operator with
`μ - i T` and `μ + i T` onto (for some `μ > 0`) is self-adjoint. -/
theorem isSelfAdjoint_of_surjective {T : E →ₗ.[ℂ] E} (hdense : Dense (T.domain : Set E))
    (hsym : ∀ x y : T.domain, ⟪T x, (y : E)⟫_ℂ = ⟪(x : E), T y⟫_ℂ) {μ : ℝ}
    (hp : Function.Surjective (IsSelfAdjoint.subSmul T Complex.I μ))
    (hm : Function.Surjective (IsSelfAdjoint.subSmul T (-Complex.I) μ)) :
    IsSelfAdjoint T := by
  rw [isSelfAdjoint_def]
  refine LinearPMap.ext ?_ fun x hf hg =>
    LinearPMap.adjoint_apply_eq hdense ⟨x, hf⟩ fun v => hsym ⟨x, hg⟩ v
  ext y
  constructor
  · intro hy
    set w := T† ⟨y, hy⟩
    have hw : ∀ v : T.domain, ⟪w, (v : E)⟫_ℂ = ⟪y, T v⟫_ℂ :=
      fun v => LinearPMap.adjoint_isFormalAdjoint hdense ⟨y, hy⟩ v
    obtain ⟨x, hx⟩ := hm ((μ : ℂ) • y + Complex.I • w)
    obtain ⟨v, hv⟩ := hp (y - x)
    rw [IsSelfAdjoint.subSmul_apply] at hx hv
    have key : ⟪y - (x : E), y - x⟫_ℂ = 0 := by
      have h1 : ⟪(μ : ℂ) • (x : E) - -Complex.I • T x, (v : E)⟫_ℂ =
          ⟪(μ : ℂ) • y + Complex.I • w, (v : E)⟫_ℂ := by rw [hx]
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_left, Complex.conj_ofReal, hw v, hsym x v] at h1
      have hc : (starRingEnd ℂ) (-Complex.I) = Complex.I := by simp
      rw [hc, Complex.conj_I] at h1
      nth_rewrite 2 [← hv]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_left, inner_sub_left]
      linear_combination -h1
    rw [inner_self_eq_zero, sub_eq_zero] at key
    rw [key]; exact x.2
  · intro hy
    exact LinearPMap.mem_adjoint_domain_of_exists y ⟨_, fun v => (hsym ⟨y, hy⟩ v)⟩

/-- For self-adjoint `A` and `|c| = 1` purely imaginary, `‖A x‖ ≤ ‖μ x - c A x‖`. -/
theorem norm_map_le_subSmul {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) {c : ℂ} (hc : c.re = 0)
    (hc1 : ‖c‖ = 1) (μ : ℝ) (x : A.domain) :
    ‖A x‖ ≤ ‖IsSelfAdjoint.subSmul A c μ x‖ := by
  rw [IsSelfAdjoint.subSmul_apply]
  have hre : RCLike.re ⟪(μ : ℂ) • (x : E), c • A x⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right]
    have := hA.inner_map_self_im x
    simp [hc, this]
  have hsq := norm_sub_sq (𝕜 := ℂ) ((μ : ℂ) • (x : E)) (c • A x)
  rw [hre, mul_zero, sub_zero, norm_smul c, hc1, one_mul] at hsq
  have : ‖A x‖ ^ 2 ≤ ‖(μ : ℂ) • (x : E) - c • A x‖ ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg ‖(μ : ℂ) • (x : E)‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-- The key step of Kato–Rellich: `μ - c (A + B)` is onto for `μ` large. -/
theorem surjective_subSmul_add {A B : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hdom : A.domain ≤ B.domain) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hbound : ∀ x : A.domain, ‖B ⟨x, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : E)‖)
    {c : ℂ} (hc : c.re = 0) (hc1 : ‖c‖ = 1) {μ : ℝ} (hμ : 0 < μ) (hq : a + b / μ < 1) :
    Function.Surjective (IsSelfAdjoint.subSmul (A + B) c μ) := by
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc1; exact zero_ne_one hc1
  set e := LinearEquiv.ofBijective _ (hA.bijective_subSmul hc hc0 hμ)
  have he : ∀ w, IsSelfAdjoint.subSmul A c μ (e.symm w) = w := fun w => e.apply_symm_apply w
  have hnorm : ∀ w, ‖B ⟨e.symm w, hdom (e.symm w).2⟩‖ ≤ (a + b / μ) * ‖w‖ := fun w => by
    have h1 := norm_map_le_subSmul hA hc hc1 μ (e.symm w)
    have h2 := hA.mul_norm_le hc hμ.le (e.symm w)
    rw [← IsSelfAdjoint.subSmul_apply, he] at h2
    rw [he] at h1
    calc _ ≤ a * ‖A (e.symm w)‖ + b * ‖((e.symm w : A.domain) : E)‖ := hbound _
      _ ≤ a * ‖w‖ + b * (‖w‖ / μ) := by
          gcongr; rw [le_div_iff₀ hμ, mul_comm]; exact h2
      _ = (a + b / μ) * ‖w‖ := by ring
  let K₀ : E →ₗ[ℂ] E := c • (B.toFun ∘ₗ Submodule.inclusion hdom ∘ₗ e.symm.toLinearMap)
  have hK₀ : ∀ w, K₀ w = c • B ⟨e.symm w, hdom (e.symm w).2⟩ := fun w => rfl
  let K : E →L[ℂ] E := K₀.mkContinuous (a + b / μ) fun w => by
    rw [hK₀, norm_smul, hc1, one_mul]; exact hnorm w
  have hK : ‖K‖ < 1 := lt_of_le_of_lt
    (LinearMap.mkContinuous_norm_le _ (by positivity) _) hq
  set u := Units.oneSub K hK
  intro z
  set w := ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) z
  refine ⟨⟨e.symm w, (e.symm w).2, hdom (e.symm w).2⟩, ?_⟩
  have hw : w - K w = z := by
    have := congrArg (fun T : E →L[ℂ] E => T z) u.mul_inv
    simpa [u, Units.val_oneSub, sub_apply] using this
  have hKw : K w = c • B ⟨e.symm w, hdom (e.symm w).2⟩ := rfl
  calc _ = IsSelfAdjoint.subSmul A c μ (e.symm w) - K w := by
        rw [IsSelfAdjoint.subSmul_apply, hKw, IsSelfAdjoint.subSmul_apply,
          LinearPMap.add_apply, smul_add, ← sub_sub]
    _ = z := by rw [he, hw]

/-- **The Kato–Rellich theorem**: if `A` is self-adjoint and `B` is symmetric with
`dom A ⊆ dom B` and `‖B x‖ ≤ a ‖A x‖ + b ‖x‖` for some `a < 1`, then `A + B` is self-adjoint
(on `dom A`). -/
theorem isSelfAdjoint_add {A B : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hB : ∀ x y : B.domain, ⟪B x, (y : E)⟫_ℂ = ⟪(x : E), B y⟫_ℂ)
    (hdom : A.domain ≤ B.domain) {a b : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hb0 : 0 ≤ b)
    (hbound : ∀ x : A.domain, ‖B ⟨x, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : E)‖) :
    IsSelfAdjoint (A + B) := by
  have hD : (A + B).domain = A.domain := by rw [LinearPMap.add_domain]; exact inf_eq_left.mpr hdom
  set μ : ℝ := 2 * b / (1 - a) + 1
  have hμ : 0 < μ := by positivity
  have hq : a + b / μ < 1 := by
    have h1 : b / μ ≤ (1 - a) / 2 := by
      rw [div_le_iff₀ hμ]
      have : (1 - a) / 2 * μ = b + (1 - a) / 2 := by
        simp only [μ]; field_simp
      rw [this]; linarith
    linarith
  refine isSelfAdjoint_of_surjective (by rw [hD]; exact hA.dense_domain) ?_
    (surjective_subSmul_add hA hdom ha0 hb0 hbound Complex.I_re (by simp) hμ hq)
    (surjective_subSmul_add hA hdom ha0 hb0 hbound (by simp) (by simp) hμ hq)
  intro x y
  rw [LinearPMap.add_apply, LinearPMap.add_apply, inner_add_left, inner_add_right,
    hA.inner_map_eq ⟨x, x.2.1⟩ ⟨y, y.2.1⟩, hB ⟨x, x.2.2⟩ ⟨y, y.2.2⟩]

end LinearPMap

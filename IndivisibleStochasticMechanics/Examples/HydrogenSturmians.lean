/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.HydrogenNegative

/-!
# Reduction to Coulomb Sturmians at fixed scale

The angular count is unconditional. The final classification needs a total family
of tests at every positive scale. See chapter 16 and McCoy–Caprio (arXiv:1605.04994).
No existence of this family is assumed by the virial or discreteness theorems.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped FourierTransform InnerProductSpace SchwartzMap Laplacian
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝓛" => Lp ℂ 2 (volume : Measure ℝ³)

namespace ISM.Hydrogen



/-- Angular momentum ℓ < n and 2ℓ+1 possible orientations. -/
abbrev Shell (n : ℕ) := Σ l : Fin n, Fin (2 * l.val + 1)

theorem card_shell (n : ℕ) : Fintype.card (Shell n) = n ^ 2 := by
  simp only [Shell, Fintype.card_sigma, Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring


namespace Radial
open Polynomial

/-- Generalized Laguerre coefficients, normalized by the value 1 at zero. -/
def coeff (α k : ℕ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => (j - (k : ℚ)) * coeff α k j / ((j + 1 : ℚ) * (j + 1 + α))

theorem support (α k j : ℕ) : coeff α k j ≠ 0 ↔ j ≤ k := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    have hp : (0 : ℚ) < (j + 1 : ℚ) * (j + 1 + α) := by positivity
    rw [coeff, ne_eq, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, Nat.cast_inj]
    simp only [hp.ne', or_false, not_or, ← ne_eq, ih]
    omega

noncomputable def series (α k : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (k + 1), monomial j (coeff α k j)

theorem series_coeff (α k j : ℕ) : (series α k).coeff j = coeff α k j := by
  simp only [series, finsetSum_coeff, coeff_monomial]
  by_cases h : j ≤ k
  · simp [Finsupp.single_apply, Finset.mem_range, h]
  · have hz : coeff α k j = 0 := not_not.mp (mt (support α k j).mp h)
    simp [Finsupp.single_apply, Finset.mem_range, h, hz]

theorem degree (α k : ℕ) : (series α k).natDegree = k := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [series_coeff]
    exact not_not.mp (mt (support α k j).mp (not_le.mpr hj))
  · apply le_natDegree_of_ne_zero
    rw [series_coeff]
    exact (support α k k).mpr le_rfl

theorem equation (α k : ℕ) :
    let p := series α k
    derivative (X * derivative p) + C (α : ℚ) * derivative p + C (k : ℚ) * p =
      X * derivative p := by
  intro p
  ext j
  have he : (X * derivative p).coeff j = j * p.coeff j := by
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul, coeff_derivative, mul_comm]; push_cast; ring
  rw [coeff_add, coeff_add, coeff_derivative, coeff_X_mul, coeff_derivative, coeff_C_mul,
    coeff_derivative, coeff_C_mul, he]
  simp only [p, series_coeff]
  rw [coeff]
  have h1 : (0 : ℚ) < j + 1 := by positivity
  have h2 : (0 : ℚ) < j + 1 + α := by positivity
  field_simp
  ring

end Radial

namespace Model
variable {κ : ℝ} (M : Model κ)

/-- For scale a, the tests solve the Coulomb equation with coupling an.
The dual is the test divided by radius. Only the pairing properties are needed. -/
structure Sturmians (a : ℝ) where
  test : ∀ n : ℕ, Shell n → M.H.domain
  dual : ∀ n : ℕ, Shell n → 𝓛
  equation : ∀ n i, M.shift (-(a ^ 2 / 2)) (test n i) =
    ((a * n - κ : ℝ) : ℂ) • dual n i
  normalized : ∀ n (i j : Shell n),
    ⟪dual n i, (test n j : 𝓛)⟫_ℂ = if i = j then 1 else 0
  total : ∀ f : 𝓛, (∀ n i, ⟪dual n i, f⟫_ℂ = 0) → f = 0

namespace Sturmians
variable {M} {a : ℝ} (S : M.Sturmians a)

theorem vanish (n : ℕ) (i : Shell n) (hne : a * n ≠ κ)
    (f : LinearMap.ker (M.shift (-(a ^ 2 / 2)))) :
    ⟪S.dual n i, (f.val : 𝓛)⟫_ℂ = 0 := by
  have h := M.sa.inner_map_eq (S.test n i) f.val
  have hf := f.property
  rw [LinearMap.mem_ker, shift_apply, sub_eq_zero] at hf
  have he := S.equation n i
  rw [shift_apply, sub_eq_iff_eq_add] at he
  rw [he, hf, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
    Complex.conj_ofReal, inner_smul_right, add_eq_right] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast sub_ne_zero.mpr hne)

include S in
theorem quantized (hκ : 0 < κ) (ha : 0 < a)
    (hs : ¬ Function.Bijective (M.shift (-(a ^ 2 / 2)))) :
    ∃ n : ℕ, 0 < n ∧ a * n = κ := by
  obtain ⟨f, hne, hf⟩ := (M.negative_spectrum hκ (by simp; positivity :
    -(a ^ 2 / 2) < 0)).mp hs
  have h : f ∈ LinearMap.ker (M.shift (-(a ^ 2 / 2))) := by
    rw [LinearMap.mem_ker, shift_apply, hf, sub_self]
  by_contra! hn
  apply hne
  refine S.total f (fun n i => S.vanish n i (hn n ?_) ⟨f, h⟩)
  exact Nat.zero_lt_of_lt i.1.isLt

noncomputable def coefficients (n : ℕ) :
    LinearMap.ker (M.shift (-(a ^ 2 / 2))) →ₗ[ℂ] (Shell n → ℂ) where
  toFun f i := ⟪S.dual n i, (f.val : 𝓛)⟫_ℂ
  map_add' _ _ := funext fun _ => inner_add_right _ _ _
  map_smul' _ _ := funext fun _ => inner_smul_right _ _ _

theorem coefficients_bijective (ha : 0 < a) {n : ℕ} (hn : a * n = κ) :
    Function.Bijective (S.coefficients n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    refine Subtype.ext (Subtype.ext (S.total f.val fun m i => ?_))
    by_cases h : m = n
    · subst m
      exact congrFun hf i
    · apply S.vanish m i _ f
      rw [← hn]
      exact fun he => h (Nat.cast_injective (mul_left_cancel₀ ha.ne' he))
  · intro c
    have hm : ∀ i, S.test n i ∈ LinearMap.ker (M.shift (-(a ^ 2 / 2))) := by
      intro i
      rw [LinearMap.mem_ker, S.equation, hn, sub_self, Complex.ofReal_zero, zero_smul]
    let t := fun i => (⟨S.test n i, hm i⟩ : LinearMap.ker (M.shift (-(a ^ 2 / 2))))
    refine ⟨∑ i, c i • t i, ?_⟩
    rw [map_sum]
    ext i
    simp [Finset.sum_apply, coefficients, t, inner_smul_right, S.normalized]

include S in
theorem multiplicity (ha : 0 < a) {n : ℕ} (hn : a * n = κ) :
    Module.finrank ℂ (LinearMap.ker (M.shift (-(a ^ 2 / 2)))) = n ^ 2 := by
  rw [(LinearEquiv.ofBijective _ (S.coefficients_bijective ha hn)).finrank_eq]
  exact (Module.finrank_fintype_fun_eq_card ℂ).trans (card_shell n)

end Sturmians

/-- Conditional on construction of the scaled test families, with no spectral
hypotheses. The nonnegative half and all Bohr inclusions are unconditional. -/
theorem classification (hκ : 0 < κ) (tests : ∀ a : ℝ, 0 < a → Nonempty (M.Sturmians a))
    (E : ℝ) :
    (¬ Function.Bijective (M.shift E) ↔
      0 ≤ E ∨ ∃ n : ℕ, 0 < n ∧ E = -(κ ^ 2 / (2 * n ^ 2))) ∧
    (∀ n : ℕ, 0 < n → E = -(κ ^ 2 / (2 * n ^ 2)) →
      Module.finrank ℂ (LinearMap.ker (M.shift E)) = n ^ 2) := by
  have he : ∀ n : ℕ, 0 < n → -((κ / n) ^ 2 / 2) = -(κ ^ 2 / (2 * n ^ 2)) := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨⟨fun hs => ?_, ?_⟩, ?_⟩
  · by_cases hE : 0 ≤ E
    · exact Or.inl hE
    right
    let a := Real.sqrt (-2 * E)
    have hp : 0 < -2 * E := by linarith
    have ha : 0 < a := Real.sqrt_pos.mpr hp
    have hx : E = -(a ^ 2 / 2) := by unfold a; rw [Real.sq_sqrt hp.le]; ring
    obtain ⟨S⟩ := tests a ha
    rw [hx] at hs
    obtain ⟨n, hn, h⟩ := S.quantized hκ ha hs
    refine ⟨n, hn, ?_⟩
    rw [hx, ← he n hn, ← (eq_div_iff (by positivity : (n : ℝ) ≠ 0)).mpr h]
  · rintro (h | ⟨n, hn, rfl⟩) hb
    · exact (M.continuous_spectrum hκ h).2.2 hb.2
    · exact M.bohr hκ hn hb.1
  · rintro n hn rfl
    have ha : 0 < κ / n := by positivity
    obtain ⟨S⟩ := tests _ ha
    rw [← he n hn]
    exact S.multiplicity ha (div_mul_cancel₀ _ (by positivity))

end Model
end ISM.Hydrogen

/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.HydrogenSpectrum

/-!
# Residual exclusion for the Coulomb Hamiltonian

A quantitative converse to a Weyl sequence below the ground energy (chapter 16).
-/

@[expose] public section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap Laplacian
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
namespace ISM.Hydrogen

theorem exists_hydrogen_residual_bound (κ : ℝ) :
    ∃ H₀ H : Lp ℂ 2 (volume : Measure ℝ³) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ³),
      IsSelfAdjoint H₀ ∧
      (∀ φ : 𝓢(ℝ³, ℂ), ∃ h : φ.toLp 2 (volume : Measure ℝ³) ∈ H₀.domain,
        H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ =
          (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure ℝ³)) ∧
      IsSelfAdjoint H ∧ (∀ ψ, ψ ∈ H.domain ↔ ψ ∈ H₀.domain) ∧
      (∀ ψ (h : ψ ∈ H.domain) (h0 : ψ ∈ H₀.domain),
        H ⟨ψ, h⟩ =ᵐ[volume] fun x => H₀ ⟨ψ, h0⟩ x - ((κ / ‖x‖ : ℝ) : ℂ) * ψ x) ∧
      ∀ E : ℝ, ∀ ψ (h : ψ ∈ H.domain), ‖ψ‖ = 1 →
        -(κ ^ 2 / 2) - E ≤ ‖H ⟨ψ, h⟩ - (E : ℂ) • ψ‖ := by
  obtain ⟨H₀, H, h0, hs, hH, hd, ha, hb⟩ := exists_hydrogen_lower_bound κ
  refine ⟨H₀, H, h0, hs, hH, hd, ha, fun E ψ h hn => ?_⟩
  have hl := hb ψ h
  have hu := (Complex.re_le_norm ⟪ψ, H ⟨ψ, h⟩ - (E : ℂ) • ψ⟫_ℂ).trans
    (norm_inner_le_norm _ _)
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn] at hu
  simp at hu ⊢
  rw [hn] at hl
  linarith

end ISM.Hydrogen

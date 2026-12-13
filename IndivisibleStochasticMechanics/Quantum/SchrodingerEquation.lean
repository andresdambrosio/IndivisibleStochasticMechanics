/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Hamiltonian

/-!
# Where the Schrödinger equation comes from

In Barandes' stochastic-quantum correspondence, every indivisible process has a Born
representation `Γ(t)ᵢⱼ = |Θ(t)ᵢⱼ|²` by a family of unitaries `Θ(t)` (arXiv:2302.10778), and
nothing forces that family to be a group. A Hamiltonian appears exactly when it is: here we
show that if `Θ` is a **continuous one-parameter group** of unitaries,
`Θ(s + t) = Θ(s) Θ(t)`, then `Θ(t) = e^{-itH}` for a Hermitian `H`, so `i dΘ/dt = H Θ`: the
Schrödinger equation (`ISM.exists_isHermitian_eq_hamiltonianEvolution`). The process is then
the Hamiltonian process of `H` (`ISM.exists_isHermitian_forall_normSq_eq_Γ`), and by
`Quantum/Identifiability` and `Quantum/IdentifiabilityLevels` its `Γ(t)` fixes a generic `H`
up to gauge, shift and `H ↦ -H̄`.

So the principle that selects `Γ(t)` among indivisible processes, in this reading, is time
homogeneity of the Born representation: a continuous group law for `Θ`. That law is not a law
for `Γ` (`Examples/FieldReversal`: no autonomous law for `Γ` exists). Why nature should be time
homogeneous in this sense is a foundational question we do not settle (Stage III).

The proof, in finite dimensions:

* `∫₀^δ Θ` is close to `δ · 1`, so invertible for small `δ`, and
  `Θ(t) ∫₀^δ Θ = ∫_t^{t+δ} Θ`; hence `Θ` is differentiable with `Θ' = Θ A`;
* `Θ(t) e^{-tA}` has zero derivative, so `Θ(t) = e^{tA}`
  (`ISM.exists_eq_exp_of_continuous`);
* unitarity gives `e^{tA†} = Θ(t)† = Θ(-t) = e^{-tA}`, and differentiating at `0`, `A† = -A`;
  so `H = iA` is Hermitian.

That continuous one-parameter groups of matrices are exponentials is classical (von Neumann,
Math. Z. 30, 3 (1929)); in infinite dimensions it is Stone's theorem (Ann. Math. 33, 643 (1932);
`ForMathlib/Analysis/Stone`). The formalization and the reading as an answer to "what selects
`Γ(t)`" are ours.

## Main results

* `ISM.exists_eq_exp_of_continuous`: a continuous one-parameter group of matrices is `e^{tA}`.
* `ISM.exists_isHermitian_eq_hamiltonianEvolution`: if moreover it is unitary, it is
  `e^{-itH}` with `H` Hermitian.
* `ISM.exists_isHermitian_forall_normSq_eq_Γ`: a process with such a Born representation is
  the process of a Hamiltonian.
-/

@[expose] public section

open Matrix Complex NormedSpace Filter Topology

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Norms.Operator in
/-- **A continuous one-parameter group of matrices is an exponential**: `Θ(t) = e^{tA}`, and
`Θ' = Θ A`. -/
theorem exists_eq_exp_of_continuous {Θ : ℝ → Matrix n n ℂ} (hc : Continuous Θ)
    (h0 : Θ 0 = 1) (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t) :
    ∃ A : Matrix n n ℂ, (∀ t, HasDerivAt Θ (Θ t * A) t) ∧ ∀ t : ℝ, Θ t = exp (t • A) := by
  set F : ℝ → Matrix n n ℂ := fun t => ∫ s in (0 : ℝ)..t, Θ s with hF
  have hFd : ∀ t, HasDerivAt F (Θ t) t := fun t =>
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  -- A small `δ` with `δ⁻¹ F δ` invertible.
  have hslope := (hasDerivAt_iff_tendsto_slope.1 (hFd 0))
  rw [h0] at hslope
  obtain ⟨δ, hδu, hδ0⟩ := ((hslope.eventually
    (Units.isOpen.mem_nhds (isUnit_one (M := Matrix n n ℂ)))).and
      self_mem_nhdsWithin).exists
  obtain ⟨u, hu⟩ := hδu
  set v : Matrix n n ℂ := ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) with hv
  have hF0 : F 0 = 0 := by simp [hF]
  have hsl : slope F 0 δ = δ⁻¹ • F δ := by
    rw [slope_def_module, hF0, sub_zero, sub_zero]
  -- `Θ t (δ⁻¹ F δ) = δ⁻¹ (F (t + δ) - F t)`.
  have hint : ∀ t, Θ t * F δ = F (t + δ) - F t := by
    intro t
    have e1 : Θ t * F δ = ∫ s in (0 : ℝ)..δ, Θ (t + s) := by
      simp only [hF]
      have := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (Θ t)).intervalIntegral_comp_comm
        (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 δ)
      simp only [ContinuousLinearMap.mul_apply'] at this
      rw [← this]
      simp only [hadd]
    rw [e1, intervalIntegral.integral_comp_add_left (fun s => Θ s) t, add_zero]
    simp only [hF]
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 (t + δ))
      (hc.intervalIntegrable 0 t)]
  have hΘ : ∀ t, Θ t = δ⁻¹ • (F (t + δ) - F t) * v := by
    intro t
    have : Θ t * (u : Matrix n n ℂ) = δ⁻¹ • (F (t + δ) - F t) := by
      rw [hu, hsl, Matrix.mul_smul, hint]
    rw [← this, mul_assoc, hv, Units.mul_inv, mul_one]
  set A : Matrix n n ℂ := δ⁻¹ • (Θ δ - 1) * v with hA
  have hder : ∀ t, HasDerivAt Θ (Θ t * A) t := by
    intro t
    have h1 : HasDerivAt (fun s => F (s + δ)) (Θ (t + δ)) t :=
      (hFd (t + δ)).comp_add_const t δ
    have h2 := ((h1.sub (hFd t)).const_smul δ⁻¹).mul_const v
    have e : δ⁻¹ • (Θ (t + δ) - Θ t) * v = Θ t * A := by
      rw [hA, hadd, ← mul_sub_one, ← Matrix.mul_smul, mul_assoc]
    rw [e] at h2
    have hfun : Θ = fun y => (δ⁻¹ • ((fun s => F (s + δ)) - F)) y * v := funext hΘ
    rw [← hfun] at h2
    exact h2
  refine ⟨A, hder, fun t => ?_⟩
  -- `Θ s e^{-sA}` is constant.
  set K : ℝ → Matrix n n ℂ := fun s => Θ s * exp ((-s) • A) with hK
  have hKd : ∀ s, HasDerivAt K 0 s := by
    intro s
    have he : HasDerivAt (fun r : ℝ => exp ((-r) • A)) (-(exp ((-s) • A) * A)) s := by
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (-s)).scomp s (hasDerivAt_neg s)
      simp only [Function.comp_def, neg_smul, one_smul] at h ⊢
      exact h
    have := (hder s).mul he
    have hcomm : A * exp ((-s) • A) = exp ((-s) • A) * A :=
      (Commute.exp_right ((Commute.refl A).smul_right (-s))).eq
    refine this.congr_deriv ?_
    rw [mul_neg, mul_assoc, hcomm, add_neg_cancel]
  have hKc : K t = K 0 := is_const_of_deriv_eq_zero
    (fun s => (hKd s).differentiableAt) (fun s => (hKd s).deriv) t 0
  have hK0 : K 0 = 1 := by simp [hK, h0]
  have hexp : exp ((-t) • A) * exp (t • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left (-t)).smul_right t),
      neg_smul, neg_add_cancel, NormedSpace.exp_zero]
  calc Θ t = Θ t * (exp ((-t) • A) * exp (t • A)) := by rw [hexp, mul_one]
    _ = K t * exp (t • A) := by rw [hK, mul_assoc]
    _ = exp (t • A) := by rw [hKc, hK0, one_mul]

open scoped Norms.Operator in
/-- **The Schrödinger equation from a continuous group.** A continuous one-parameter group of
unitary matrices is `e^{-itH}` for a Hermitian `H`. -/
theorem exists_isHermitian_eq_hamiltonianEvolution {Θ : ℝ → Matrix n n ℂ} (hc : Continuous Θ)
    (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t) (hU : ∀ t, Θ t ∈ unitaryGroup n ℂ) :
    ∃ H : Matrix n n ℂ, H.IsHermitian ∧ ∀ t, Θ t = hamiltonianEvolution H t := by
  have h0 : Θ 0 = 1 := by
    have e := hadd 0 0
    rw [add_zero] at e
    have hu := mem_unitaryGroup_iff'.1 (hU 0)
    calc Θ 0 = star (Θ 0) * Θ 0 * Θ 0 := by rw [hu, one_mul]
      _ = star (Θ 0) * Θ 0 := by rw [mul_assoc, ← e]
      _ = 1 := hu
  obtain ⟨A, hder, hexp⟩ := exists_eq_exp_of_continuous hc h0 hadd
  have hskew : star A = -A := by
    -- `Θ(t)† = Θ(-t)`, so `exp(t A†) = exp(-t A)` for all `t`; differentiate at `0`.
    have hstar : ∀ t : ℝ, star (Θ t) = Θ (-t) := by
      intro t
      have h1 : Θ t * Θ (-t) = 1 := by rw [← hadd, add_neg_cancel, h0]
      calc star (Θ t) = star (Θ t) * (Θ t * Θ (-t)) := by rw [h1, mul_one]
        _ = Θ (-t) := by rw [← mul_assoc, mem_unitaryGroup_iff'.1 (hU t), one_mul]
    have hfun : (fun t : ℝ => exp (t • star A)) = fun t : ℝ => exp (t • (-A)) := by
      funext t
      have e := hstar t
      rw [hexp, hexp, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul,
        star_trivial, ← star_eq_conjTranspose, neg_smul, ← smul_neg] at e
      exact e
    have d1 : HasDerivAt (fun t : ℝ => exp (t • star A)) (exp ((0 : ℝ) • star A) * star A) 0 :=
      hasDerivAt_exp_smul_const _ _
    have d2 : HasDerivAt (fun t : ℝ => exp (t • (-A))) (exp ((0 : ℝ) • (-A)) * (-A)) 0 :=
      hasDerivAt_exp_smul_const _ _
    rw [hfun] at d1
    have := d1.unique d2
    simpa using this
  refine ⟨I • A, ?_, fun t => ?_⟩
  · rw [IsHermitian, conjTranspose_smul, ← star_eq_conjTranspose, hskew]
    simp
  · rw [hexp, hamiltonianEvolution, smul_smul]
    have : (-(t : ℂ) * I * I) = (t : ℂ) := by ring_nf; rw [I_sq]; ring
    rw [this, Complex.coe_smul]

/-- **A time-homogeneous Born representation is a Hamiltonian process.** If `Θ` is a continuous
one-parameter group of unitaries, the process `Γ(t)ᵢⱼ = |Θ(t)ᵢⱼ|²` is the process of a
Hermitian `H`. -/
theorem exists_isHermitian_forall_normSq_eq_Γ {Θ : ℝ → Matrix n n ℂ} (hc : Continuous Θ)
    (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t) (hU : ∀ t, Θ t ∈ unitaryGroup n ℂ) :
    ∃ (H : Matrix n n ℂ) (hH : H.IsHermitian),
      ∀ t i j, ‖Θ t i j‖ ^ 2 = (GenStochasticProcess.ofHamiltonian H hH).Γ t i j := by
  obtain ⟨H, hH, e⟩ := exists_isHermitian_eq_hamiltonianEvolution hc hadd hU
  exact ⟨H, hH, fun t i j => by rw [GenStochasticProcess.ofHamiltonian_Γ_apply, e]⟩

end ISM

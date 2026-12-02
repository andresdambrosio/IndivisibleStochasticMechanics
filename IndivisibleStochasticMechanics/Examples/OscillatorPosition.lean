/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.Oscillator
public import IndivisibleStochasticMechanics.Quantum.ContinuumBorn
public import IndivisibleStochasticMechanics.ForMathlib.Analysis.HermiteBasis

/-!
# The harmonic oscillator on `L²(ℝ)`

The oscillator in the position representation, in units where the oscillator length
`√(ħ / m ω)` is `1`. The Hermite functions (`hermiteBasis`, Gram–Schmidt of `xⁿ e^{-x²/2}`)
form a Hilbert basis of `L²(ℝ)`, so the diagonal construction of `Examples/Oscillator.lean`
applies: there is a self-adjoint `H` on `L²(ℝ)` with `H hₙ = ω (n + ½) hₙ`
(`ISM.exists_oscillator_position`).

For indivisible stochastic mechanics on the continuum, with configurations `x ∈ ℝ` and states
`φ_y` localized near each `y` (`ISM.localBornKernel`):

* the localized Born kernel `Γ(t)` is a Markov kernel at every time
  (`ISM.isMarkovKernel_oscillator_localBornKernel`);
* it is periodic with the classical period `2π / ω`
  (`ISM.oscillator_localBornKernel_periodic`), because `e^{-i T H} = -1` and Born
  probabilities do not see a global sign (`ISM.localBornKernel_neg`);
* after one period it is back to `Γ(0)`, which is **not** the identity on `ℝ`
  (`ISM.oscillator_localBornKernel_period`): the process returns to the initial spread of the
  localized states, never to exact positions.

`H` is the differential operator: every `p(x) e^{-x²/2}` is in its domain and
`H g = ω (-½ g'' + ½ x² g)` there (`ISM.exists_oscillator_position_oscDiff`), because the
Hermite functions are eigenfunctions of `-½ d²/dx² + ½ x²` (`hermiteBasis_eigenfunction`).

They also form a core: every `x` in the domain of `H` is a limit of functions `pₛ(x) e^{-x²/2}`
whose images converge to `H x`, so `H` is the closure of the differential operator on them
(same theorem, via `HilbertBasis.hasSum_eigen`).

## Not here

The equivalence with the number representation (Stone–von Neumann).

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
-/

@[expose] public section

namespace ISM

open MeasureTheory ProbabilityTheory

theorem bornMeasure_neg {X : Type*} [MeasurableSpace X] {μ : Measure X} (ψ : Lp ℂ 2 μ) :
    bornMeasure (-ψ) = bornMeasure ψ := by
  refine withDensity_congr_ae ?_
  filter_upwards [Lp.coeFn_neg ψ] with x hx
  rw [hx, Pi.neg_apply, eNorm_neg]

/-- Born probabilities do not see a global sign of the evolution. -/
theorem localBornKernel_neg {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} (V : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (φ : X → Lp ℂ 2 μ) (hφ : Continuous φ) :
    localBornKernel (-V) φ hφ = localBornKernel V φ hφ := by
  ext1 y
  rw [localBornKernel_apply, localBornKernel_apply, neg_apply,
    bornMeasure_neg]

/-- **The harmonic oscillator in the position representation**: on `L²(ℝ)` there is a
self-adjoint `H`, generating the unitary group diagonal in the Hermite functions, with
`H hₙ = ω (n + ½) hₙ`. -/
theorem exists_oscillator_position (ω : ℝ) :
    ∃ H : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      IsSelfAdjoint H ∧
      (hermiteBasis.diagGroup (oscEnergy ω)).generator = (-Complex.I) • H ∧
      ∀ n, ∃ hn : hermiteBasis n ∈ H.domain,
        H ⟨hermiteBasis n, hn⟩ = ((ω * (n + 1 / 2) : ℝ) : ℂ) • hermiteBasis n :=
  exists_oscillator hermiteBasis ω

variable (φ : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (hφ : Continuous φ)

/-- The oscillator's localized Born process on `ℝ` is a Markov kernel at every time. -/
theorem isMarkovKernel_oscillator_localBornKernel (ω t : ℝ) (h1 : ∀ y, ‖φ y‖ = 1) :
    IsMarkovKernel (localBornKernel (hermiteBasis.diagOp (oscEnergy ω) t) φ hφ) :=
  isMarkovKernel_localBornKernel (hermiteBasis.diagOp_mem_unitary _ _) hφ h1

/-- **The continuum oscillator process is periodic** with the classical period `2π / ω`. -/
theorem oscillator_localBornKernel_periodic {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    localBornKernel (hermiteBasis.diagOp (oscEnergy ω) (t + 2 * Real.pi / ω)) φ hφ =
      localBornKernel (hermiteBasis.diagOp (oscEnergy ω) t) φ hφ := by
  rw [oscillator_add_period hermiteBasis hω, localBornKernel_neg]

/-- After one period the process is back to `Γ(0)`, the spread of the localized states, which
is not the identity kernel on `ℝ`. -/
theorem oscillator_localBornKernel_period {ω : ℝ} (hω : 0 < ω) :
    localBornKernel (hermiteBasis.diagOp (oscEnergy ω) (2 * Real.pi / ω)) φ hφ =
        localBornKernel (hermiteBasis.diagOp (oscEnergy ω) 0) φ hφ ∧
      localBornKernel (hermiteBasis.diagOp (oscEnergy ω) (2 * Real.pi / ω)) φ hφ ≠
        Kernel.id := by
  have h := oscillator_localBornKernel_periodic φ hφ hω 0
  rw [zero_add] at h
  exact ⟨h, localBornKernel_ne_id (fun x => Real.volume_singleton) _ φ hφ⟩

open Polynomial in
/-- **The oscillator in the position representation is the differential operator**: the
self-adjoint `H` of `ISM.exists_oscillator_position` contains every `p(x) e^{-x²/2}` in its domain
and acts there as `ω (-½ d²/dx² + ½ x²)` (lengths in units of the oscillator length). -/
theorem exists_oscillator_position_oscDiff (ω : ℝ) :
    ∃ H : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      IsSelfAdjoint H ∧ (hermiteBasis.diagGroup (oscEnergy ω)).generator = (-Complex.I) • H ∧
      (∀ p : ℂ[X], ∃ hp : polyLp p ∈ H.domain,
        ⇑(H ⟨polyLp p, hp⟩) =ᵐ[volume] fun x => (ω : ℂ) * oscDiff (gPoly p) x) ∧
      ∀ x : H.domain, ∃ p : Finset ℕ → ℂ[X],
        Filter.Tendsto (fun s => polyLp (p s)) Filter.atTop (nhds (x : Lp ℂ 2 volume)) ∧
        Filter.Tendsto (fun s => (ω : ℂ) • polyLp (hermiteOp (p s))) Filter.atTop
          (nhds (H x)) := by
  obtain ⟨H, hsa, hgen, hev⟩ := exists_oscillator_position ω
  refine ⟨H, hsa, hgen, ?_⟩
  choose q hq hqn hqe hqc using exists_hermiteOp_eigen'
  let S : Submodule ℂ ℂ[X] :=
    { carrier := {p | ∃ hp : polyLp p ∈ H.domain,
        H ⟨polyLp p, hp⟩ = (ω : ℂ) • polyLp (hermiteOp p)}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        have hab : polyLp (a + b) ∈ H.domain := by rw [map_add]; exact add_mem ha hb
        refine ⟨hab, ?_⟩
        have e : (⟨polyLp (a + b), hab⟩ : H.domain) = ⟨polyLp a, ha⟩ + ⟨polyLp b, hb⟩ :=
          Subtype.ext (map_add _ _ _)
        rw [e, LinearPMap.map_add, ha', hb', map_add, map_add, smul_add]
      zero_mem' := ⟨by rw [map_zero]; exact zero_mem _, by
        have e : (⟨polyLp 0, by rw [map_zero]; exact zero_mem _⟩ : H.domain) = 0 :=
          Subtype.ext (map_zero _)
        rw [e, LinearPMap.map_zero, map_zero, map_zero, smul_zero]⟩
      smul_mem' := by
        rintro c a ⟨ha, ha'⟩
        have hca : polyLp (c • a) ∈ H.domain := by
          rw [map_smul]; exact Submodule.smul_mem _ c ha
        refine ⟨hca, ?_⟩
        have e : (⟨polyLp (c • a), hca⟩ : H.domain) = c • ⟨polyLp a, ha⟩ :=
          Subtype.ext (map_smul _ _ _)
        rw [e, LinearPMap.map_smul, ha', map_smul, map_smul, smul_comm] }
  have hqS : ∀ n, q n ∈ S := fun n => by
    obtain ⟨hn, hHn⟩ := hev n
    refine ⟨hqn n ▸ hn, ?_⟩
    have e : (⟨polyLp (q n), hqn n ▸ hn⟩ : H.domain) = ⟨hermiteBasis n, hn⟩ :=
      Subtype.ext (hqn n)
    rw [e, hHn, hqe n, map_smul, hqn n, smul_smul]
    congr 1
    push_cast; ring
  have hall : ∀ N, ∀ p ∈ degreeLT ℂ N, p ∈ S := by
    intro N
    induction N with
    | zero =>
      intro p hp
      have : p = 0 := by
        rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
        ext k; simpa using hp k (Nat.zero_le k)
      rw [this]; exact zero_mem S
    | succ N ih =>
      intro p hp
      set a := p.coeff N / (q N).coeff N
      have hr : p - a • q N ∈ degreeLT ℂ N := by
        have hqN := hq N
        rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp hqN ⊢
        intro k hk
        rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases hk.lt_or_eq with hk | hk
        · rw [hp k (by exact_mod_cast hk), hqN k (by exact_mod_cast hk), mul_zero, sub_zero]
        · rw [← show N = k by exact_mod_cast hk]
          simp only [a]; field_simp [hqc N]; ring
      have := add_mem (ih _ hr) (S.smul_mem a (hqS N))
      rwa [sub_add_cancel] at this
  have hS : ∀ p, p ∈ S := fun p => hall (p.natDegree + 1) p (mem_degreeLT.mpr
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _)))
  refine ⟨fun p => ?_, fun x => ?_⟩
  swap
  · have hb : ∀ i, ∃ hi : hermiteBasis i ∈ H.domain,
        H ⟨hermiteBasis i, hi⟩ = (oscEnergy ω i : ℂ) • hermiteBasis i := fun i => by
      obtain ⟨hi, h⟩ := hev i; exact ⟨hi, by rw [h, oscEnergy]⟩
    obtain ⟨h1, h2⟩ := hermiteBasis.hasSum_eigen (oscEnergy ω) hsa hb x
    set c : ℕ → ℂ := fun i => inner ℂ (hermiteBasis i) (x : Lp ℂ 2 volume)
    refine ⟨fun s => ∑ i ∈ s, c i • q i, ?_, ?_⟩
    · refine (h1 : Filter.Tendsto _ _ _).congr fun s => ?_
      simp [c, map_sum, map_smul, hqn]
    · refine (h2 : Filter.Tendsto _ _ _).congr fun s => ?_
      obtain ⟨hp, hHp⟩ := hS (∑ i ∈ s, c i • q i)
      obtain ⟨hp', hHp'⟩ := hermiteBasis.exists_mem_domain_sum (oscEnergy ω) hb c s
      have e : polyLp (∑ i ∈ s, c i • q i) = ∑ i ∈ s, c i • hermiteBasis i := by
        simp [map_sum, map_smul, hqn]
      rw [← hHp, ← hHp']
      exact congrArg H (Subtype.ext e.symm)
  obtain ⟨hp, hHp⟩ := hS p
  refine ⟨hp, ?_⟩
  rw [hHp]
  filter_upwards [Lp.coeFn_smul (ω : ℂ) (polyLp (hermiteOp p)), coeFn_polyLp (hermiteOp p)]
    with x h1 h2
  rw [h1, Pi.smul_apply, h2, ← oscDiff_gPoly, smul_eq_mul]

end ISM

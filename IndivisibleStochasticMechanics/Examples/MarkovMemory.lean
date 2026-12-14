/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.PredictiveQubit
public import IndivisibleStochasticMechanics.Stochastic.Peripheral

/-!
# Positive Markov memory for the rational qubit rotation

One terminal readout per fresh run. We count hidden states of a homogeneous
finite Markov chain with fixed preparation and fixed output, allowing arbitrary
real transition probabilities. The finite-prefix bound is our application of
the spectral obstruction in Wolf and Pérez-García (arXiv:0901.2542). For
sequential records and noise see Fanizza et al. (arXiv:2209.11225).
-/

@[expose] public section

open Matrix Complex
namespace ISM.Predictive
noncomputable section

/-- The predictor starts at zero. One more step always applies the same control. -/
def orbit (k : ℕ) : Disk :=
  model.run (basis 0) (List.replicate k (.turn (3/5) (4/5) (by norm_num)))

/-- Probability of zero with no intermediate measurement. -/
def signal (k : ℕ) : ℝ := read (orbit k) 0

theorem orbit_succ (k : ℕ) :
    orbit (k+1) = step (orbit k) (.turn (3/5) (4/5) (by norm_num)) := by
  rw [orbit, List.replicate_succ', Experiment.run_append]
  rfl

theorem recurrence (k : ℕ) :
    (orbit (k+2)).z = 6/5 * (orbit (k+1)).z - (orbit k).z := by
  rw [orbit_succ (k+1), orbit_succ k]
  simp only [step]
  ring

/-- Auxiliary complex number in the lower-bound proof only. -/
def phase : ℂ := ⟨3/5, 4/5⟩

theorem phase_unit : ‖phase‖ = 1 := by
  rw [Complex.norm_def, normSq_apply]
  norm_num [phase]

theorem aperiodic {k : ℕ} (hk : 0 < k) : phase^k ≠ 1 := by
  intro h
  have hc : (starRingEnd ℂ phase)^k = 1 := by rw [← map_pow, h, map_one]
  have hi : IsIntegral ℤ phase := IsIntegral.of_pow hk (by rw [h]; exact isIntegral_one)
  have hj : IsIntegral ℤ (starRingEnd ℂ phase) :=
    IsIntegral.of_pow hk (by rw [hc]; exact isIntegral_one)
  have hs : phase + starRingEnd ℂ phase = ((6/5 : ℚ) : ℂ) := by
    apply Complex.ext <;> norm_num [phase]
  have ht := hi.add hj
  rw [hs, isIntegral_ratCast_iff] at ht
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
  have he : (a : ℚ) * 5 = 6 := by
    change (a : ℚ) = 6/5 at ha
    linarith
  have : a * 5 = 6 := by exact_mod_cast he
  omega

theorem phase_power (k : ℕ) :
    phase^k = ((orbit k).z : ℂ) - I * (orbit k).y := by
  induction k with
  | zero => simp [orbit, Experiment.run, basis]
  | succ k ih =>
    rw [pow_succ, ih, orbit_succ]
    apply Complex.ext <;> simp [step, phase] <;> ring

/-- Two consecutive centered outputs give the full rotating pair. -/
theorem recover_phase (k : ℕ) :
    phase^k = (1 + 3/4 * I) * ((orbit k).z : ℂ) +
      (-5/4 * I) * ((orbit (k+1)).z : ℂ) := by
  rw [phase_power, orbit_succ]
  simp only [step]
  push_cast
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- With K exact samples from time zero, at least K−1 hidden states are necessary.
Even an unrestricted real output vector cannot circumvent the bound. -/
theorem markov_bound {K : ℕ} {M : Matrix n n ℝ} {a : n → ℝ} (b : n → ℝ)
    (hM : M ∈ colStochastic ℝ n) (ha : IsProbDist a)
    (h : ∀ k < K, b ⬝ᵥ (M^k *ᵥ a) = signal k) :
    K ≤ Fintype.card n + 1 := by
  by_contra! hK
  let d : n → ℝ := fun i => 2 * b i - 1
  have centered (k : ℕ) (hk : k < K) : d ⬝ᵥ (M^k *ᵥ a) = (orbit k).z := by
    have hs := (ha.mulVec (Submonoid.pow_mem _ hM k)).sum_eq_one
    have ht := h k hk
    simp only [signal, read, ite_true, dotProduct] at ht
    simp only [dotProduct, d, sub_mul, mul_assoc, one_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hs]
    linarith
  have root := root_of_samples M a d (1 + 3/4 * I) (-5/4 * I) phase (by
    intro k hk
    rw [centered k (by omega), centered (k+1) (by omega), recover_phase])
  obtain ⟨k, hk, _, hp⟩ := stochastic_period hM phase_unit root
  exact aperiodic hk hp

/-- No single finite homogeneous chain matches all terminal probabilities. -/
theorem no_finite_markov {M : Matrix n n ℝ} {a : n → ℝ} (b : n → ℝ)
    (hM : M ∈ colStochastic ℝ n) (ha : IsProbDist a) :
    ∃ k ≤ Fintype.card n + 1, b ⬝ᵥ (M^k *ᵥ a) ≠ signal k := by
  by_contra! h
  have := markov_bound (K := Fintype.card n + 2) b hM ha (fun k hk => h k (by omega))
  omega

open scoped Fin.CommRing

/-- A cyclic clock with K states and a table of K readout probabilities fits
the first K trials. No earlier bit is measured during one trial. -/
theorem clock (K : ℕ) [NeZero K] :
    ∃ (M : Matrix (Fin K) (Fin K) ℝ) (a b : Fin K → ℝ),
      M ∈ colStochastic ℝ (Fin K) ∧ IsProbDist a ∧ (∀ i, b i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ k < K, b ⬝ᵥ (M^k *ᵥ a) = signal k := by
  let M : Matrix (Fin K) (Fin K) ℝ := of fun i j => if i = j + 1 then 1 else 0
  refine ⟨M, Pi.single 0 1, fun i => signal i.val, ?_, ?_, ?_, ?_⟩
  · rw [mem_colStochastic_iff_sum]
    exact ⟨fun i j => by simp [M]; split <;> norm_num, fun j => by simp [M]⟩
  · constructor
    · intro i
      simp only [Pi.single_apply]
      split <;> norm_num
    · simp
  · intro i
    have hh := model.law (orbit i.val)
    exact ⟨hh.nonneg 0, (Finset.single_le_sum (fun j _ => hh.nonneg j)
      (Finset.mem_univ 0)).trans_eq hh.sum_eq_one⟩
  · have shift (k : ℕ) : M^k *ᵥ Pi.single 0 (1 : ℝ) = Pi.single (k : Fin K) 1 := by
      induction k with
      | zero => rw [pow_zero, one_mulVec, Nat.cast_zero]
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_single_one]
        funext i
        simp [M, Pi.single_apply]
    intro k hk
    rw [shift, dotProduct_single_one]
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt hk]

end
end ISM.Predictive

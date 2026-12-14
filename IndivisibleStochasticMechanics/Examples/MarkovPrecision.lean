/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.MarkovMemory
public import IndivisibleStochasticMechanics.Stochastic.ApproxDivision

/-!
# Exact storage and finite precision for the one-axis predictor

The number of states, the bits needed for exact fractions and the precision
of the output law are different resources. Compare the finite-dimensional
obstruction of Wolf and Pérez-García (arXiv:0901.2542). The error estimates
and integer update here concern the rational rotation of chapter 13.
-/

@[expose] public section

open Matrix Complex
namespace ISM.Predictive
noncomputable section

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- For each fixed hidden state space, the exact obstruction has a positive
margin in the maximum error over the first m+2 times. This gives no rate in m. -/
theorem positive_gap :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M : Matrix n n ℝ) (a b : n → ℝ),
      M ∈ colStochastic ℝ n → IsProbDist a → (∀ i, b i ∈ Set.Icc (0 : ℝ) 1) →
      ∃ k ≤ Fintype.card n + 1, ε ≤ |b ⬝ᵥ (M^k *ᵥ a) - signal k| := by
  let cube := Set.pi Set.univ (fun _ : n => Set.Icc (0 : ℝ) 1)
  have box : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have init : IsCompact (cube ∩ {a : n → ℝ | ∑ i, a i = 1}) :=
    box.inter_right (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const)
  let S := (colStochastic ℝ n : Set (Matrix n n ℝ)) ×ˢ
    ((cube ∩ {a : n → ℝ | ∑ i, a i = 1}) ×ˢ cube)
  have hc : IsCompact S := isCompact_colStochastic.prod (init.prod box)
  let f : Matrix n n ℝ × (n → ℝ) × (n → ℝ) → Fin (Fintype.card n + 2) → ℝ :=
    fun x k => x.2.2 ⬝ᵥ (x.1^k.val *ᵥ x.2.1)
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    exact (continuous_snd.comp continuous_snd).dotProduct
      ((continuous_fst.pow k.val).matrix_mulVec (continuous_fst.comp continuous_snd))
  let y : Fin (Fintype.card n + 2) → ℝ := fun k => signal k.val
  have hy : y ∈ (f '' S)ᶜ := by
    rintro ⟨⟨M,a,b⟩, ⟨hM, ha, _⟩, he⟩
    obtain ⟨k, hk, hn⟩ := no_finite_markov b hM ⟨fun i => (ha.1 i (Set.mem_univ i)).1, ha.2⟩
    exact hn (congrFun he ⟨k, by omega⟩)
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp (hc.image hf).isClosed.isOpen_compl y hy
  refine ⟨ε, hε, fun M a b hM ha hb => ?_⟩
  by_contra! h
  have ht : f (M,a,b) ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    exact h i.val (Nat.le_of_lt_succ i.isLt)
  have ha' : a ∈ cube := fun i _ => ⟨ha.nonneg i,
    (Finset.single_le_sum (fun j _ => ha.nonneg j) (Finset.mem_univ i)).trans_eq ha.sum_eq_one⟩
  exact hs ht ⟨(M,a,b), ⟨hM, ⟨ha', ha.sum_eq_one⟩, fun i _ => hb i⟩, rfl⟩

/-- Exact update on integer numerators. The common denominator is 5^k.
No samples are needed for the specified preparation and known rotation. -/
def numerators : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k+1 =>
    let (x,y) := numerators k
    (3*x + 4*y, -4*x + 3*y)

theorem numerators_spec (k : ℕ) :
    ((numerators k).1 : ℝ) = 5^k * (orbit k).z ∧
    ((numerators k).2 : ℝ) = 5^k * (orbit k).y := by
  induction k with
  | zero => simp [numerators, orbit, Experiment.run, basis]
  | succ k ih =>
    simp only [numerators, orbit_succ, step, pow_succ]
    push_cast
    rw [ih.1, ih.2]
    constructor <;> ring

theorem exact_signal (k : ℕ) :
    signal k = (5^k + (numerators k).1 : ℝ) / (2 * 5^k) := by
  simp only [signal, read, ite_true, (numerators_spec k).1]
  field_simp

/-- The first numerator stays nonzero modulo five from step one onwards. -/
theorem residues (k : ℕ) :
    (numerators (k+1)).1 % 5 = 3 ∧ (numerators (k+1)).2 % 5 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [numerators]
    dsimp only
    omega

/-- Bit budget for the two unsigned magnitudes and the common denominator.
Each fits in 3k+1 bits. The explicit denominator needs at least 2k+1. -/
theorem storage (k : ℕ) :
    (numerators k).1.natAbs ≤ 5^k ∧ (numerators k).2.natAbs ≤ 5^k ∧
    2^(2*k) ≤ (5:ℕ)^k ∧ (5:ℕ)^k < 2^(3*k+1) := by
  have h := (orbit k).bound
  have hz : |(orbit k).z| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (orbit k).y]
  have hy : |(orbit k).y| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (orbit k).z]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : |((numerators k).1 : ℝ)| ≤ 5^k := by
      rw [(numerators_spec k).1, abs_mul, abs_of_pos (by positivity : 0 < (5:ℝ)^k)]
      exact mul_le_of_le_one_right (by positivity) hz
    have : |(numerators k).1| ≤ ((5^k : ℕ) : ℤ) := by exact_mod_cast hb
    rw [abs_le] at this
    omega
  · have hb : |((numerators k).2 : ℝ)| ≤ 5^k := by
      rw [(numerators_spec k).2, abs_mul, abs_of_pos (by positivity : 0 < (5:ℝ)^k)]
      exact mul_le_of_le_one_right (by positivity) hy
    have : |(numerators k).2| ≤ ((5^k : ℕ) : ℤ) := by exact_mod_cast hb
    rw [abs_le] at this
    omega
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  · rw [pow_succ, pow_mul]
    have hle := Nat.pow_le_pow_left (show 5 ≤ 2^3 by decide) k
    have : 0 < (5 : ℕ)^k := by positivity
    omega

/-- Cancellation cannot avoid the factor 5^k in a fractional encoding of the
probability. This says nothing about compression using a formula for the signal. -/
theorem denominator (k : ℕ) (a : ℤ) (d : ℕ) (hd : 0 < d)
    (h : signal k = (a : ℝ) / d) : 5^k ∣ d := by
  have he : (numerators k).1 * (d : ℤ) = (5 : ℤ)^k * (2*a - d) := by
    have he' : ((numerators k).1 : ℝ) * d = 5^k * (2*(a : ℝ) - d) := by
      rw [(numerators_spec k).1]
      simp only [signal, read, ite_true] at h
      field_simp at h
      linear_combination 5^k * h
    exact_mod_cast he'
  have hco : Nat.Coprime 5 (numerators k).1.natAbs := by
    apply (Nat.prime_five.coprime_iff_not_dvd).mpr
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    cases k with
    | zero => decide
    | succ k =>
      have := (residues k).1
      omega
  apply (hco.pow_left k).dvd_of_dvd_mul_left
  have eq := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at eq
  rw [eq]
  exact dvd_mul_right _ _

/-- The lower bound is attained. Together with denominator this identifies
the reduced denominator, including k = 0. -/
theorem fraction (k : ℕ) :
    ∃ a : ℤ, signal k = (a : ℝ) / (5^k) := by
  have parity (j : ℕ) : ((5:ℤ)^j + (numerators j).1) % 2 = 0 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ, numerators]
      dsimp only
      omega
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero (parity k)
  have he : (5:ℝ)^k + (numerators k).1 = 2 * (a : ℝ) := by exact_mod_cast ha
  refine ⟨a, ?_⟩
  rw [exact_signal, he]
  field_simp

/-- Calibration error e and local roundoff δ accumulate at most linearly.
Complex notation packages two real errors in their Euclidean norm. -/
theorem error_growth (u : ℕ → ℂ) (e δ : ℝ) (h0 : ‖u 0 - 1‖ ≤ e)
    (hs : ∀ k, ‖u (k+1) - phase * u k‖ ≤ δ) (k : ℕ) :
    ‖u k - phase^k‖ ≤ e + k * δ := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [pow_succ']
    refine (norm_sub_le_norm_sub_add_norm_sub _ (phase * u k) _).trans ?_
    rw [← mul_sub, norm_mul, phase_unit, one_mul]
    push_cast
    linarith [hs k]

/-- Error at the actual readout. z and y may be rounded real values. -/
theorem read_error (z y : ℕ → ℝ) (e δ : ℝ)
    (h0 : (z 0 - 1)^2 + (y 0)^2 ≤ e^2) (he : 0 ≤ e) (hd : 0 ≤ δ)
    (hs : ∀ k, (z (k+1) - (3/5*z k + 4/5*y k))^2 +
      (y (k+1) - (-4/5*z k + 3/5*y k))^2 ≤ δ^2) (k : ℕ) :
    |(1 + z k)/2 - signal k| ≤ (e + k*δ)/2 := by
  let u : ℕ → ℂ := fun j => ⟨z j, -y j⟩
  have ha : ‖u 0 - 1‖ ≤ e := by
    rw [← sq_le_sq₀ (norm_nonneg _) he, ← normSq_eq_norm_sq, normSq_apply]
    simp [u]
    nlinarith
  have hb (j : ℕ) : ‖u (j+1) - phase * u j‖ ≤ δ := by
    rw [← sq_le_sq₀ (norm_nonneg _) hd, ← normSq_eq_norm_sq, normSq_apply]
    simp [u, phase]
    linarith [hs j]
  have h := (abs_re_le_norm (u k - phase^k)).trans (error_growth u e δ ha hb k)
  rw [phase_power] at h
  simp [u] at h
  simp only [signal, read, ite_true]
  rw [abs_le] at h ⊢
  constructor <;> linarith

/-- If each of the two measured probabilities is calibrated within η, and both
centered coordinates incur at most u absolute error per update, this bound
holds at every readout through K. The rotation itself is prescribed. -/
theorem precision_budget (z y : ℕ → ℝ) (η u : ℝ) (hη : 0 ≤ η) (hu : 0 ≤ u)
    (hp : |(1 + z 0)/2 - 1| ≤ η) (hq : |(1 + y 0)/2 - 1/2| ≤ η)
    (hz : ∀ k, |z (k+1) - (3/5*z k + 4/5*y k)| ≤ u)
    (hy : ∀ k, |y (k+1) - (-4/5*z k + 3/5*y k)| ≤ u)
    {k K : ℕ} (hk : k ≤ K) :
    |(1 + z k)/2 - signal k| ≤ 2*η + K*u := by
  refine (read_error z y (4*η) (2*u) ?_ (by positivity) (by positivity) ?_ k).trans ?_
  · have p := sq_le_sq.mpr (hp.trans (le_abs_self η))
    have q := sq_le_sq.mpr (hq.trans (le_abs_self η))
    nlinarith [sq_nonneg η]
  · intro j
    have a := sq_le_sq.mpr ((hz j).trans (le_abs_self u))
    have b := sq_le_sq.mpr ((hy j).trans (le_abs_self u))
    nlinarith [sq_nonneg u]
  · have hku := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k:ℝ) ≤ K) hu
    linarith

end
end ISM.Predictive

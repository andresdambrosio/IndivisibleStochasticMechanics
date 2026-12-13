/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.HydrogenNormalization

/-!
# Totality of the Coulomb Sturmians and their duals and the hydrogen spectrum

All moments of exp(-ar) f vanish if f is orthogonal to the dual family.
A Taylor expansion propagates these identities by any frequency step shorter
than a. Finitely many steps give Fourier uniqueness. This completes the proof
of the spectrum and spatial multiplicities in chapter 16, section 5.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped FourierTransform InnerProductSpace
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝓛" => Lp ℂ 2 (volume : Measure ℝ³)

namespace ISM.Hydrogen.Coulomb
noncomputable section


variable {a : ℝ} {n : ℕ} {P : Fun3}

def phase (w : ℝ³) : Fun3 := fun x => (⟪x,w⟫_ℝ : ℂ) * Complex.I

theorem phase_power (w : ℝ³) (h : P ∈ layer n) (k : ℕ) :
    phase w ^ k * P ∈ layer (n+k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have he : phase w = ∑ i, ((w i : ℂ) * Complex.I) • X i := by
      funext x
      simp only [phase, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Complex.ofReal_sum, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, X]
      apply Finset.sum_congr rfl
      intro i _
      push_cast; ring
    rw [pow_succ', mul_assoc, he, Finset.sum_mul]
    apply Submodule.sum_mem
    intro i _
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (layer_x i (he ▸ ih))

theorem phase_norm (x w : ℝ³) (k : ℕ) :
    ‖Complex.exp (k * phase w x)‖ = 1 := by
  rw [phase, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I]

theorem phase_bound (x w : ℝ³) (m : ℕ) :
    ‖∑ j ∈ Finset.range m, phase w x ^ j / (j.factorial : ℂ)‖ ≤
      Real.exp (‖w‖ * ‖x‖) := by
  apply (norm_sum_le _ _).trans
  simp only [norm_div, norm_pow, Complex.norm_natCast]
  apply (Real.sum_le_exp_of_nonneg (norm_nonneg _) m).trans
  rw [phase, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Real.exp_le_exp, mul_comm]
  exact abs_real_inner_le_norm _ _

/-- A short imaginary step preserves *all* Cartesian moments. -/
theorem propagate (ha : 0 < a) (f : 𝓛) (w : ℝ³) (hw : ‖w‖ < a)
    (h : ∀ m p, p ∈ layer m → ∫ x, (gs a x : ℂ) * p x * f x = 0)
    (k : ℕ) : ∀ m p, p ∈ layer m →
      ∫ x, (gs a x : ℂ) * p x * f x * Complex.exp (k * phase w x) = 0 := by
  induction k with
  | zero => intro m p hp; simpa using h m p hp
  | succ k ih =>
    intro m p hp
    let F := fun x => (gs a x : ℂ) * p x * f x * Complex.exp (k * phase w x)
    let S := fun (l : ℕ) (x : ℝ³) => ∑ j ∈ Finset.range l, phase w x ^ j / (j.factorial : ℂ)
    have hi (j : ℕ) : Integrable (fun x => F x * (phase w x ^ j / (j.factorial : ℂ))) := by
      have hu : Integrable (fun x => (gs a x : ℂ) * (phase w ^ j * p) x * f x) :=
        (damp ha (small _ (phase_power w hp j))).integrable_mul (Lp.memLp f)
      have hv : Continuous (fun x => Complex.exp (k * phase w x)) := by unfold phase; fun_prop
      refine ((hu.mul_bdd hv.aestronglyMeasurable
        (.of_forall fun x => (phase_norm x w k).le)).div_const (j.factorial : ℂ)).congr ?_
      filter_upwards with x
      simp only [F, Pi.mul_apply, Pi.pow_apply]
      ring
    have hs (l : ℕ) : ∫ x, F x * S l x = 0 := by
      simp only [S, Finset.mul_sum]
      rw [integral_finsetSum _ fun j _ => hi j]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show (fun x => F x * (phase w x ^ j / (j.factorial : ℂ))) =
        fun x => (gs a x : ℂ) * (phase w ^ j * p) x * f x *
          Complex.exp (k * phase w x) / (j.factorial : ℂ) by
            funext x; simp only [F, Pi.mul_apply, Pi.pow_apply]; ring,
        integral_div, ih _ _ (phase_power w hp j), zero_div]
    have hd : Integrable (fun x => (gs (a-‖w‖) x : ℂ) * p x * f x) :=
      (damp (sub_pos.mpr hw) (small m hp)).integrable_mul (Lp.memLp f)
    have lim : Tendsto (fun l => ∫ x, F x * S l x) atTop
        (𝓝 (∫ x, F x * Complex.exp (phase w x))) := by
      refine tendsto_integral_of_dominated_convergence _ ?_ hd.norm
        (fun l => .of_forall fun x => ?_) (.of_forall fun x => ?_)
      · intro l
        simp only [S, Finset.mul_sum]
        exact (integrable_finsetSum _ fun j _ => hi j).1
      · rw [norm_mul]
        apply (mul_le_mul_of_nonneg_left (phase_bound x w l) (norm_nonneg (F x))).trans
        simp only [F, norm_mul, phase_norm, mul_one, Complex.norm_real, gs, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        rw [show -(a - ‖w‖) * ‖x‖ = -a * ‖x‖ + ‖w‖ * ‖x‖ by ring, Real.exp_add]
        exact le_of_eq (by ring)
      · rw [Complex.exp_eq_exp_ℂ]
        exact (NormedSpace.expSeries_div_hasSum_exp (phase w x)).tendsto_sum_nat.const_mul _
    simp_rw [hs] at lim
    have hz := tendsto_nhds_unique lim tendsto_const_nhds
    simpa only [F, Nat.cast_succ, add_mul, one_mul, Complex.exp_add, mul_assoc] using hz

theorem all_frequencies (ha : 0 < a) (f : 𝓛)
    (h : ∀ m p, p ∈ layer m → ∫ x, (gs a x : ℂ) * p x * f x = 0) (w : ℝ³) :
    ∫ x, (gs a x : ℂ) * f x * Complex.exp (phase w x) = 0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (‖w‖ / a)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hw : ‖(k : ℝ)⁻¹ • w‖ < a := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hk0]
    exact (div_lt_iff₀ ha).mp hk
  have he (x : ℝ³) : (k : ℂ) * phase ((k : ℝ)⁻¹ • w) x = phase w x := by
    rw [phase, phase, real_inner_smul_right, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast hk0.ne'), one_mul]
  simpa only [Pi.one_apply, mul_one, he] using propagate ha f _ hw h k 0 1 Term.one.mem

open FourierTransform in
theorem moment_unique (ha : 0 < a) (f : 𝓛)
    (h : ∀ m p, p ∈ layer m → ∫ x, (gs a x : ℂ) * p x * f x = 0) :
    f = 0 := by
  let g := fun x => (gs a x : ℂ) * f x
  have hg : MemLp g 2 volume := by
    refine (Lp.memLp f).mono
      ((memLp_gs ha).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_gs_le ha.le _)
  have hi : Integrable g := (memLp_gs ha).integrable_mul (Lp.memLp f)
  let u := hg.toLp g
  have hu : u =ᵐ[volume] g := hg.coeFn_toLp
  have hz : (𝓕⁻ u : 𝓛) = 0 := by
    refine Lp.ext ?_
    filter_upwards [Lp.fourierInv_ae_eq_integral u (hi.congr hu.symm),
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ³)] with w hw h0
    rw [hw, h0, Pi.zero_apply, Real.fourierInv_eq', ← all_frequencies ha f h ((2 * Real.pi) • w)]
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx
    rw [hx, phase, real_inner_smul_right, smul_eq_mul, mul_comm]
  have h0 : u = 0 := by
    simpa using congrArg (fun z : 𝓛 => (𝓕 z : 𝓛)) hz
  rw [h0] at hu
  refine Lp.ext ?_
  filter_upwards [hu, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ³)] with x hx h0
  rw [h0] at hx ⊢
  exact (mul_eq_zero.mp hx.symm).resolve_left
    (by exact_mod_cast (show gs a x ≠ 0 from (Real.exp_pos _).ne'))

/-- At any fixed positive scale, the tests and duals are both total in ordinary L².
The duals agree with the tests divided by radius almost everywhere. -/
theorem complete_family {κ : ℝ} (M : Model κ) (ha : 0 < a) :
    ∃ S : M.Sturmians a,
      (∀ n i, S.dual n i =ᵐ[volume] fun x => (S.test n i : 𝓛) x / R x) ∧
      (∀ f : 𝓛, (∀ n i, ⟪(S.test n i : 𝓛), f⟫_ℂ = 0) → f = 0) := by
  choose u eq ortho span using normalized ha
  choose hdom act using fun n i => domain_eq M ha (u n i) (eq n i)
  let b : ∀ n : ℕ, Shell n → M.H.domain
    | 0, i => Fin.elim0 i.1
    | n+1, i => ⟨test ha (u n i), hdom n i⟩
  let d : ∀ n : ℕ, Shell n → 𝓛
    | 0, i => Fin.elim0 i.1
    | n+1, i => dual ha (u n i)
  have all_forms (F : Fun3 →ₗ[ℂ] ℂ) (h : ∀ n i, F (u n i) = 0) :
      ∀ n, layer n ≤ LinearMap.ker F := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih => exact span n F (iSup₂_le ih) (h n)
  refine ⟨⟨b, d, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro (_ | n) i
    · exact Fin.elim0 i.1
    · exact act n i
  · rintro (_ | n) i j
    · exact Fin.elim0 i.1
    · change ⟪dual ha (u n i), test ha (u n j)⟫_ℂ = _
      rw [cross, ortho]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
  · intro f hf
    let F := pairing ha (Lp.memLp f)
    have hF (p : Fun3) (hp : p ∈ slow) : F p = ∫ x, D a p x * f x :=
      pairing_eq _ _ hp
    have hv : ∀ n, layer n ≤ LinearMap.ker F := by
      apply all_forms
      intro n i
      rw [hF _ (u n i).2, ← hf (n+1) i, L2.inner_def]
      refine integral_congr_ae ?_
      change _ =ᵐ[volume] fun x => ⟪dual ha (u n i) x, f x⟫_ℂ
      filter_upwards [dual_ae ha (u n i)] with x hx
      rw [hx, RCLike.inner_apply', starRingEnd_self_apply]
    apply moment_unique ha f
    intro m p hp
    have hz := LinearMap.mem_ker.mp (hv _ (layer_r hp))
    rw [hF _ (small _ (layer_r hp))] at hz
    refine Eq.trans (integral_congr_ae ?_) hz
    filter_upwards [D_R a p] with x hx
    rw [hx]
  · rintro (_ | n) i
    · exact Fin.elim0 i.1
    · change dual ha (u n i) =ᵐ[volume] fun x => test ha (u n i) x / R x
      filter_upwards [dual_ae ha (u n i), test_ae ha (u n i)] with x hd ht
      rw [hd, ht]
      simp only [D, R, map_mul, map_div₀, Complex.conj_ofReal]
      ring
  · intro f hf
    let F := (pairing ha (Lp.memLp f)).comp (LinearMap.mulLeft ℂ R)
    have hF (p : Fun3) (hp : p ∈ slow) : F p = ∫ x, (gs a x : ℂ) * p x * f x := by
      change pairing ha (Lp.memLp f) (R*p) = _
      rw [pairing_eq _ _ (slow_mul slow_R hp)]
      refine integral_congr_ae ?_
      filter_upwards [D_R a p] with x hx
      rw [hx]
    have hv : ∀ n, layer n ≤ LinearMap.ker F := by
      apply all_forms
      intro n i
      rw [hF _ (u n i).2, ← hf (n+1) i, L2.inner_def]
      refine integral_congr_ae ?_
      change _ =ᵐ[volume] fun x => ⟪test ha (u n i) x, f x⟫_ℂ
      filter_upwards [test_ae ha (u n i)] with x hx
      rw [hx, RCLike.inner_apply', starRingEnd_self_apply]
    apply moment_unique ha f
    intro m p hp
    rw [← hF _ (small m hp)]
    exact hv m hp

theorem sturmians {κ : ℝ} (M : Model κ) (ha : 0 < a) : Nonempty (M.Sturmians a) :=
  (complete_family M ha).nonempty

/-- Distinct shells are orthogonal in the Coulomb weight, even away from resonance. -/
theorem orthogonal_shells {κ : ℝ} {M : Model κ} (ha : 0 < a) (S : M.Sturmians a)
    (hd : ∀ n i, S.dual n i =ᵐ[volume] fun x => (S.test n i : 𝓛) x / R x)
    {m n : ℕ} (hne : m ≠ n) (i : Shell m) (j : Shell n) :
    ⟪S.dual m i, (S.test n j : 𝓛)⟫_ℂ = 0 := by
  have hsym : ⟪(S.test m i : 𝓛), S.dual n j⟫_ℂ = ⟪S.dual m i, (S.test n j : 𝓛)⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hd m i, hd n j] with x hx hy
    rw [hx, hy, RCLike.inner_apply', RCLike.inner_apply', map_div₀, R, Complex.conj_ofReal]
    ring
  have h := M.sa.inner_map_eq (S.test m i) (S.test n j)
  have e := S.equation m i
  have g := S.equation n j
  rw [Model.shift_apply, sub_eq_iff_eq_add] at e g
  rw [e, g, inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal, inner_smul_right, inner_smul_right,
    hsym, add_left_inj, ← sub_eq_zero, ← sub_mul] at h
  apply (mul_eq_zero.mp h).resolve_left
  rw [← Complex.ofReal_sub, sub_sub_sub_cancel_right, ← mul_sub]
  exact_mod_cast mul_ne_zero ha.ne' (sub_ne_zero.mpr (by exact_mod_cast hne : (m : ℝ) ≠ n))

end
end ISM.Hydrogen.Coulomb

namespace ISM.Hydrogen.Model

/-- The real spectrum and spatial multiplicities of the Coulomb Hamiltonian. -/
theorem spectrum {κ : ℝ} (M : Model κ) (hκ : 0 < κ) (E : ℝ) :
    (¬ Function.Bijective (M.shift E) ↔
      0 ≤ E ∨ ∃ n : ℕ, 0 < n ∧ E = -(κ ^ 2 / (2 * n ^ 2))) ∧
    (∀ n : ℕ, 0 < n → E = -(κ ^ 2 / (2 * n ^ 2)) →
      Module.finrank ℂ (LinearMap.ker (M.shift E)) = n ^ 2) :=
  M.classification hκ (fun _ ha => Coulomb.sturmians M ha) E

end ISM.Hydrogen.Model

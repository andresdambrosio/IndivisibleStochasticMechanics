/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Strongly continuous (C₀) semigroups

Candidate for upstreaming to Mathlib, which does not have C₀ semigroups yet. A
**strongly continuous semigroup** on a normed space `E` is a family of bounded operators
`T t`, `t ≥ 0`, with `T 0 = 1`, `T (s + t) = T s * T t`, and `T t x → x` as `t → 0`. In
quantum mechanics, time evolution `exp(-i t H)` with an unbounded Hamiltonian is of this
kind. The results are standard (Hille and Phillips; Engel and Nagel, *One-Parameter
Semigroups for Linear Evolution Equations*, Springer, 2000, ch. I and II).

## Main results

* `StronglyContSemigroup.exists_norm_le_exp`: `‖T t‖ ≤ M e^{ω t}` (via Banach–Steinhaus).
* `StronglyContSemigroup.continuous_apply`: `t ↦ T t x` is continuous at every `t`.
* `StronglyContSemigroup.ofBounded`: `exp(t A)` for bounded `A`, and its generator is `A`
  (`ofBounded_generator`).
* `StronglyContSemigroup.generator`: the generator, as an unbounded operator (`LinearPMap`);
  `T t` preserves its domain and commutes with it (`generator_apply_map`).
* `StronglyContSemigroup.inner_generator_add_inner_generator`: the generator of a semigroup
  of isometries is skew-symmetric, so `H = i A` is symmetric (the easy half of Stone's
  theorem).

## Not yet here

Density of the domain, closedness of the generator, the Hille–Yosida theorem, and the hard
half of Stone's theorem (every self-adjoint `H` generates a unitary group).
-/

@[expose] public section

open Filter Topology NNReal

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A strongly continuous (C₀) semigroup of bounded operators on `E`. -/
structure StronglyContSemigroup where
  /-- The operator `T t`. -/
  toFun : ℝ≥0 → E →L[𝕜] E
  /-- `T 0 = 1`. -/
  map_zero' : toFun 0 = 1
  /-- The semigroup law `T (s + t) = T s * T t`. -/
  map_add' : ∀ s t, toFun (s + t) = toFun s * toFun t
  /-- Strong continuity at `0`. -/
  tendsto_zero' : ∀ x, Tendsto (fun t => toFun t x) (𝓝 0) (𝓝 x)

namespace StronglyContSemigroup

variable {𝕜 E}

instance : CoeFun (StronglyContSemigroup 𝕜 E) (fun _ => ℝ≥0 → E →L[𝕜] E) := ⟨toFun⟩

variable (T : StronglyContSemigroup 𝕜 E)

/-- `T 0 = 1`. -/
@[simp] theorem map_zero : T 0 = 1 := T.map_zero'
/-- The semigroup law. -/
theorem map_add (s t : ℝ≥0) : T (s + t) = T s * T t := T.map_add' s t
/-- Strong continuity at `0`. -/
theorem tendsto_zero (x : E) : Tendsto (fun t => T t x) (𝓝 0) (𝓝 x) := T.tendsto_zero' x

/-- **Local boundedness** (via Banach–Steinhaus). -/
theorem exists_bound [CompleteSpace E] : ∃ δ : ℝ≥0, 0 < δ ∧ ∃ M : ℝ, 1 ≤ M ∧
    ∀ t ≤ δ, ‖T t‖ ≤ M := by
  by_contra! h
  have hn : ∀ n : ℕ, ∃ t : ℝ≥0, t ≤ 1 / (n + 1) ∧ (n : ℝ) + 1 < ‖T t‖ := by
    intro n
    obtain ⟨t, ht, hlt⟩ := h (1 / (n + 1)) (by positivity) ((n : ℝ) + 1)
      (by linarith [n.cast_nonneg (α := ℝ)])
    exact ⟨t, ht, hlt⟩
  choose τ hτ hτM using hn
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le) hτ
    rw [← NNReal.tendsto_coe]
    push_cast
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n => T (τ n)) fun x => by
    obtain ⟨C, hC⟩ := ((T.tendsto_zero x).comp hτ0).norm.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  linarith [hC n, hτM n]

/-- On `[0, (n + 1) δ]`, `‖T t‖ ≤ M ^ (n + 1)`. -/
theorem norm_le_pow {δ : ℝ≥0} {M : ℝ} (hM : 1 ≤ M) (hb : ∀ t ≤ δ, ‖T t‖ ≤ M) (n : ℕ) :
    ∀ t ≤ (n + 1) * δ, ‖T t‖ ≤ M ^ (n + 1) := by
  induction n with
  | zero => intro t ht; simpa using hb t (by simpa using ht)
  | succ n ih =>
    intro t ht
    by_cases htδ : t ≤ δ
    · exact (hb t htδ).trans (le_self_pow₀ hM (by omega))
    · replace htδ := (not_le.mp htδ)
      have hsplit : t = δ + (t - δ) := (add_tsub_cancel_of_le htδ.le).symm
      have hrest : t - δ ≤ (n + 1) * δ := by
        rw [tsub_le_iff_left]; calc t ≤ (↑(n + 1) + 1) * δ := ht
          _ = δ + (n + 1) * δ := by push_cast; ring
      rw [hsplit, T.map_add, pow_succ']
      calc ‖T δ * T (t - δ)‖ ≤ ‖T δ‖ * ‖T (t - δ)‖ := norm_mul_le _ _
        _ ≤ M * M ^ (n + 1) := mul_le_mul (hb δ le_rfl) (ih _ hrest) (norm_nonneg _)
            (by linarith)

/-- **Exponential bound**: `‖T t‖ ≤ M e^{ω t}`. -/
theorem exists_norm_le_exp [CompleteSpace E] :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ ω : ℝ, 0 ≤ ω ∧ ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * t) := by
  obtain ⟨δ, hδ, M, hM, hb⟩ := T.exists_bound
  refine ⟨M, hM, Real.log M / δ, div_nonneg (Real.log_nonneg hM) δ.2, fun t => ?_⟩
  set n := ⌊(t : ℝ) / δ⌋₊
  have hδr : (0 : ℝ) < δ := hδ
  have hlt : t ≤ (n + 1) * δ := by
    rw [← NNReal.coe_le_coe]; push_cast
    have := Nat.lt_floor_add_one ((t : ℝ) / δ)
    rw [div_lt_iff₀ hδr] at this; linarith
  have hn : (n : ℝ) ≤ t / δ := Nat.floor_le (by positivity)
  refine (T.norm_le_pow hM hb n t hlt).trans ?_
  rw [pow_succ', mul_le_mul_iff_right₀ (by linarith)]
  calc M ^ n = Real.exp (n * Real.log M) := by
        rw [← Real.log_rpow (by linarith), Real.exp_log (by positivity), Real.rpow_natCast]
    _ ≤ Real.exp (Real.log M / δ * t) := by
        apply Real.exp_le_exp.mpr
        rw [div_mul_eq_mul_div, mul_comm (Real.log M), mul_div_assoc]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hn (Real.log_nonneg hM)
        |>.trans_eq (by ring)

/-- **Strong continuity at every time.** -/
theorem continuous_apply [CompleteSpace E] (x : E) : Continuous fun t => T t x := by
  obtain ⟨M, hM, ω, hω, hb⟩ := T.exists_norm_le_exp
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hsub : ∀ c : ℝ≥0, Continuous fun s : ℝ≥0 => s - c := fun c =>
    continuous_id.sub continuous_const
  have hsub' : Continuous fun s : ℝ≥0 => t - s := continuous_const.sub continuous_id
  rw [ContinuousAt, ← nhdsLE_sup_nhdsGE, tendsto_sup]
  constructor
  · -- from the left: `T s x - T t x = T s (x - T (t - s) x)`
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun s => T (t - s) x) (𝓝[≤] t) (𝓝 x) := by
      refine (T.tendsto_zero x).comp ?_
      have := (hsub'.tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Iic t))
      simpa using this
    have h1 : Tendsto (fun s => M * Real.exp (ω * t) * ‖x - T (t - s) x‖) (𝓝[≤] t) (𝓝 0) := by
      have := ((tendsto_iff_norm_sub_tendsto_zero.mp h0).const_mul (M * Real.exp (ω * t)))
      simpa [norm_sub_rev] using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
    have : T t x = T s (T (t - s) x) := by
      conv_lhs => rw [← add_tsub_cancel_of_le hs]
      rw [T.map_add]; rfl
    rw [this, ← map_sub]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    exact (hb s).trans (by gcongr)
  · -- from the right: `T s x = T t (T (s - t) x)`
    have h0 : Tendsto (fun s => T (s - t) x) (𝓝[≥] t) (𝓝 x) := by
      refine (T.tendsto_zero x).comp ?_
      have := ((hsub t).tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Ici t))
      simpa using this
    have := ((T t).continuous.tendsto x).comp h0
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
    simp only [Function.comp_apply]
    conv_rhs => rw [← add_tsub_cancel_of_le hs]
    rw [T.map_add]; rfl

/-- The semigroup `exp(t A)` of a bounded operator `A`. (Mathlib's exponential needs a
`ℚ`-algebra structure on the operators, which we take as an argument.) -/
noncomputable def ofBounded [CompleteSpace E] [NormedAlgebra ℚ (E →L[𝕜] E)] (A : E →L[𝕜] E) :
    StronglyContSemigroup 𝕜 E where
  toFun t := NormedSpace.exp (((t : ℝ) : 𝕜) • A)
  map_zero' := by simp
  map_add' s t := by
    push_cast
    rw [add_smul, NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left _ |>.smul_right _)]
  tendsto_zero' x := by
    have hc : Continuous fun t : ℝ≥0 => NormedSpace.exp (((t : ℝ) : 𝕜) • A) :=
      NormedSpace.exp_continuous.comp
        (((RCLike.continuous_ofReal (K := 𝕜)).comp NNReal.continuous_coe).smul
          (continuous_const (y := A)))
    have := (hc.clm_apply (continuous_const (y := x))).tendsto 0
    simpa using this

/-- The difference quotient `(T h x - x) / h`. -/
noncomputable def quot (h : ℝ≥0) (x : E) : E := ((h : ℝ) : 𝕜)⁻¹ • (T h x - x)

/-- The difference quotient is additive. -/
theorem quot_add (h : ℝ≥0) (x y : E) : T.quot h (x + y) = T.quot h x + T.quot h y := by
  simp only [quot, ContinuousLinearMap.map_add]; rw [← smul_add]; congr 1; abel

/-- The difference quotient is homogeneous. -/
theorem quot_smul (h : ℝ≥0) (c : 𝕜) (x : E) : T.quot h (c • x) = c • T.quot h x := by
  simp only [quot, map_smul, ← smul_sub, smul_comm c]

/-- The domain of the generator: the `x` whose difference quotients converge. -/
def generatorDomain : Submodule 𝕜 E where
  carrier := {x | ∃ y, Tendsto (fun h => T.quot h x) (𝓝[>] 0) (𝓝 y)}
  zero_mem' := ⟨0, by simp [quot]⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simpa only [T.quot_add] using ha.add hb⟩
  smul_mem' := by
    rintro c x ⟨a, ha⟩
    exact ⟨c • a, by simpa only [T.quot_smul] using ha.const_smul c⟩

/-- On the domain, the difference quotients converge to their limit. -/
theorem tendsto_limUnder (x : T.generatorDomain) :
    Tendsto (fun h => T.quot h x) (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) fun h => T.quot h x)) :=
  tendsto_nhds_limUnder x.2

/-- The **generator** `A x = lim_{h → 0⁺} (T h x - x) / h`, an unbounded operator. -/
noncomputable def generator : E →ₗ.[𝕜] E where
  domain := T.generatorDomain
  toFun :=
    { toFun := fun x => limUnder (𝓝[>] 0) fun h => T.quot h x
      map_add' := fun x y => by
        refine tendsto_nhds_unique (T.tendsto_limUnder (x + y)) ?_
        simpa only [Submodule.coe_add, T.quot_add] using
          (T.tendsto_limUnder x).add (T.tendsto_limUnder y)
      map_smul' := fun c x => by
        refine tendsto_nhds_unique (T.tendsto_limUnder (c • x)) ?_
        simpa only [Submodule.coe_smul, T.quot_smul, RingHom.id_apply] using
          (T.tendsto_limUnder x).const_smul c }

/-- `(T h x - x) / h → A x`. -/
theorem tendsto_generator (x : T.generator.domain) :
    Tendsto (fun h => T.quot h x) (𝓝[>] 0) (𝓝 (T.generator x)) :=
  T.tendsto_limUnder x

/-- If the difference quotients converge to `y`, then `x` is in the domain and `A x = y`. -/
theorem mem_domain_of_tendsto {x : E} {y : E} (hx : Tendsto (fun h => T.quot h x) (𝓝[>] 0) (𝓝 y)) :
    ∃ hx' : x ∈ T.generator.domain, T.generator ⟨x, hx'⟩ = y :=
  ⟨⟨y, hx⟩, tendsto_nhds_unique (T.tendsto_generator ⟨x, ⟨y, hx⟩⟩) hx⟩

/-- The operators `T s` commute. -/
theorem comm (s t : ℝ≥0) : T s * T t = T t * T s := by
  rw [← T.map_add, ← T.map_add, add_comm]

/-- `T t` preserves the domain of the generator and commutes with it. -/
theorem generator_apply_map (t : ℝ≥0) (x : T.generator.domain) :
    ∃ h : T t x ∈ T.generator.domain, T.generator ⟨T t x, h⟩ = T t (T.generator x) := by
  apply T.mem_domain_of_tendsto
  have := ((T t).continuous.tendsto _).comp (T.tendsto_generator x)
  refine this.congr fun h => ?_
  simp only [Function.comp_apply, quot, map_smul, map_sub]
  have e : T t (T h x) = T h (T t x) :=
    congrArg (fun F : E →L[𝕜] E => F x) (T.comm t h)
  rw [e]

/-- The generator of `exp(t A)` is `A`, defined on the whole space. -/
theorem ofBounded_generator [CompleteSpace E] [NormedAlgebra ℚ (E →L[𝕜] E)] (A : E →L[𝕜] E)
    (x : E) :
    ∃ h : x ∈ (ofBounded A).generator.domain, (ofBounded A).generator ⟨x, h⟩ = A x := by
  apply StronglyContSemigroup.mem_domain_of_tendsto
  have hd := (hasDerivAt_exp_smul_const (𝕂 := 𝕜) A 0).tendsto_slope_zero
  simp only [zero_add, zero_smul, NormedSpace.exp_zero, one_mul] at hd
  have hc : Tendsto (fun h : ℝ≥0 => ((h : ℝ) : 𝕜)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous fun h : ℝ≥0 => ((h : ℝ) : 𝕜) :=
        RCLike.continuous_ofReal.comp NNReal.continuous_coe
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simpa using hh.ne'
  have := ((ContinuousLinearMap.apply 𝕜 E x).continuous.tendsto _).comp (hd.comp hc)
  refine this.congr fun h => ?_
  simp [quot, ofBounded, Function.comp_apply]

end StronglyContSemigroup

namespace StronglyContSemigroup

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (T : StronglyContSemigroup 𝕜 E)

open scoped InnerProductSpace

/-- **The generator of a semigroup of isometries is skew-symmetric**:
`⟪A x, y⟫ + ⟪x, A y⟫ = 0`. For a unitary group `T t = exp(-i t H)` this says that the
Hamiltonian `H = i A` is symmetric: the easy half of Stone's theorem. -/
theorem inner_generator_add_inner_generator
    (hT : ∀ t u v, ⟪T t u, T t v⟫_𝕜 = ⟪u, v⟫_𝕜) (x y : T.generator.domain) :
    ⟪T.generator x, (y : E)⟫_𝕜 + ⟪(x : E), T.generator y⟫_𝕜 = 0 := by
  have hy : Tendsto (fun h => T h y) (𝓝[>] 0) (𝓝 (y : E)) :=
    (T.tendsto_zero y).mono_left nhdsWithin_le_nhds
  have hlim := (Tendsto.inner (𝕜 := 𝕜) (T.tendsto_generator x) hy).add
    (Tendsto.inner (𝕜 := 𝕜) (tendsto_const_nhds (x := (x : E))) (T.tendsto_generator y))
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun h => ?_)
  simp only [quot, inner_smul_left, inner_smul_right, map_inv₀, RCLike.conj_ofReal, inner_sub_left,
    inner_sub_right, hT]
  ring

end StronglyContSemigroup

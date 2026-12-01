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
* `StronglyContSemigroup.dense_generator_domain`: the domain of the generator is dense; and
  `∫₀ᵗ T s x ds` is in it, mapped to `T t x - x` (`integralOrbit_mem_domain`).
* `StronglyContSemigroup.orbit_sub_eq_integral`: `T h x - x = ∫₀ʰ T s (A x) ds` on the domain,
  and `StronglyContSemigroup.isClosed_generator`: **the generator is closed**.
* `StronglyContSemigroup.bijective_sub_generator`: **the necessary half of Hille–Yosida**:
  above the growth bound `ω`, `l - A` is a bijection from the domain onto `E`, inverted by the
  resolvent `R(l) y = ∫₀^∞ e^{-l s} T s y ds` (`resolvent_mem_domain`), with
  `‖R(l) y‖ ≤ M ‖y‖ / (l - ω)` (`norm_resolvent_le`), and for all powers
  `‖R(l)ⁿ y‖ ≤ M ‖y‖ / (l - ω)ⁿ` (`norm_resolvent_iterate_le`).
* `StronglyContSemigroup.inner_generator_add_inner_generator`: the generator of a semigroup
  of isometries is skew-symmetric, so `H = i A` is symmetric (the easy half of Stone's
  theorem).

## Not yet here

The converse (generation) half of Hille–Yosida, and the hard
half of Stone's theorem (every self-adjoint `H` generates a unitary group).
-/

@[expose] public section

open Filter Topology NNReal MeasureTheory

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

namespace StronglyContSemigroup

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  (T : StronglyContSemigroup 𝕜 E)

/-- The orbit `s ↦ T s x`, extended by `x` to negative times. -/
noncomputable def orbit (x : E) (s : ℝ) : E := T (Real.toNNReal s) x

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- The orbit is continuous. -/
theorem continuous_orbit (x : E) : Continuous (T.orbit x) :=
  (T.continuous_apply x).comp continuous_real_toNNReal

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- The orbit starts at `x`. -/
theorem orbit_zero (x : E) : T.orbit x 0 = x := by simp [orbit]

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- `T h` shifts the orbit by `h`. -/
theorem map_orbit (x : E) (h : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    T h (T.orbit x s) = T.orbit x (s + h) := by
  simp only [orbit]
  have e : Real.toNNReal (s + h) = h + Real.toNNReal s := by
    ext; rw [Real.coe_toNNReal _ (by positivity)]; push_cast
    rw [Real.coe_toNNReal _ hs]; ring
  rw [e, T.map_add]; rfl

/-- `∫₀ᵗ T s x ds`. -/
noncomputable def integralOrbit (x : E) (t : ℝ) : E := ∫ s in (0 : ℝ)..t, T.orbit x s

omit [IsScalarTower ℝ 𝕜 E] in
/-- Fundamental theorem of calculus for the orbit. -/
theorem hasDerivAt_integralOrbit (x : E) (t : ℝ) :
    HasDerivAt (T.integralOrbit x) (T.orbit x t) t :=
  ((T.continuous_orbit x).integral_hasStrictDerivAt 0 t).hasDerivAt

omit [CompleteSpace E] in
/-- Real and `𝕜` scalars agree. -/
theorem smul_eq (h : ℝ≥0) (v : E) : ((h : ℝ) : 𝕜)⁻¹ • v = (h : ℝ)⁻¹ • v := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_inv]

/-- `ℝ≥0 → ℝ` maps right neighbourhoods of `0` to right neighbourhoods of `0`. -/
theorem tendsto_nnrealCoe_nhdsGT :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact_mod_cast hh

/-- The difference quotient of `∫₀ᵗ T s x ds`. -/
theorem quot_integralOrbit (x : E) {t : ℝ} (ht : 0 ≤ t) (h : ℝ≥0) :
    T.quot h (T.integralOrbit x t) =
      (h : ℝ)⁻¹ • (T.integralOrbit x (t + h) - T.integralOrbit x t) -
        (h : ℝ)⁻¹ • (T.integralOrbit x (0 + h) - T.integralOrbit x 0) := by
  rw [quot, smul_eq, ← smul_sub]
  congr 1
  have hT : T h (T.integralOrbit x t) = ∫ s in (0 : ℝ)..t, T.orbit x (s + h) := by
    rw [integralOrbit, ← (T h).intervalIntegral_comp_comm
      ((T.continuous_orbit x).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [Set.uIcc_of_le ht, Set.mem_Icc] at hs
    exact T.map_orbit x h hs.1
  rw [hT, intervalIntegral.integral_comp_add_right]
  simp only [integralOrbit, zero_add, intervalIntegral.integral_same, sub_zero]
  have hi : ∀ a b : ℝ, IntervalIntegrable (T.orbit x) MeasureTheory.volume a b :=
    fun a b => (T.continuous_orbit x).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 h) (hi h (t + h))]
  abel

/-- `∫₀ᵗ T s x ds` is in the domain of the generator, which maps it to `T t x - x`. -/
theorem integralOrbit_mem_domain (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ∃ hx : T.integralOrbit x t ∈ T.generator.domain,
      T.generator ⟨_, hx⟩ = T.orbit x t - T.orbit x 0 := by
  apply T.mem_domain_of_tendsto
  have h1 := ((T.hasDerivAt_integralOrbit x t).tendsto_slope_zero_right).comp
    tendsto_nnrealCoe_nhdsGT
  have h2 := ((T.hasDerivAt_integralOrbit x 0).tendsto_slope_zero_right).comp
    tendsto_nnrealCoe_nhdsGT
  refine (h1.sub h2).congr fun h => ?_
  simp only [Function.comp_apply]
  rw [T.quot_integralOrbit x ht h]

/-- **The domain of the generator is dense.** -/
theorem dense_generator_domain : Dense (T.generator.domain : Set E) := by
  intro x
  have h2 := ((T.hasDerivAt_integralOrbit x 0).tendsto_slope_zero_right).comp
    tendsto_nnrealCoe_nhdsGT
  rw [T.orbit_zero] at h2
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun h => ?_)
  simp only [Function.comp_apply, SetLike.mem_coe]
  obtain ⟨hm, -⟩ := T.integralOrbit_mem_domain x (t := 0 + h) (by positivity)
  obtain ⟨hm0, -⟩ := T.integralOrbit_mem_domain x (t := 0) le_rfl
  exact Submodule.smul_of_tower_mem _ _ (Submodule.sub_mem _ hm hm0)

/-- `u ↦ (u - s)⁺` maps right neighbourhoods of `s` to right neighbourhoods of `0`. -/
theorem tendsto_toNNReal_sub_nhdsGT (s : ℝ) :
    Tendsto (fun u : ℝ => (u - s).toNNReal) (𝓝[>] s) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Continuous fun u : ℝ => (u - s).toNNReal :=
      continuous_real_toNNReal.comp (continuous_id.sub continuous_const)
    simpa using (this.tendsto s).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
    simpa using hu

omit [CompleteSpace E] in
/-- On the domain, the orbit has right derivative `T s (A x)`. -/
theorem hasDerivWithinAt_orbit (x : T.generator.domain) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (T.orbit x) (T.orbit (T.generator x) s) (Set.Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)]
  have := ((T s.toNNReal).continuous.tendsto _).comp
    ((T.tendsto_generator x).comp (tendsto_toNNReal_sub_nhdsGT s))
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
  simp only [Function.comp_apply, slope_def_module, quot, smul_eq, orbit]
  have e : u.toNNReal = s.toNNReal + (u - s).toNNReal := by
    ext; push_cast
    rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hs,
      Real.coe_toNNReal _ (by linarith)]; ring
  rw [Real.coe_toNNReal _ (by linarith), e, T.map_add]
  rw [ContinuousLinearMap.map_smul_of_tower, map_sub]; rfl

/-- **`T h x - x = ∫₀ʰ T s (A x) ds`** on the domain of the generator. -/
theorem orbit_sub_eq_integral (x : T.generator.domain) {h : ℝ} (hh : 0 ≤ h) :
    T.orbit x h - x = ∫ s in (0 : ℝ)..h, T.orbit (T.generator x) s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hh
    (T.continuous_orbit _).continuousOn (fun s hs => T.hasDerivWithinAt_orbit x hs.1.le)
    ((T.continuous_orbit _).intervalIntegrable _ _), T.orbit_zero]

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- The orbit is additive in the initial vector. -/
theorem orbit_sub (u v : E) (s : ℝ) : T.orbit (u - v) s = T.orbit u s - T.orbit v s :=
  map_sub _ u v

/-- **The generator is closed.** -/
theorem isClosed_generator : T.generator.IsClosed := by
  refine isSeqClosed_iff_isClosed.mp fun p q hp hq => ?_
  choose xs hxs using fun k => (LinearPMap.mem_graph_iff _).mp (hp k)
  have hx : Tendsto (fun k => (p k).1) atTop (𝓝 q.1) := (continuous_fst.tendsto _).comp hq
  have hy : Tendsto (fun k => (p k).2) atTop (𝓝 q.2) := (continuous_snd.tendsto _).comp hq
  have key : ∀ h : ℝ≥0, T.orbit q.1 h - q.1 = ∫ s in (0 : ℝ)..h, T.orbit q.2 s := by
    intro h
    have hcont : Continuous fun v : E => T.orbit v h - v :=
      (T (Real.toNNReal h)).continuous.sub continuous_id
    have h1 := (hcont.tendsto _).comp hx
    have h2 : Tendsto (fun k => ∫ s in (0 : ℝ)..h, T.orbit (p k).2 s) atTop
        (𝓝 (∫ s in (0 : ℝ)..h, T.orbit q.2 s)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      obtain ⟨M, hM, ω, hω, hb⟩ := T.exists_norm_le_exp
      have hbound : ∀ k, ‖(∫ s in (0 : ℝ)..h, T.orbit (p k).2 s) -
          ∫ s in (0 : ℝ)..h, T.orbit q.2 s‖ ≤ M * Real.exp (ω * h) * h * ‖(p k).2 - q.2‖ := by
        intro k
        rw [← intervalIntegral.integral_sub ((T.continuous_orbit _).intervalIntegrable _ _)
          ((T.continuous_orbit _).intervalIntegrable _ _)]
        simp_rw [← T.orbit_sub]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
          (C := M * Real.exp (ω * h) * ‖(p k).2 - q.2‖) (f := T.orbit ((p k).2 - q.2))
          fun s hs => by
            rw [Set.uIoc_of_le h.coe_nonneg] at hs
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            gcongr
            refine (hb _).trans ?_
            gcongr
            exact Real.toNNReal_le_iff_le_coe.mpr hs.2
        rw [sub_zero, abs_of_nonneg h.coe_nonneg] at this
        linarith
      refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
      have := ((tendsto_iff_norm_sub_tendsto_zero.mp hy).const_mul (M * Real.exp (ω * h) * h))
      simpa using this
    refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
    simp only [Function.comp_apply]
    rw [← (hxs k).2, ← (hxs k).1, T.orbit_sub_eq_integral (xs k) h.coe_nonneg]
  obtain ⟨hdom, hval⟩ := T.mem_domain_of_tendsto (x := q.1) (y := q.2) (by
    have h2 := ((T.hasDerivAt_integralOrbit q.2 0).tendsto_slope_zero_right).comp
      tendsto_nnrealCoe_nhdsGT
    rw [T.orbit_zero] at h2
    refine h2.congr fun h => ?_
    simp only [Function.comp_apply, quot, smul_eq, integralOrbit, zero_add,
      intervalIntegral.integral_same, sub_zero]
    rw [← key h]
    simp [orbit])
  exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨q.1, hdom⟩, rfl, hval⟩

open Set

omit [CompleteSpace E] in
/-- Translating an integral over `(0, ∞)`. -/
theorem integral_Ioi_comp_add {F : ℝ → E} (h : ℝ) :
    ∫ t in Ioi (0 : ℝ), F (t + h) = ∫ s in Ioi h, F s := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← integral_add_right_eq_self (μ := volume) (fun s => (Ioi h).indicator F s) h]
  congr 1; funext t
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht),
      indicator_of_mem (show t + h ∈ Ioi h by simp [ht])]
  · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht),
      indicator_of_notMem (show t + h ∉ Ioi h by simpa using ht)]

/-- **Injectivity of `λ - A`** for `λ` above the growth bound. -/
theorem eq_zero_of_generator_eq_smul {M ω : ℝ} (hb : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * t))
    {l : ℝ} (hl : ω < l) (x : T.generator.domain)
    (hx : T.generator x = (l : 𝕜) • (x : E)) : (x : E) = 0 := by
  -- `s ↦ e^{-l s} T s x` has zero right derivative, hence is constant.
  have hconst : ∀ s : ℝ, 0 ≤ s → Real.exp (-l * s) • T.orbit x s = x := by
    intro s hs
    have hd : ∀ u ∈ Ioo (0 : ℝ) s, HasDerivWithinAt (fun u => Real.exp (-l * u) • T.orbit x u)
        (0 : E) (Ioi u) u := by
      intro u hu
      have h1 := T.hasDerivWithinAt_orbit x hu.1.le
      have h2 : HasDerivWithinAt (fun u => Real.exp (-l * u)) (Real.exp (-l * u) * -l) (Ioi u) u :=
        ((hasDerivAt_id u).const_mul (-l)).exp.hasDerivWithinAt |>.congr_deriv (by simp)
      convert h2.smul h1 using 1
      rw [hx]
      simp only [orbit, map_smul]
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← add_smul]
      simp
    have hc : Continuous fun u : ℝ => Real.exp (-l * u) • T.orbit x u :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (T.continuous_orbit x)
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs hc.continuousOn hd
      (by simp)
    simp only [intervalIntegral.integral_zero, mul_zero, Real.exp_zero, one_smul,
      T.orbit_zero] at this
    exact (sub_eq_zero.mp this.symm)
  -- so `‖x‖ ≤ M e^{(ω - l) s} ‖x‖ → 0`.
  have hlim : Tendsto (fun s : ℝ => M * Real.exp ((ω - l) * s) * ‖(x : E)‖) atTop (𝓝 0) := by
    have : Tendsto (fun s : ℝ => Real.exp ((ω - l) * s)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (this.const_mul M).mul_const ‖(x : E)‖
  refine norm_eq_zero.mp (le_antisymm (ge_of_tendsto hlim ?_) (norm_nonneg _))
  filter_upwards [eventually_ge_atTop 0] with s hs
  calc ‖(x : E)‖ = ‖Real.exp (-l * s) • T.orbit x s‖ := by rw [hconst s hs]
    _ = Real.exp (-l * s) * ‖T (Real.toNNReal s) x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; rfl
    _ ≤ Real.exp (-l * s) * (M * Real.exp (ω * s) * ‖(x : E)‖) := by
        gcongr
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        gcongr
        exact (hb _).trans (le_of_eq (by rw [Real.coe_toNNReal _ hs]))
    _ = M * Real.exp ((ω - l) * s) * ‖(x : E)‖ := by
        rw [show (ω - l) * s = -l * s + ω * s by ring, Real.exp_add]; ring

/-- The Laplace integrand `e^{-l s} T s y`. -/
noncomputable def laplaceIntegrand (l : ℝ) (y : E) (s : ℝ) : E :=
  Real.exp (-l * s) • T.orbit y s

omit [IsScalarTower ℝ 𝕜 E] in
/-- The Laplace integrand is continuous. -/
theorem continuous_laplaceIntegrand (l : ℝ) (y : E) : Continuous (T.laplaceIntegrand l y) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (T.continuous_orbit y)

omit [IsScalarTower ℝ 𝕜 E] in
/-- Above the growth bound, the Laplace integrand is integrable on `(a, ∞)`. -/
theorem integrableOn_laplaceIntegrand {M ω : ℝ} (hb : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * t))
    {l : ℝ} (hl : ω < l) (y : E) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (T.laplaceIntegrand l y) (Ioi a) := by
  have hi : IntegrableOn (fun s : ℝ => M * ‖y‖ * Real.exp (-(l - ω) * s)) (Ioi a) :=
    (exp_neg_integrableOn_Ioi a (by linarith)).const_mul _
  refine hi.mono' (T.continuous_laplaceIntegrand l y).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : a < s) => ?_)
  have hs0 : 0 ≤ s := ha.trans hs.le
  calc ‖T.laplaceIntegrand l y s‖ = Real.exp (-l * s) * ‖T (Real.toNNReal s) y‖ := by
        rw [laplaceIntegrand, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; rfl
    _ ≤ Real.exp (-l * s) * (M * Real.exp (ω * s) * ‖y‖) := by
        gcongr
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        gcongr
        exact (hb _).trans (le_of_eq (by rw [Real.coe_toNNReal _ hs0]))
    _ = M * ‖y‖ * Real.exp (-(l - ω) * s) := by
        rw [show -(l - ω) * s = -l * s + ω * s by ring, Real.exp_add]; ring

/-- The resolvent `R(l) y = ∫₀^∞ e^{-l s} T s y ds`. -/
noncomputable def resolvent (l : ℝ) (y : E) : E := ∫ s in Ioi (0 : ℝ), T.laplaceIntegrand l y s

/-- `T h R(l) y = e^{l h} (R(l) y - ∫₀ʰ e^{-l s} T s y ds)`. -/
theorem map_resolvent {M ω : ℝ} (hb : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * t))
    {l : ℝ} (hl : ω < l) (y : E) (h : ℝ≥0) :
    T h (T.resolvent l y) = Real.exp (l * h) •
      (T.resolvent l y - ∫ s in (0 : ℝ)..h, T.laplaceIntegrand l y s) := by
  have hi := T.integrableOn_laplaceIntegrand hb hl y
  rw [resolvent, ← (T h).integral_comp_comm (hi 0 le_rfl)]
  have e : ∀ t ∈ Ioi (0 : ℝ), T h (T.laplaceIntegrand l y t) =
      Real.exp (l * h) • T.laplaceIntegrand l y (t + h) := by
    intro t ht
    simp only [laplaceIntegrand, ContinuousLinearMap.map_smul_of_tower,
      T.map_orbit y h (le_of_lt ht), smul_smul, ← Real.exp_add]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_smul, integral_Ioi_comp_add,
    ← intervalIntegral.integral_interval_add_Ioi (hi 0 le_rfl) (hi h h.coe_nonneg)]
  congr 1; abel

/-- **`R(l) y` is in the domain, and `(l - A) R(l) y = y`.** -/
theorem resolvent_mem_domain {M ω : ℝ} (hb : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * t))
    {l : ℝ} (hl : ω < l) (y : E) :
    ∃ hx : T.resolvent l y ∈ T.generator.domain,
      T.generator ⟨_, hx⟩ = l • T.resolvent l y - y := by
  apply T.mem_domain_of_tendsto
  set x := T.resolvent l y
  set J : ℝ → E := fun u => ∫ s in (0 : ℝ)..u, T.laplaceIntegrand l y s
  have ha : Tendsto (fun u : ℝ => u⁻¹ • (Real.exp (l * (0 + u)) - Real.exp (l * 0)))
      (𝓝[>] 0) (𝓝 l) := by
    have hd : HasDerivAt (fun u : ℝ => Real.exp (l * u)) (Real.exp (l * 0) * l) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul l).exp.congr_deriv (by simp)
    simpa using hd.tendsto_slope_zero_right
  have hbexp : Tendsto (fun u : ℝ => Real.exp (l * u)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun u : ℝ => Real.exp (l * u) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hc : Tendsto (fun u : ℝ => u⁻¹ • (J (0 + u) - J 0)) (𝓝[>] 0) (𝓝 y) := by
    have hd : HasDerivAt J (T.laplaceIntegrand l y 0) 0 :=
      ((T.continuous_laplaceIntegrand l y).integral_hasStrictDerivAt 0 0).hasDerivAt
    have := hd.tendsto_slope_zero_right
    simpa [laplaceIntegrand, T.orbit_zero] using this
  have hlim := ((ha.smul_const x).sub (hbexp.smul hc)).comp tendsto_nnrealCoe_nhdsGT
  rw [one_smul] at hlim
  refine hlim.congr fun h => ?_
  have hm := T.map_resolvent hb hl y h
  simp only [Function.comp_apply, quot, smul_eq, J, zero_add,
    intervalIntegral.integral_same, sub_zero, mul_zero, Real.exp_zero]
  change _ = (h : ℝ)⁻¹ • (T h x - x)
  rw [hm]
  module

/-- **Hille–Yosida, the necessary half**: above the growth bound, `l - A` is a bijection from
the domain of the generator onto `E`, with inverse the resolvent `R(l)`. -/
theorem bijective_sub_generator {M ω : ℝ} (hb : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * t))
    {l : ℝ} (hl : ω < l) :
    Function.Bijective fun x : T.generator.domain => l • (x : E) - T.generator x := by
  constructor
  · intro x x' hxx'
    simp only at hxx'
    have h0 := T.eq_zero_of_generator_eq_smul hb hl (x - x') (by
      rw [LinearPMap.map_sub, Submodule.coe_sub, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
        smul_sub]
      rw [← sub_eq_zero] at hxx' ⊢
      rw [← neg_eq_zero, ← hxx']
      abel)
    exact Subtype.ext (sub_eq_zero.mp (by simpa using h0))
  · intro y
    obtain ⟨hx, hA⟩ := T.resolvent_mem_domain hb hl y
    exact ⟨⟨_, hx⟩, by simp only [hA]; abel⟩

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- **The resolvent bound** `‖R(l) y‖ ≤ M ‖y‖ / (l - ω)`. -/
theorem norm_resolvent_le {M ω : ℝ} (hb : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * t))
    {l : ℝ} (hl : ω < l) (y : E) : ‖T.resolvent l y‖ ≤ M * ‖y‖ / (l - ω) := by
  have hbound : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖T.laplaceIntegrand l y s‖ ≤ M * ‖y‖ * Real.exp ((-(l - ω)) * s) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) => ?_)
    calc ‖T.laplaceIntegrand l y s‖ = Real.exp (-l * s) * ‖T (Real.toNNReal s) y‖ := by
          rw [laplaceIntegrand, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; rfl
      _ ≤ Real.exp (-l * s) * (M * Real.exp (ω * s) * ‖y‖) := by
          gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          gcongr
          exact (hb _).trans (le_of_eq (by rw [Real.coe_toNNReal _ hs.le]))
      _ = M * ‖y‖ * Real.exp ((-(l - ω)) * s) := by
          rw [show -(l - ω) * s = -l * s + ω * s by ring, Real.exp_add]; ring
  have hint : IntegrableOn (fun s : ℝ => M * ‖y‖ * Real.exp (-(l - ω) * s)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (b := l - ω) (by linarith)).const_mul (M * ‖y‖)
  refine (norm_integral_le_of_norm_le hint hbound).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero]
  field_simp

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- `‖R(l) y‖ ≤ C / (l - ω)` when the orbit of `y` satisfies `‖T t y‖ ≤ C e^{ω t}`. -/
theorem norm_resolvent_le_of_orbit {ω : ℝ} {l : ℝ} (hl : ω < l) {y : E} {C : ℝ}
    (hy : ∀ t : ℝ≥0, ‖T t y‖ ≤ C * Real.exp (ω * t)) :
    ‖T.resolvent l y‖ ≤ C / (l - ω) := by
  have hbound : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖T.laplaceIntegrand l y s‖ ≤ C * Real.exp ((-(l - ω)) * s) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) => ?_)
    calc ‖T.laplaceIntegrand l y s‖ = Real.exp (-l * s) * ‖T (Real.toNNReal s) y‖ := by
          rw [laplaceIntegrand, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; rfl
      _ ≤ Real.exp (-l * s) * (C * Real.exp (ω * s)) := by
          gcongr
          exact (hy _).trans (le_of_eq (by rw [Real.coe_toNNReal _ hs.le]))
      _ = C * Real.exp ((-(l - ω)) * s) := by
          rw [show -(l - ω) * s = -l * s + ω * s by ring, Real.exp_add]; ring
  have hint : IntegrableOn (fun s : ℝ => C * Real.exp (-(l - ω) * s)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (b := l - ω) (by linarith)).const_mul C
  refine (norm_integral_le_of_norm_le hint hbound).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero]
  field_simp

omit [IsScalarTower ℝ 𝕜 E] in
/-- `T s` commutes with the resolvent. -/
theorem map_resolvent_comm {M ω : ℝ} (hb : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * t))
    {l : ℝ} (hl : ω < l) (s : ℝ≥0) (y : E) :
    T s (T.resolvent l y) = T.resolvent l (T s y) := by
  rw [resolvent, ← (T s).integral_comp_comm (T.integrableOn_laplaceIntegrand hb hl y 0 le_rfl),
    resolvent]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [laplaceIntegrand, orbit, ContinuousLinearMap.map_smul_of_tower]
  congr 1
  exact DFunLike.congr_fun (T.comm _ _) y

omit [IsScalarTower ℝ 𝕜 E] in
/-- **Hille–Yosida, necessary half, all powers**: for a C₀ semigroup with
`‖T t‖ ≤ M e^{ω t}` and `l > ω`, `‖R(l)ⁿ y‖ ≤ M ‖y‖ / (l - ω)ⁿ`. -/
theorem norm_resolvent_iterate_le {M ω : ℝ} (hb : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω * t))
    {l : ℝ} (hl : ω < l) (n : ℕ) (y : E) :
    ‖(T.resolvent l)^[n] y‖ ≤ M * ‖y‖ / (l - ω) ^ n := by
  have key : ∀ n : ℕ, ∀ t : ℝ≥0,
      ‖T t ((T.resolvent l)^[n] y)‖ ≤ M * ‖y‖ / (l - ω) ^ n * Real.exp (ω * t) := by
    intro n
    induction n with
    | zero =>
      intro t
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (T t).le_of_opNorm_le (hb t) y
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', T.map_resolvent_comm hb hl]
      have h := T.norm_resolvent_le_of_orbit hl (y := T t ((T.resolvent l)^[n] y))
        (C := M * ‖y‖ / (l - ω) ^ n * Real.exp (ω * t)) fun u => by
          have e : T u (T t ((T.resolvent l)^[n] y)) = T (u + t) ((T.resolvent l)^[n] y) := by
            rw [T.map_add]; rfl
          rw [e]
          refine (ih (u + t)).trans (le_of_eq ?_)
          rw [NNReal.coe_add, mul_add, Real.exp_add]; ring
      refine h.trans (le_of_eq ?_)
      have : l - ω ≠ 0 := by linarith
      field_simp; ring
  simpa using key n 0

end StronglyContSemigroup

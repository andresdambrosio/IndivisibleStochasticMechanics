/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.HydrogenSturmians

/-!
# Counting homogeneous forms in the coordinates and radius

Use r² = x₀² + x₁² + x₂² to keep at most one power of r. The two resulting
polynomial spaces have opposite parity and dimensions adding up to (n+1)² in
degree n. Positive dilations separate this degree from all the lower ones.
This is the Cartesian construction used in chapter 16, section 5.
-/

@[expose] public section

open MeasureTheory Filter Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ISM.Hydrogen.Coulomb
noncomputable section

abbrev Fun3 := ℝ³ → ℂ

def R : Fun3 := fun x => ‖x‖
def X (i : Fin 3) : Fun3 := fun x => x i

/-- Monomials in Cartesian coordinates, times at most one factor of radius. -/
inductive Term : ℕ → Fun3 → Prop
  | one : Term 0 1
  | rad : Term 1 R
  | next {n P} (i : Fin 3) : Term n P → Term (n+1) (X i * P)

def layer (n : ℕ) : Submodule ℂ Fun3 := Submodule.span ℂ {P | Term n P}

def low (n : ℕ) : Submodule ℂ Fun3 := ⨆ k < n, layer k

variable {n : ℕ} {P : Fun3}

theorem Term.mem (h : Term n P) : P ∈ layer n := Submodule.subset_span h

theorem below {k : ℕ} (h : k < n) : layer k ≤ low n :=
  le_iSup_of_le k (le_iSup_of_le h le_rfl)

theorem nest {k : ℕ} (h : k ≤ n) : low k ≤ low n :=
  iSup₂_le fun _ hi => below (lt_of_lt_of_le hi h)

theorem layer_x (i : Fin 3) (h : P ∈ layer n) : X i * P ∈ layer (n+1) := by
  induction h using Submodule.span_induction with
  | mem p hp => exact (Term.next i hp).mem
  | zero => simp
  | add _ _ _ _ h g => rw [mul_add]; exact add_mem h g
  | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

theorem layer_r (h : P ∈ layer n) : R * P ∈ layer (n+1) := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [mul_add]; exact add_mem h g
  | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | mem p hp =>
    change Term _ _ at hp
    induction hp with
    | one => rw [mul_one]; exact Term.rad.mem
    | rad =>
      have he : R * R = ∑ i, X i * (X i * 1) := by
        funext x
        simp only [Finset.sum_apply, Pi.mul_apply, R, X, Pi.pow_apply, mul_one, ← sq,
          ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
          Complex.ofReal_sum]
      rw [he]
      exact Submodule.sum_mem _ fun i _ => (Term.next i (.next i .one)).mem
    | next i _ ih => rw [mul_left_comm]; exact layer_x i ih

theorem Term.scale (h : Term n P) (t : ℝ) (ht : 0 < t) (x : ℝ³) :
    P (t • x) = (t : ℂ)^n * P x := by
  induction h with
  | one => simp
  | rad => simp [R, norm_smul, Real.norm_of_nonneg ht.le]
  | next i _ ih =>
    simp only [Pi.mul_apply, ih, X, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, pow_succ]
    ring

theorem scale_layer (h : P ∈ layer n) (t : ℝ) (ht : 0 < t) (x : ℝ³) :
    P (t • x) = (t : ℂ)^n * P x := by
  induction h using Submodule.span_induction with
  | mem p hp => exact Term.scale hp t ht x
  | zero => simp
  | add _ _ _ _ h g => simp [h, g, mul_add]
  | smul c _ _ h => simp [h, mul_left_comm]

theorem disjoint_low (n : ℕ) : Disjoint (layer n) (low n) := by
  let L : Submodule ℂ Fun3 := {
    carrier := {p | ∀ x : ℝ³, Tendsto (fun t : ℝ => (t : ℂ)^n * p (t⁻¹ • x)) (𝓝[>] 0) (𝓝 0)}
    zero_mem' := by simp
    add_mem' := by
      intro p q hp hq x
      simpa only [Pi.add_apply, mul_add, add_zero] using (hp x).add (hq x)
    smul_mem' := by
      intro c p hp x
      simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, mul_zero] using
        (hp x).const_mul c }
  have hb : low n ≤ L := by
    refine iSup₂_le fun k hk p hp x => ?_
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      by simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hg := (ht.pow (n-k)).mul_const (p x)
    rw [zero_pow (by omega : n-k ≠ 0), zero_mul] at hg
    refine hg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [scale_layer hp _ (by positivity), Complex.ofReal_inv, inv_pow,
      pow_sub₀ _ (by exact_mod_cast ht'.ne') hk.le, mul_assoc]
  refine Submodule.disjoint_def.mpr fun p hp h => ?_
  funext x
  have he := hb h x
  have hc : Tendsto (fun t : ℝ => (t : ℂ)^n * p (t⁻¹ • x)) (𝓝[>] 0) (𝓝 (p x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [scale_layer hp _ (by positivity), Complex.ofReal_inv, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast pow_ne_zero n ht'.ne'), one_mul]
  exact tendsto_nhds_unique hc he

open MvPolynomial

def poly : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] Fun3 where
  toFun p x := eval (fun i => (x i : ℂ)) p
  map_add' _ _ := by ext; simp
  map_smul' c p := by
    funext x
    simp [MvPolynomial.smul_eq_C_mul]

theorem poly_inj : Function.Injective poly := by
  intro p q h
  apply funext_set (fun _ => Set.range (Complex.ofReal))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro z hz
  choose v hv using fun i => hz i (Set.mem_univ _)
  have e : (fun i => (v i : ℂ)) = z := funext hv
  rw [← e]
  exact congrFun h (WithLp.toLp 2 v)

def mon (d : Fin 3 →₀ ℕ) : Fun3 := poly (monomial d 1)

theorem mon_zero : mon 0 = 1 := by
  funext x
  simp [mon, poly, ← C_apply]

theorem mon_next (i : Fin 3) (d : Fin 3 →₀ ℕ) :
    mon (d + Finsupp.single i 1) = X i * mon d := by
  funext x
  simp [mon, poly, monomial_add_single, X, mul_comm]

theorem mon_term (d : Fin 3 →₀ ℕ) : Term d.degree (mon d) := by
  induction d using Finsupp.induction₂ with
  | zero => rw [map_zero, mon_zero]; exact .one
  | add_single i k d _ _ ih =>
    clear * - ih
    induction k with
    | zero => simpa
    | succ k hk =>
      rw [Finsupp.single_add, ← add_assoc, mon_next, map_add, Finsupp.degree_single]
      exact .next i hk

def plain (n : ℕ) := Submodule.span ℂ {p | ∃ d : Fin 3 →₀ ℕ, d.degree = n ∧ p = mon d}

theorem plain_le (n : ℕ) : plain n ≤ layer n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨d, rfl, rfl⟩
  exact (mon_term d).mem

theorem plain_dim (n : ℕ) :
    Module.Finite ℂ (plain n) ∧ Module.finrank ℂ (plain n) = (n+2).choose 2 := by
  let e := Sym.equivNatSum (Fin 3) n
  let b := fun i => mon (e i).val
  have he : plain n = Submodule.span ℂ (Set.range b) := by
    unfold plain
    apply congrArg (Submodule.span ℂ)
    ext p
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨e.symm ⟨d, hd⟩, by simp [b]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, (e i).property, rfl⟩
  have hi : LinearIndependent ℂ b :=
    ((basisMonomials (Fin 3) ℂ).linearIndependent.comp (fun i => (e i).val)
      (Subtype.val_injective.comp e.injective)).map' poly (LinearMap.ker_eq_bot.mpr poly_inj)
  rw [he]
  refine ⟨Module.Finite.span_of_finite _ (Set.finite_range _), ?_⟩
  rw [finrank_span_eq_card hi, Sym.card_sym_eq_choose, Fintype.card_fin,
    show 3+n-1 = n+2 by omega, ← Nat.choose_symm (by omega : n ≤ n+2)]
  simp

theorem term_cases (h : Term n P) :
    (∃ d : Fin 3 →₀ ℕ, d.degree = n ∧ P = mon d) ∨
    (∃ d : Fin 3 →₀ ℕ, d.degree + 1 = n ∧ P = R * mon d) := by
  induction h with
  | one => exact .inl ⟨0, map_zero _, mon_zero.symm⟩
  | rad => exact .inr ⟨0, by simp, by rw [mon_zero, mul_one]⟩
  | next i _ ih =>
    rcases ih with ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩
    · exact .inl ⟨d + Finsupp.single i 1, by simp, (mon_next i d).symm⟩
    · exact .inr ⟨d + Finsupp.single i 1, by simp, by rw [mon_next, mul_left_comm]⟩

theorem parity (h : P ∈ plain n) (x : ℝ³) : P (-x) = (-1 : ℂ)^n * P x := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨d, hd, rfl⟩ := hp
    have he := (isHomogeneous_monomial (1 : ℂ) hd).eval_smul (-1) (fun i => (x i : ℂ))
    simpa [mon, poly, Pi.neg_def] using he
  | zero => simp
  | add _ _ _ _ h g => simp [h, g, mul_add]
  | smul c _ _ h => simp [h, mul_left_comm]

theorem Term.cont (h : Term n P) : Continuous P := by
  induction h with
  | one => exact continuous_const
  | rad => exact Complex.continuous_ofReal.comp continuous_norm
  | next i _ ih => exact (show Continuous (X i) by unfold X; fun_prop).mul ih

theorem cont_layer (h : P ∈ layer n) : Continuous P := by
  induction h using Submodule.span_induction with
  | mem p hp => exact Term.cont hp
  | zero => exact continuous_const
  | add _ _ _ _ h g => exact h.add g
  | smul c _ _ h => exact h.const_smul c

theorem layer_dim (n : ℕ) :
    Module.Finite ℂ (layer n) ∧ Module.finrank ℂ (layer n) = (n+1)^2 := by
  cases n with
  | zero =>
    have h : layer 0 = plain 0 := by
      refine le_antisymm (Submodule.span_le.mpr fun p hp => ?_) (plain_le _)
      rcases term_cases hp with h | ⟨d, hd, _⟩
      · exact Submodule.subset_span h
      · omega
    rw [h]
    simpa using plain_dim 0
  | succ n =>
    let f := LinearMap.mulLeft ℂ R
    let S := (plain n).map f
    have he : layer (n+1) = plain (n+1) ⊔ S := by
      refine le_antisymm (Submodule.span_le.mpr fun p hp => ?_) (sup_le (plain_le _) ?_)
      · rcases term_cases hp with h | ⟨d, hd, rfl⟩
        · exact Submodule.mem_sup_left (Submodule.subset_span h)
        · exact Submodule.mem_sup_right ⟨mon d, Submodule.subset_span
            ⟨d, Nat.succ.inj hd, rfl⟩, rfl⟩
      · rintro p ⟨q, hq, rfl⟩
        exact layer_r (plain_le _ hq)
    obtain ⟨h₁, e₁⟩ := plain_dim (n+1)
    obtain ⟨h₂, e₂⟩ := plain_dim n
    let g := f.domRestrict (plain n)
    have hg : Function.Injective g := by
      refine (injective_iff_map_eq_zero _).mpr fun p hp => Subtype.ext ?_
      apply (Continuous.ae_eq_iff_eq volume (cont_layer (plain_le _ p.2)) continuous_const).mp
      filter_upwards [show ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
      have h : (‖x‖ : ℂ) * p.val x = 0 := congrFun hp x
      exact (mul_eq_zero.mp h).resolve_left (by simp [hx])
    have hs : S = LinearMap.range g := by
      ext p
      exact ⟨fun ⟨q,hq,e⟩ => ⟨⟨q,hq⟩,e⟩, fun ⟨q,e⟩ => ⟨_,q.2,e⟩⟩
    have hd : Disjoint (plain (n+1)) S := by
      refine Submodule.disjoint_def.mpr ?_
      rintro p hp ⟨q,hq,rfl⟩
      funext x
      have h := parity hp x
      change R (-x) * q (-x) = _ * (R x * q x) at h
      rw [parity hq, show R (-x) = R x by simp [R], pow_succ] at h
      change R x * q x = 0
      apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1:ℂ) ≠ 0))
      linear_combination h / 2
    rw [he, hs]
    refine ⟨inferInstance, ?_⟩
    rw [hs] at hd
    have hw := Submodule.finrank_sup_add_finrank_inf_eq (plain (n+1)) (LinearMap.range g)
    rw [hd.eq_bot, finrank_bot, add_zero, ← (LinearEquiv.ofInjective g hg).finrank_eq,
      e₁, e₂, Nat.choose_succ_succ, Nat.choose_one_right] at hw
    have hx := Nat.add_one_mul_choose_eq (n+1) 1
    rw [Nat.choose_one_right] at hx
    rw [hw]
    nlinarith

end
end ISM.Hydrogen.Coulomb

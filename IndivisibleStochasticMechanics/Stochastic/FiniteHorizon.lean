/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Stochastic.Indivisible

/-!
# Division events with a finite horizon

`GenStochasticProcess.IsDivisionEvent t'` asks for a stochastic factor at *every* later time.
Here we only ask for it up to a horizon `T`.

## Main definitions

* `ISM.GenStochasticProcess.IsDivisionEventUntil`: `t'` divides the dynamics on `[t', T]`.
* `ISM.GenStochasticProcess.IsDivisibleUntil`: every time in `[0, T]` divides up to `T`.

## Main results

* `ISM.GenStochasticProcess.isDivisionEvent_iff_forall_until` and `isDivisible_iff_forall_until`:
  the unrestricted notions are the finite ones for every horizon.

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778, for division events.
* L. S. Pimenta, arXiv:2505.08785, who discusses processes divisible for a certain duration.
-/

@[expose] public section

open Matrix

namespace ISM

namespace GenStochasticProcess

variable {n : Type*} [Fintype n] [DecidableEq n] (P : GenStochasticProcess n)

/-- `t'` is a *division event up to the horizon `T`*: `Γ t = Δ t * Γ t'` with `Δ t`
stochastic, for every `t ∈ [t', T]`. If `T < t'` the condition on `Δ` is vacuous. -/
def IsDivisionEventUntil (t' T : ℝ) : Prop :=
  0 ≤ t' ∧ ∃ Δ : ℝ → Matrix n n ℝ,
    ∀ t, t' ≤ t → t ≤ T → Δ t ∈ colStochastic ℝ n ∧ P.Γ t = Δ t * P.Γ t'

/-- `P` is *divisible on `[0, T]`*: every time in the window divides up to `T`. -/
def IsDivisibleUntil (T : ℝ) : Prop := ∀ t', 0 ≤ t' → t' ≤ T → P.IsDivisionEventUntil t' T

variable {P}

/-- The factors at different times are independent, so they can be chosen one by one. -/
theorem isDivisionEventUntil_iff {t' T : ℝ} : P.IsDivisionEventUntil t' T ↔
    0 ≤ t' ∧ ∀ t, t' ≤ t → t ≤ T → ∃ D ∈ colStochastic ℝ n, P.Γ t = D * P.Γ t' := by
  refine and_congr_right fun _ => ⟨fun ⟨Δ, h⟩ t h1 h2 => ⟨Δ t, h t h1 h2⟩, fun h => ?_⟩
  choose! Δ hΔ using h
  exact ⟨Δ, hΔ⟩

/-- A shorter horizon is a weaker condition. -/
theorem IsDivisionEventUntil.mono {t' S T : ℝ} (h : P.IsDivisionEventUntil t' T)
    (hST : S ≤ T) : P.IsDivisionEventUntil t' S :=
  ⟨h.1, h.2.imp fun _ hΔ t h1 h2 => hΔ t h1 (h2.trans hST)⟩

/-- The library's division events are those that work for every finite horizon. -/
theorem isDivisionEvent_iff_forall_until {t' : ℝ} (ht' : 0 ≤ t') :
    P.IsDivisionEvent t' ↔ ∀ T, P.IsDivisionEventUntil t' T := by
  refine ⟨fun h T => ⟨h.1, h.2.imp fun _ hΔ t h1 _ => hΔ t h1⟩, fun h => ⟨ht', ?_⟩⟩
  have h' : ∀ t, t' ≤ t → ∃ D ∈ colStochastic ℝ n, P.Γ t = D * P.Γ t' := fun t h1 =>
    (isDivisionEventUntil_iff.mp (h t)).2 t h1 le_rfl
  choose! Δ hΔ using h'
  exact ⟨Δ, hΔ⟩

/-- A process is divisible iff it is divisible on every finite window. -/
theorem isDivisible_iff_forall_until : P.IsDivisible ↔ ∀ T, P.IsDivisibleUntil T :=
  ⟨fun h T t' h0 _ => (isDivisionEvent_iff_forall_until h0).mp (h t' h0) T,
    fun h t' h0 => (isDivisionEvent_iff_forall_until h0).mpr fun T =>
      (h (max t' T) t' h0 (le_max_left _ _)).mono (le_max_right _ _)⟩

end GenStochasticProcess

end ISM

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Existence
import Mathlib.Tactic.FunProp

/-!
# The optimal portfolio depends continuously on the data
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix Topology

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}

/-- The data `(t, D, μ)`. -/
abbrev Param (n : ℕ) : Type := ℝ × ((Fin n → ℝ) × (Fin n → ℝ))

/-- The objective is jointly continuous in `(t, D, μ)` and `w`. -/
theorem continuous_objective (C : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun z : Param n × (Fin n → ℝ) => objective C z.1.2.1 z.1.2.2 z.1.1 z.2 := by
  simp only [objective_eq_sum]
  fun_prop

theorem grad_eq_sum (C : Matrix (Fin n) (Fin n) ℝ) (D μ : Fin n → ℝ) (t : ℝ) (w : Fin n → ℝ)
    (j : Fin n) : grad C D μ t w j = t * μ j - ∑ l, D j * C j l * D l * w l := by
  simp only [grad, Matrix.mulVec, dotProduct, scaledCov_apply]

/-- The gradient is jointly continuous in `(t, D, μ)` and `w`. -/
theorem continuous_grad (C : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    Continuous fun z : Param n × (Fin n → ℝ) => grad C z.1.2.1 z.1.2.2 z.1.1 z.2 j := by
  simp only [grad_eq_sum]
  fun_prop

/-- What holds for all data and portfolios near `(p₀, w₀)`, where `w₀` is optimal for the data
`p₀`, holds for the optimal portfolio of all data near `p₀`. Here `C` is positive definite and the
scaling in `p₀` is positive. -/
theorem eventually_of_isOptimal (hC : C.PosDef) {p₀ : Param n} (hD : ∀ j, 0 < p₀.2.1 j)
    {w₀ : Fin n → ℝ} (h₀ : IsOptimal C c p₀.2.1 p₀.2.2 p₀.1 w₀)
    {R : Param n → (Fin n → ℝ) → Prop}
    (hR : ∀ᶠ z : Param n × (Fin n → ℝ) in 𝓝 (p₀, w₀), R z.1 z.2) :
    ∀ᶠ p in 𝓝 p₀, ∀ w, IsOptimal C c p.2.1 p.2.2 p.1 w → R p w := by
  have key : ∀ᶠ p in 𝓝 p₀, ∀ w ∈ {w : Fin n → ℝ | Feasible c w},
      IsOptimal C c p.2.1 p.2.2 p.1 w → R p w := by
    refine (isCompact_feasible n c).eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases hyw : y = w₀
    · subst hyw
      exact hR.mono fun z hz _ => hz
    · have hno : ¬ IsOptimal C c p₀.2.1 p₀.2.2 p₀.1 y := fun h => hyw (h.unique hC hD h₀)
      have : ∃ v, Feasible c v ∧
          objective C p₀.2.1 p₀.2.2 p₀.1 y < objective C p₀.2.1 p₀.2.2 p₀.1 v := by
        by_contra hall
        push Not at hall
        exact hno ⟨hy, hall⟩
      obtain ⟨v, hv, hlt⟩ := this
      have h1 : ContinuousAt (fun z : Param n × (Fin n → ℝ) =>
          objective C z.1.2.1 z.1.2.2 z.1.1 z.2) (p₀, y) := (continuous_objective C).continuousAt
      have h2 : ContinuousAt (fun z : Param n × (Fin n → ℝ) =>
          objective C z.1.2.1 z.1.2.2 z.1.1 v) (p₀, y) :=
        ((continuous_objective C).comp (continuous_fst.prodMk continuous_const)).continuousAt
      filter_upwards [h1.eventually_lt h2 hlt] with z hz hopt
      exact absurd (hopt.2 v hv) (not_le.2 hz)
  exact key.mono fun p hp w hw => hp w hw.1 hw

/-- The optimal portfolio `W (t, D, μ)` is continuous in `(t, D, μ)` on `t > 0`, `D > 0`, for
positive definite `C`. -/
theorem continuousOn_optimal (hC : C.PosDef) (W : Param n → Fin n → ℝ)
    (hW : ∀ p : Param n, 0 < p.1 → (∀ j, 0 < p.2.1 j) → IsOptimal C c p.2.1 p.2.2 p.1 (W p)) :
    ContinuousOn W {p : Param n | 0 < p.1 ∧ ∀ j, 0 < p.2.1 j} := by
  intro p₀ hp₀ V hV
  have hR : ∀ᶠ z : Param n × (Fin n → ℝ) in 𝓝 (p₀, W p₀), z.2 ∈ V :=
    continuousAt_snd.eventually hV
  have h := eventually_of_isOptimal (R := fun _ w => w ∈ V) hC hp₀.2 (hW p₀ hp₀.1 hp₀.2) hR
  rw [Filter.mem_map]
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with p hp hmem
  exact hp _ (hW p hmem.1 hmem.2)

end PositionLimitsDestroyReentryGuaranteesProve

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Main
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests of the definitions and witnesses for the hypotheses

Every definition has a test that holds and one that fails. Every theorem of `Challenge.lean` that
has hypotheses has a witness that satisfies all of them.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve.Sanity

open Matrix PositionLimitsDestroyReentryGuaranteesProve

/-! ## Tests of the definitions -/

/-- The scaling multiplies entry `(i, j)` by `D i * D j`. -/
theorem scaledCov_holds :
    scaledCov !![2, 1; 1, 2] ![1, 3] = !![2, 3; 3, 18] := by
  ext i j
  rw [scaledCov_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- A scaling by `diag(1, 3)` changes the matrix. -/
theorem scaledCov_fails :
    scaledCov !![2, 1; 1, 2] ![1, 3] ≠ !![2, 1; 1, 2] := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [scaledCov_apply] at h01
  norm_num at h01

/-- A portfolio may touch both bounds, `0` and the position limit. -/
theorem feasible_holds : Feasible (3 / 4) ![0, 3 / 4, 1 / 4] := by
  refine ⟨by norm_num [Fin.sum_univ_three], fun j => ?_⟩
  fin_cases j <;> norm_num

/-- A weight above the position limit is not allowed. -/
theorem feasible_fails_limit : ¬ Feasible (3 / 4) ![0, 1, 0] := by
  intro h
  have := (h.2 1).2
  norm_num at this

/-- The budget must be spent exactly. -/
theorem feasible_fails_budget : ¬ Feasible (3 / 4) ![0, 1 / 2, 1 / 4] := by
  intro h
  have := h.1
  norm_num [Fin.sum_univ_three] at this

/-- Short positions are not allowed. -/
theorem feasible_fails_short : ¬ Feasible (3 / 4) ![-1 / 4, 3 / 4, 1 / 2] := by
  intro h
  have := (h.2 0).1
  norm_num at this

/-- Here `t μᵀw = 2 * (1 / 2 + 3 / 2) = 4` and `(1 / 2) wᵀ(D C D)w = 13 / 4`. -/
theorem objective_holds :
    objective !![2, 1; 1, 2] ![1, 3] ![1, 3] 2 ![1 / 2, 1 / 2] = 3 / 4 := by
  rw [objective, scaledCov_holds]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The risk term is not dropped. -/
theorem objective_fails :
    objective !![2, 1; 1, 2] ![1, 3] ![1, 3] 2 ![1 / 2, 1 / 2] ≠ 4 := by
  rw [objective_holds]
  norm_num

/-- The vertex `(0, 3/4, 1/4)` is optimal at `t = 1 / 8` in the first instance. -/
theorem isOptimal_holds :
    IsOptimal !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] (3 / 4) ![1, 1, 1] ![0, 5, -1] (1 / 8)
      ![0, 3 / 4, 1 / 4] :=
  negative_correlation_instance.2.2.1

/-- The same vertex is feasible but no longer optimal at `t = 1 / 10`. -/
theorem isOptimal_fails :
    ¬ IsOptimal !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] (3 / 4) ![1, 1, 1] ![0, 5, -1] (1 / 10)
      ![0, 3 / 4, 1 / 4] := by
  intro h
  have := h.2 _ negative_correlation_instance.2.1.1
  norm_num [objective, Matrix.mulVec, dotProduct, Fin.sum_univ_three, scaledCov_apply] at this

/-- Asset `0` re-enters in the first instance. -/
theorem reEnters_holds :
    ReEnters !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] (3 / 4) ![1, 1, 1] ![0, 5, -1] 0 :=
  negative_correlation_instance.2.2.2.2

/-- With the same limit, scaling and returns but uncorrelated assets, no asset re-enters. -/
theorem reEnters_fails (i : Fin 3) :
    ¬ ReEnters (1 : Matrix (Fin 3) (Fin 3) ℝ) (3 / 4) ![1, 1, 1] ![0, 5, -1] i :=
  not_reEnters_of_isDiag Matrix.PosDef.one Matrix.isDiag_one _ _
    (fun j => by fin_cases j <;> simp) i

/-! ## Witnesses for the hypotheses -/

theorem existsUnique_isOptimal_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (C : Matrix (Fin n) (Fin n) ℝ), ∃ _ : C.PosDef, ∃ (c : ℝ),
      ∃ _ : 1 / ((n : ℝ) - 1) ≤ c, ∃ (D : Fin n → ℝ), ∃ (_ : Fin n → ℝ), ∃ _ : ∀ j, 0 < D j,
      ∃ (_ : ℝ), True :=
  ⟨3, le_rfl, _, posDef_negative_instance, 3 / 4, by norm_num, fun _ => 1, ![0, 5, -1],
    fun _ => one_pos, 1, trivial⟩

/-- The limit is the lower endpoint `1 / (n - 1) = 1 / 2`. -/
theorem capped_safe_iff_diagonal_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (C : Matrix (Fin n) (Fin n) ℚ),
      ∃ _ : (C.map (fun x : ℚ => (x : ℝ))).PosDef, ∃ (c : ℚ),
      ∃ _ : 1 / ((n : ℚ) - 1) ≤ c, ∃ _ : c < 1, True := by
  refine ⟨3, le_rfl, !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1], ?_, 1 / 2, by norm_num,
    by norm_num, trivial⟩
  convert posDef_negative_instance using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem capped_safe_iff_diagonal_real_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (C : Matrix (Fin n) (Fin n) ℝ), ∃ _ : C.PosDef, ∃ (c : ℝ),
      ∃ _ : 1 / ((n : ℝ) - 1) ≤ c, ∃ _ : c < 1, True :=
  ⟨3, le_rfl, _, posDef_negative_instance, 1 / 2, by norm_num, by norm_num, trivial⟩

/-- Returns with a tie, `μ = (0, 1, 1)`, are allowed here. -/
theorem diagonal_support_antitone_nonvacuous :
    ∃ (n : ℕ), ∃ (C : Matrix (Fin n) (Fin n) ℝ), ∃ _ : C.PosDef, ∃ _ : C.IsDiag, ∃ (c : ℝ),
      ∃ (D : Fin n → ℝ), ∃ (μ : Fin n → ℝ), ∃ _ : ∀ j, 0 < D j, ∃ (s : ℝ), ∃ (t : ℝ),
      ∃ _ : 0 < s, ∃ _ : s ≤ t, ∃ (v : Fin n → ℝ), ∃ (w : Fin n → ℝ),
      ∃ _ : IsOptimal C c D μ s v, ∃ _ : IsOptimal C c D μ t w, True := by
  have hD : ∀ j, 0 < (![1, 1, 1] : Fin 3 → ℝ) j := by
    intro j
    fin_cases j <;> simp
  refine ⟨3, 1, Matrix.PosDef.one, Matrix.isDiag_one, 3 / 4, ![1, 1, 1], ![0, 1, 1], hD,
    1 / 4, 1, by norm_num, by norm_num, ![1 / 6, 5 / 12, 5 / 12], ![0, 1 / 2, 1 / 2], ?_, ?_,
    trivial⟩
  · refine isOptimal_three Matrix.PosDef.one hD (by norm_num) (fun j => ?_) (-1 / 6) (fun j => ?_)
    · fin_cases j <;> norm_num
    · right; left
      fin_cases j <;>
        norm_num [grad, Matrix.mulVec, dotProduct, Fin.sum_univ_three, scaledCov_apply,
          Matrix.one_apply]
  · refine isOptimal_three Matrix.PosDef.one hD (by norm_num) (fun j => ?_) (1 / 2) (fun j => ?_)
    · fin_cases j <;> norm_num
    · fin_cases j <;>
        norm_num [grad, Matrix.mulVec, dotProduct, Fin.sum_univ_three, scaledCov_apply,
          Matrix.one_apply]

theorem nondiagonal_open_reentry_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (C : Matrix (Fin n) (Fin n) ℝ), ∃ _ : C.PosDef, ∃ _ : ¬ C.IsDiag,
      ∃ (c : ℝ), ∃ _ : 1 / ((n : ℝ) - 1) ≤ c, ∃ _ : c < 1, True := by
  refine ⟨3, le_rfl, _, posDef_negative_instance, fun h => ?_, 1 / 2, by norm_num, by norm_num,
    trivial⟩
  have h12 := h (show (1 : Fin 3) ≠ 2 by decide)
  norm_num at h12

end PositionLimitsDestroyReentryGuaranteesProve.Sanity

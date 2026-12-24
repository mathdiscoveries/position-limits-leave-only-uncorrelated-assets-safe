/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Two concrete instances with three assets and position limit `3 / 4`
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix

theorem posDef_negative_instance :
    (!![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (by ext j; fin_cases j <;> simp [h])
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, Matrix.of_apply,
      Matrix.cons_val]
    rcases hx' with h | h | h <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 1 - x 2),
        sq_pos_of_ne_zero h]

theorem posDef_positive_instance :
    (!![1, 1 / 2, 0; 1 / 2, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (by ext j; fin_cases j <;> simp [h])
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, Matrix.of_apply,
      Matrix.cons_val]
    rcases hx' with h | h | h <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 0 + x 1),
        sq_pos_of_ne_zero h]

/-- A numerical check of optimality for three assets, by the multiplier criterion. -/
theorem isOptimal_three {C : Matrix (Fin 3) (Fin 3) ℝ} {c t : ℝ} {D μ w : Fin 3 → ℝ}
    (hC : C.PosDef) (hD : ∀ j, 0 < D j) (hsum : w 0 + w 1 + w 2 = 1)
    (hbox : ∀ j, 0 ≤ w j ∧ w j ≤ c) (ν : ℝ)
    (hν : ∀ j, (w j = 0 ∧ grad C D μ t w j ≤ ν) ∨ grad C D μ t w j = ν ∨
      (w j = c ∧ ν ≤ grad C D μ t w j)) :
    IsOptimal C c D μ t w := by
  refine isOptimal_of_multiplier (isSymm_of_posDef hC) (scaledCov_posDef hC hD).posSemidef
    ⟨by rw [Fin.sum_univ_three]; exact hsum, hbox⟩ ν (fun j hj => ?_) (fun j hj => ?_)
  · rcases hν j with h | h | h
    · exact absurd h.1 hj.ne'
    · exact h.ge
    · exact h.2
  · rcases hν j with h | h | h
    · exact h.2
    · exact h.le
    · exact absurd h.1 hj.ne

/-- Three assets with position limit `3 / 4` and `D` the identity. Assets `1` and `2` have
correlation `-1 / 2` and asset `0` is uncorrelated with both. With `μ = (0, 5, -1)` the optimal
portfolios at `t = 1 / 10`, `1 / 8` and `3 / 20` are as displayed, and asset `0` re-enters. -/
theorem negative_correlation_instance :
    (!![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosDef ∧
    IsOptimal !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] (3 / 4) ![1, 1, 1] ![0, 5, -1] (1 / 10)
      ![1 / 25, 17 / 25, 7 / 25] ∧
    IsOptimal !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] (3 / 4) ![1, 1, 1] ![0, 5, -1] (1 / 8)
      ![0, 3 / 4, 1 / 4] ∧
    IsOptimal !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] (3 / 4) ![1, 1, 1] ![0, 5, -1] (3 / 20)
      ![1 / 80, 3 / 4, 19 / 80] ∧
    ReEnters !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] (3 / 4) ![1, 1, 1] ![0, 5, -1] 0 := by
  have hD : ∀ j, 0 < (![1, 1, 1] : Fin 3 → ℝ) j := by
    intro j
    fin_cases j <;> simp
  have h1 : IsOptimal !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] (3 / 4) ![1, 1, 1] ![0, 5, -1]
      (1 / 10) ![1 / 25, 17 / 25, 7 / 25] := by
    refine isOptimal_three posDef_negative_instance hD (by norm_num) (fun j => ?_) (-1 / 25)
      (fun j => ?_)
    · fin_cases j <;> norm_num
    · right; left
      fin_cases j <;>
        norm_num [grad, Matrix.mulVec, dotProduct, Fin.sum_univ_three, scaledCov_apply]
  have h2 : IsOptimal !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] (3 / 4) ![1, 1, 1] ![0, 5, -1]
      (1 / 8) ![0, 3 / 4, 1 / 4] := by
    refine isOptimal_three posDef_negative_instance hD (by norm_num) (fun j => ?_) 0
      (fun j => ?_)
    · fin_cases j <;> norm_num
    · right; left
      fin_cases j <;>
        norm_num [grad, Matrix.mulVec, dotProduct, Fin.sum_univ_three, scaledCov_apply]
  have h3 : IsOptimal !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] (3 / 4) ![1, 1, 1] ![0, 5, -1]
      (3 / 20) ![1 / 80, 3 / 4, 19 / 80] := by
    refine isOptimal_three posDef_negative_instance hD (by norm_num) (fun j => ?_) (-1 / 80)
      (fun j => ?_)
    · fin_cases j <;> norm_num
    · fin_cases j <;>
        norm_num [grad, Matrix.mulVec, dotProduct, Fin.sum_univ_three, scaledCov_apply]
  exact ⟨posDef_negative_instance, h1, h2, h3, 1 / 10, 1 / 8, 3 / 20, _, _, _, by norm_num,
    by norm_num, by norm_num, h1, h2, h3, by norm_num, by norm_num, by norm_num⟩

/-- Three assets with position limit `3 / 4` and `D = diag(3, 1, 3)`. Assets `0` and `1` have
correlation `1 / 2` and asset `2` is uncorrelated with both. With `μ = (9/8, 3/4, 9/4)` the optimal
portfolios at `t = 9 / 10`, `1` and `11 / 10` are as displayed, and asset `0` re-enters. -/
theorem positive_correlation_instance :
    (!![1, 1 / 2, 0; 1 / 2, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosDef ∧
    IsOptimal !![1, 1 / 2, 0; 1 / 2, 1, 0; 0, 0, 1] (3 / 4) ![3, 1, 3] ![9 / 8, 3 / 4, 9 / 4]
      (9 / 10) ![1 / 160, 3 / 4, 39 / 160] ∧
    IsOptimal !![1, 1 / 2, 0; 1 / 2, 1, 0; 0, 0, 1] (3 / 4) ![3, 1, 3] ![9 / 8, 3 / 4, 9 / 4]
      1 ![0, 3 / 4, 1 / 4] ∧
    IsOptimal !![1, 1 / 2, 0; 1 / 2, 1, 0; 0, 0, 1] (3 / 4) ![3, 1, 3] ![9 / 8, 3 / 4, 9 / 4]
      (11 / 10) ![1 / 155, 903 / 1240, 329 / 1240] ∧
    ReEnters !![1, 1 / 2, 0; 1 / 2, 1, 0; 0, 0, 1] (3 / 4) ![3, 1, 3] ![9 / 8, 3 / 4, 9 / 4] 0 := by
  have hD : ∀ j, 0 < (![3, 1, 3] : Fin 3 → ℝ) j := by
    intro j
    fin_cases j <;> simp
  have h1 : IsOptimal !![1, 1 / 2, 0; 1 / 2, 1, 0; 0, 0, 1] (3 / 4) ![3, 1, 3]
      ![9 / 8, 3 / 4, 9 / 4] (9 / 10) ![1 / 160, 3 / 4, 39 / 160] := by
    refine isOptimal_three posDef_positive_instance hD (by norm_num) (fun j => ?_) (-27 / 160)
      (fun j => ?_)
    · fin_cases j <;> norm_num
    · fin_cases j <;>
        norm_num [grad, Matrix.mulVec, dotProduct, Fin.sum_univ_three, scaledCov_apply]
  have h2 : IsOptimal !![1, 1 / 2, 0; 1 / 2, 1, 0; 0, 0, 1] (3 / 4) ![3, 1, 3]
      ![9 / 8, 3 / 4, 9 / 4] 1 ![0, 3 / 4, 1 / 4] := by
    refine isOptimal_three posDef_positive_instance hD (by norm_num) (fun j => ?_) 0
      (fun j => ?_)
    · fin_cases j <;> norm_num
    · right; left
      fin_cases j <;>
        norm_num [grad, Matrix.mulVec, dotProduct, Fin.sum_univ_three, scaledCov_apply]
  have h3 : IsOptimal !![1, 1 / 2, 0; 1 / 2, 1, 0; 0, 0, 1] (3 / 4) ![3, 1, 3]
      ![9 / 8, 3 / 4, 9 / 4] (11 / 10) ![1 / 155, 903 / 1240, 329 / 1240] := by
    refine isOptimal_three posDef_positive_instance hD (by norm_num) (fun j => ?_) (27 / 310)
      (fun j => ?_)
    · fin_cases j <;> norm_num
    · fin_cases j <;>
        norm_num [grad, Matrix.mulVec, dotProduct, Fin.sum_univ_three, scaledCov_apply]
  exact ⟨posDef_positive_instance, h1, h2, h3, 9 / 10, 1, 11 / 10, _, _, _, by norm_num,
    by norm_num, by norm_num, h1, h2, h3, by norm_num, by norm_num, by norm_num⟩

end PositionLimitsDestroyReentryGuaranteesProve

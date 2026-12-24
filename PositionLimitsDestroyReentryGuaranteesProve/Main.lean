/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Diagonal
public import PositionLimitsDestroyReentryGuaranteesProve.Instances
public import PositionLimitsDestroyReentryGuaranteesProve.OpenSet

/-!
# Main results

For `n ≥ 3`, `C` symmetric positive definite and `1 / (n - 1) ≤ c < 1`, no asset re-enters for any
positive scaling `D` and any returns `μ` with pairwise distinct entries if and only if `C` is
diagonal. The statement is proved for rational data and for real data.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix

/-- **Main theorem, rational data.** Let `n ≥ 3`, let `C` be a rational symmetric positive definite
matrix and let `c` be rational with `1 / (n - 1) ≤ c < 1`. Then no asset re-enters for any positive
rational `D` and any rational `μ` with pairwise distinct entries if and only if `C` is diagonal.
The risk tolerances and the portfolios are real. -/
theorem capped_safe_iff_diagonal (n : ℕ) (hn : 3 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
    (hC : (C.map (fun x : ℚ => (x : ℝ))).PosDef) (c : ℚ) (hc₁ : 1 / ((n : ℚ) - 1) ≤ c)
    (hc₂ : c < 1) :
    (∀ D μ : Fin n → ℚ, (∀ j, 0 < D j) → Function.Injective μ → ∀ i,
      ¬ ReEnters (C.map (fun x : ℚ => (x : ℝ))) (c : ℝ) (fun j => (D j : ℝ))
        (fun j => (μ j : ℝ)) i) ↔
    C.IsDiag := by
  constructor
  · intro hsafe
    by_contra hdiag
    obtain ⟨D, μ, hD, hμ, i, hi⟩ := exists_reEnters_rat hn hC hdiag hc₁ hc₂
    exact hsafe D μ hD hμ i hi
  · intro hdiag D μ hD _ i
    exact not_reEnters_of_isDiag hC (hdiag.map Rat.cast_zero) _ _ (fun j => Rat.cast_pos.2 (hD j)) i

/-- **Main theorem, real data.** Let `n ≥ 3`, let `C` be a real symmetric positive definite matrix
and let `c` be real with `1 / (n - 1) ≤ c < 1`. Then no asset re-enters for any positive real `D`
and any real `μ` with pairwise distinct entries if and only if `C` is diagonal. -/
theorem capped_safe_iff_diagonal_real (n : ℕ) (hn : 3 ≤ n) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosDef) (c : ℝ) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1) :
    (∀ D μ : Fin n → ℝ, (∀ j, 0 < D j) → Function.Injective μ → ∀ i, ¬ ReEnters C c D μ i) ↔
    C.IsDiag := by
  constructor
  · intro hsafe
    by_contra hdiag
    obtain ⟨D, μ, hD, hμ, i, hi⟩ := exists_reEnters_real hn hC hdiag hc₁ hc₂
    exact hsafe D μ hD hμ i hi
  · intro hdiag D μ hD _ i
    exact not_reEnters_of_isDiag hC hdiag c μ hD i

end PositionLimitsDestroyReentryGuaranteesProve

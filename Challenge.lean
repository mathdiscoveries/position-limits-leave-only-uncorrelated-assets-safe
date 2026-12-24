/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Position limits and portfolio re-entry: statements

An investor with risk tolerance `t > 0` holds the portfolio `w(t)` that maximizes
`t μᵀw - (1/2) wᵀ(D C D)w` subject to `∑ j, w j = 1` and `0 ≤ w j ≤ c` for every asset `j`. Asset
`i` re-enters if its weight is positive, then zero, then positive again at some
`0 < t₁ < t₂ < t₃`. The pair `(C, c)` is safe if no asset re-enters, whatever the positive scalings
`D` and the pairwise distinct expected returns `μ`.

For `n ≥ 3` assets, a symmetric positive definite `C` and a position limit `c` with
`1 / (n - 1) ≤ c < 1`, the pair `(C, c)` is safe if and only if `C` is diagonal. This file states
that theorem for rational data and for real data, its two supplements and two concrete instances.
In Mathlib, `Matrix.PosDef` includes symmetry.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix

/-! ## Definitions -/

/-- The covariance matrix `D C D`, where `D` is the diagonal matrix with diagonal entries `D j`.
Its `(i, j)` entry is `D i * C i j * D j`. -/
def scaledCov {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal D * C * Matrix.diagonal D

/-- `w` lies in the polytope `P_c`: its entries sum to `1` and each lies between `0` and the
position limit `c`, both ends included. -/
def Feasible {n : ℕ} (c : ℝ) (w : Fin n → ℝ) : Prop :=
  ∑ j, w j = 1 ∧ ∀ j, 0 ≤ w j ∧ w j ≤ c

/-- The mean-variance objective `t μᵀw - (1/2) wᵀ(D C D)w` at risk tolerance `t`. -/
noncomputable def objective {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (D μ : Fin n → ℝ) (t : ℝ)
    (w : Fin n → ℝ) : ℝ :=
  t * (μ ⬝ᵥ w) - (1 / 2) * (w ⬝ᵥ scaledCov C D *ᵥ w)

/-- `w` maximizes the objective over the polytope `P_c`. The theorem `existsUnique_isOptimal`
shows that, for `n ≥ 3`, `C` positive definite, `D` positive and `1 / (n - 1) ≤ c`, there is
exactly one such `w` at each `t`. It is the portfolio `w(t)`. -/
def IsOptimal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (D μ : Fin n → ℝ) (t : ℝ)
    (w : Fin n → ℝ) : Prop :=
  Feasible c w ∧ ∀ v, Feasible c v → objective C D μ t v ≤ objective C D μ t w

/-- Asset `i` re-enters: at some risk tolerances `0 < t₁ < t₂ < t₃` the optimal portfolios
`w₁`, `w₂`, `w₃` hold a positive, a zero and again a positive amount of asset `i`. -/
def ReEnters {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (D μ : Fin n → ℝ) (i : Fin n) : Prop :=
  ∃ t₁ t₂ t₃ : ℝ, ∃ w₁ w₂ w₃ : Fin n → ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧
    IsOptimal C c D μ t₁ w₁ ∧ IsOptimal C c D μ t₂ w₂ ∧ IsOptimal C c D μ t₃ w₃ ∧
    0 < w₁ i ∧ w₂ i = 0 ∧ 0 < w₃ i

/-! ## The portfolio is well defined -/

/-- For `n ≥ 3`, `C` positive definite, `D` positive, any real `μ` and `1 / (n - 1) ≤ c`, there is
exactly one optimal portfolio at each real `t`. -/
theorem existsUnique_isOptimal (n : ℕ) (hn : 3 ≤ n) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef)
    (c : ℝ) (hc : 1 / ((n : ℝ) - 1) ≤ c) (D μ : Fin n → ℝ) (hD : ∀ j, 0 < D j) (t : ℝ) :
    ∃! w, IsOptimal C c D μ t w := by
  sorry

/-! ## The theorem -/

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
  sorry

/-- **Main theorem, real data.** Let `n ≥ 3`, let `C` be a real symmetric positive definite matrix
and let `c` be real with `1 / (n - 1) ≤ c < 1`. Then no asset re-enters for any positive real `D`
and any real `μ` with pairwise distinct entries if and only if `C` is diagonal. -/
theorem capped_safe_iff_diagonal_real (n : ℕ) (hn : 3 ≤ n) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosDef) (c : ℝ) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1) :
    (∀ D μ : Fin n → ℝ, (∀ j, 0 < D j) → Function.Injective μ → ∀ i, ¬ ReEnters C c D μ i) ↔
    C.IsDiag := by
  sorry

/-! ## The supplements -/

/-- For a diagonal positive definite `C`, positive `D` and any real `μ`, whose entries may
coincide, the set of assets held is non-increasing in the risk tolerance `t > 0`. The number of
assets `n` and the position limit `c` are arbitrary. -/
theorem diagonal_support_antitone (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef)
    (hdiag : C.IsDiag) (c : ℝ) (D μ : Fin n → ℝ) (hD : ∀ j, 0 < D j) (s t : ℝ) (hs : 0 < s)
    (hst : s ≤ t) (v w : Fin n → ℝ) (hv : IsOptimal C c D μ s v) (hw : IsOptimal C c D μ t w) :
    {i | 0 < w i} ⊆ {i | 0 < v i} := by
  sorry

/-- Let `n ≥ 3`, let `C` be a real symmetric positive definite matrix that is not diagonal, and let
`c` be real with `1 / (n - 1) ≤ c < 1`. Then there are an asset `i` and a nonempty open set `U` of
pairs `(D, μ)`, all with positive `D`, such that for every pair in `U` asset `i` re-enters, and its
weight is zero on a whole interval `[a, b]` with `a < b`, which lies between two risk tolerances
`t₁ < a` and `t₃ > b`, both positive, at which its weight is positive. -/
theorem nondiagonal_open_reentry (n : ℕ) (hn : 3 ≤ n) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosDef) (hdiag : ¬ C.IsDiag) (c : ℝ) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1) :
    ∃ i : Fin n, ∃ U : Set ((Fin n → ℝ) × (Fin n → ℝ)), IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, (∀ j, 0 < p.1 j) ∧ ReEnters C c p.1 p.2 i ∧
        ∃ t₁ a b t₃ : ℝ, 0 < t₁ ∧ t₁ < a ∧ a < b ∧ b < t₃ ∧
          (∃ w, IsOptimal C c p.1 p.2 t₁ w ∧ 0 < w i) ∧
          (∀ t ∈ Set.Icc a b, ∃ w, IsOptimal C c p.1 p.2 t w ∧ w i = 0) ∧
          ∃ w, IsOptimal C c p.1 p.2 t₃ w ∧ 0 < w i := by
  sorry

/-! ## Two concrete instances -/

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
  sorry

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
  sorry

end PositionLimitsDestroyReentryGuaranteesProve

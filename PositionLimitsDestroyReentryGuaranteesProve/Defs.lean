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
# Capped mean-variance portfolios: definitions

There are `n` assets, indexed by `Fin n`. The covariance matrix is `D C D`, where `C` is a
symmetric positive definite matrix and `D` is a diagonal matrix of positive volatility scalings,
given by its diagonal `D : Fin n → ℝ`. The expected returns are `μ`, the position limit is `c`,
and `t` is the risk tolerance.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix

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

end PositionLimitsDestroyReentryGuaranteesProve

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exchange criterion

For a symmetric `C` such that `D C D` is positive semidefinite, a feasible `w` is optimal at `t` if
and only if the gradient `g = tμ - (D C D)w` satisfies `g r ≤ g p` whenever `w p > 0` and `w r < c`.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {c t : ℝ} {D μ w : Fin n → ℝ}

/-- The gradient `tμ - (D C D)w` of the objective at `w`. -/
def grad (C : Matrix (Fin n) (Fin n) ℝ) (D μ : Fin n → ℝ) (t : ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun j => t * μ j - (scaledCov C D *ᵥ w) j

theorem scaledCov_apply (C : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (i j : Fin n) :
    scaledCov C D i j = D i * C i j * D j := by
  simp [scaledCov, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem scaledCov_isSymm (hC : C.IsSymm) (D : Fin n → ℝ) : (scaledCov C D).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, scaledCov_apply, scaledCov_apply, hC.apply i j]
  ring

theorem isSymm_of_posDef (hC : C.PosDef) : C.IsSymm := by
  have h := hC.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- A positive scaling keeps a positive definite matrix positive definite. -/
theorem scaledCov_posDef (hC : C.PosDef) (hD : ∀ j, 0 < D j) : (scaledCov C D).PosDef := by
  have hinj : Function.Injective (Matrix.diagonal D).mulVec := by
    intro x y hxy
    funext j
    have h := congrFun hxy j
    simp only [Matrix.mulVec_diagonal] at h
    exact mul_left_cancel₀ (hD j).ne' h
  have h := hC.conjTranspose_mul_mul_same hinj
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose] at h

/-- The objective is quadratic, so its expansion at `w` is exact. -/
theorem objective_add (hC : C.IsSymm) (D μ : Fin n → ℝ) (t : ℝ) (w u : Fin n → ℝ) :
    objective C D μ t (w + u) = objective C D μ t w + grad C D μ t w ⬝ᵥ u
      - (1 / 2) * (u ⬝ᵥ scaledCov C D *ᵥ u) := by
  have hs : w ⬝ᵥ scaledCov C D *ᵥ u = (scaledCov C D *ᵥ w) ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (scaledCov_isSymm hC D).eq]
  have hs' : u ⬝ᵥ scaledCov C D *ᵥ w = (scaledCov C D *ᵥ w) ⬝ᵥ u := dotProduct_comm _ _
  have hg : grad C D μ t w ⬝ᵥ u = t * (μ ⬝ᵥ u) - (scaledCov C D *ᵥ w) ⬝ᵥ u := by
    have : grad C D μ t w = t • μ - scaledCov C D *ᵥ w := rfl
    rw [this, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [objective, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hs, hs', hg]
  ring

/-- With a multiplier `ν` for the budget, no feasible direction increases the linear part. -/
theorem dotProduct_sub_nonpos_of_multiplier {g v : Fin n → ℝ} (hw : Feasible c w)
    (hv : Feasible c v) (ν : ℝ) (hpos : ∀ j, 0 < w j → ν ≤ g j) (hcap : ∀ j, w j < c → g j ≤ ν) :
    g ⬝ᵥ (v - w) ≤ 0 := by
  have hsum : ∑ j, ν * (v - w) j = 0 := by
    rw [← Finset.mul_sum]
    simp [Finset.sum_sub_distrib, hv.1, hw.1]
  rw [← hsum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.sub_apply]
  rcases lt_trichotomy (v j) (w j) with h | h | h
  · have := hpos j (lt_of_le_of_lt (hv.2 j).1 h)
    nlinarith
  · simp [h]
  · have := hcap j (lt_of_lt_of_le h (hv.2 j).2)
    nlinarith

/-- A feasible portfolio holds some asset. -/
theorem Feasible.exists_pos (hw : Feasible c w) : ∃ p, 0 < w p := by
  by_contra hemp
  push Not at hemp
  have h0 : ∑ j, w j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hemp j) (hw.2 j).1
  rw [hw.1] at h0
  exact one_ne_zero h0

/-- The exchange criterion gives a multiplier for the budget. -/
theorem exists_multiplier_of_exchange {g : Fin n → ℝ} (hw : Feasible c w)
    (h : ∀ p r, 0 < w p → w r < c → g r ≤ g p) :
    ∃ ν, (∀ j, 0 < w j → ν ≤ g j) ∧ ∀ j, w j < c → g j ≤ ν := by
  have hne : (Finset.univ.filter fun p => 0 < w p).Nonempty := by
    obtain ⟨p, hp⟩ := hw.exists_pos
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ g hne
  exact ⟨g p, fun j hj => hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩),
    fun j hj => h p j (Finset.mem_filter.1 hp).2 hj⟩

/-- Sufficiency, with an explicit multiplier `ν` for the budget. -/
theorem isOptimal_of_multiplier (hC : C.IsSymm) (hQ : (scaledCov C D).PosSemidef)
    (hw : Feasible c w) (ν : ℝ) (hpos : ∀ j, 0 < w j → ν ≤ grad C D μ t w j)
    (hcap : ∀ j, w j < c → grad C D μ t w j ≤ ν) : IsOptimal C c D μ t w := by
  refine ⟨hw, fun v hv => ?_⟩
  have hexp := objective_add hC D μ t w (v - w)
  rw [add_sub_cancel] at hexp
  have hq : 0 ≤ (v - w) ⬝ᵥ scaledCov C D *ᵥ (v - w) := by
    simpa using hQ.dotProduct_mulVec_nonneg (v - w)
  have hlin := dotProduct_sub_nonpos_of_multiplier hw hv ν hpos hcap
  linarith

/-- Sufficiency of the exchange criterion. -/
theorem isOptimal_of_exchange (hC : C.IsSymm) (hQ : (scaledCov C D).PosSemidef)
    (hw : Feasible c w)
    (h : ∀ p r, 0 < w p → w r < c → grad C D μ t w r ≤ grad C D μ t w p) :
    IsOptimal C c D μ t w := by
  obtain ⟨ν, h1, h2⟩ := exists_multiplier_of_exchange hw h
  exact isOptimal_of_multiplier hC hQ hw ν h1 h2

/-- Necessity of the exchange criterion. -/
theorem IsOptimal.exchange (hC : C.IsSymm) (h : IsOptimal C c D μ t w) {p r : Fin n}
    (hp : 0 < w p) (hr : w r < c) : grad C D μ t w r ≤ grad C D μ t w p := by
  classical
  rcases eq_or_ne p r with rfl | hpr
  · exact le_rfl
  by_contra hlt
  rw [not_le] at hlt
  set δ := grad C D μ t w r - grad C D μ t w p with hδ
  have hδ0 : 0 < δ := sub_pos.2 hlt
  set u : Fin n → ℝ := Pi.single r 1 - Pi.single p 1 with hu
  set K := u ⬝ᵥ scaledCov C D *ᵥ u with hK
  have hgu : grad C D μ t w ⬝ᵥ u = δ := by
    simp [hu, hδ, dotProduct_sub]
  -- move a small amount `ε` from asset `p` to asset `r`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ w p → ε ≤ c - w r → ε * δ ≤ ε ^ 2 / 2 * K := by
    intro ε hε h1 h2
    have hfeas : Feasible c (w + ε • u) := by
      refine ⟨?_, fun j => ?_⟩
      · simp [hu, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h.1.1]
      · have hj := h.1.2 j
        rcases eq_or_ne j r with rfl | hjr
        · simp only [hu, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hpr.symm, smul_eq_mul]
          constructor <;> linarith
        · rcases eq_or_ne j p with rfl | hjp
          · simp only [hu, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hpr, smul_eq_mul]
            constructor <;> linarith
          · simpa [hu, hjr, hjp] using hj
    have hle := h.2 _ hfeas
    rw [objective_add hC, dotProduct_smul, hgu, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, ← hK] at hle
    simp only [smul_eq_mul] at hle
    nlinarith
  have hK1 : 0 < |K| + 1 := by positivity
  set ε := min (min (w p) (c - w r)) (δ / (|K| + 1)) with hε
  have hε0 : 0 < ε := lt_min (lt_min hp (sub_pos.2 hr)) (div_pos hδ0 hK1)
  have h3 := key ε hε0 ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
  have h4 : ε * (|K| + 1) ≤ δ := (le_div_iff₀ hK1).1 (min_le_right _ _)
  have h5 : δ ≤ ε / 2 * K := by
    have : ε * δ ≤ ε * (ε / 2 * K) := by linarith [h3, show ε ^ 2 / 2 * K = ε * (ε / 2 * K) by ring]
    exact le_of_mul_le_mul_left this hε0
  have h6 : ε / 2 * K ≤ ε / 2 * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
  nlinarith [abs_nonneg K]

/-- The exchange criterion, for positive definite `C` and positive `D`. -/
theorem isOptimal_iff_exchange (hC : C.PosDef) (hD : ∀ j, 0 < D j) :
    IsOptimal C c D μ t w ↔ Feasible c w ∧
      ∀ p r, 0 < w p → w r < c → grad C D μ t w r ≤ grad C D μ t w p :=
  ⟨fun h => ⟨h.1, fun _ _ hp hr => h.exchange (isSymm_of_posDef hC) hp hr⟩,
    fun h => isOptimal_of_exchange (isSymm_of_posDef hC) (scaledCov_posDef hC hD).posSemidef
      h.1 h.2⟩

/-- Let `C` be positive definite, `D` positive and `w` feasible. If `μ j ≥ (D C D w) j` whenever
`w j > 0`, and `μ j ≤ (D C D w) j` whenever `w j < c`, then `w` is optimal at `t = 1`. The
multiplier of the budget is `0`. -/
theorem isOptimal_one_of_returns {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} {D μ w : Fin n → ℝ}
    (hC : C.PosDef) (hD : ∀ j, 0 < D j) (hw : Feasible c w)
    (hpos : ∀ j, 0 < w j → (scaledCov C D *ᵥ w) j ≤ μ j)
    (hcap : ∀ j, w j < c → μ j ≤ (scaledCov C D *ᵥ w) j) : IsOptimal C c D μ 1 w := by
  refine isOptimal_of_multiplier (isSymm_of_posDef hC) (scaledCov_posDef hC hD).posSemidef hw 0
    (fun j hj => ?_) fun j hj => ?_
  · simpa [grad] using hpos j hj
  · simpa [grad] using hcap j hj

end PositionLimitsDestroyReentryGuaranteesProve

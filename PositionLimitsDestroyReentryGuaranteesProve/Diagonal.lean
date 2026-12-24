/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Exchange
import Mathlib.Tactic.Linarith

/-!
# Uncorrelated assets: supports are nested

If `C` is diagonal and positive definite and `D` is positive, an asset with weight `0` at some
risk tolerance `t > 0` has weight `0` at every larger one.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix

theorem scaledCov_mulVec_of_isDiag {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hdiag : C.IsDiag)
    (D w : Fin n → ℝ) (j : Fin n) : (scaledCov C D *ᵥ w) j = D j * C j j * D j * w j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [scaledCov_apply]
  · intro k _ hk
    rw [scaledCov_apply, hdiag hk.symm]
    ring
  · exact fun h => absurd (Finset.mem_univ j) h

/-- Formula (1). For a diagonal positive definite `C`, positive `D` and `t > 0`, a feasible `w` is
optimal at `t` if and only if, for some `θ`, every `w j` is `t (μ j - θ) / q j` clipped to the
interval from `0` to `c`, where `q j = D j * C j j * D j`. -/
theorem isOptimal_iff_clip {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (hdiag : C.IsDiag) {c t : ℝ} {D μ w : Fin n → ℝ} (hD : ∀ j, 0 < D j) (ht : 0 < t)
    (hw : Feasible c w) : IsOptimal C c D μ t w ↔
      ∃ θ, ∀ j, w j = min (max (t * (μ j - θ) / (D j * C j j * D j)) 0) c := by
  have hsymm := isSymm_of_posDef hC
  have hq : ∀ j, 0 < D j * C j j * D j := fun j => mul_pos (mul_pos (hD j) hC.diag_pos) (hD j)
  have hc : 0 < c := by
    obtain ⟨p, hp⟩ := hw.exists_pos
    exact hp.trans_le (hw.2 p).2
  have hg : ∀ j, grad C D μ t w j = t * μ j - D j * C j j * D j * w j := fun j => by
    rw [grad, scaledCov_mulVec_of_isDiag hdiag]
  constructor
  · intro h
    obtain ⟨ν, h1, h2⟩ := exists_multiplier_of_exchange hw fun _ _ hp hr => h.exchange hsymm hp hr
    refine ⟨ν / t, fun j => ?_⟩
    have hx : t * (μ j - ν / t) = t * μ j - ν := by
      rw [mul_sub, mul_div_cancel₀ _ ht.ne']
    rw [hx]
    have g1 := h1 j
    have g2 := h2 j
    rw [hg] at g1 g2
    rcases (hw.2 j).1.eq_or_lt with h0 | h0
    · -- weight `0`
      have h3 := g2 (by rw [← h0]; exact hc)
      rw [← h0, mul_zero, sub_zero] at h3
      rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (hq j).le),
        min_eq_left hc.le, ← h0]
    · have h3 : w j ≤ (t * μ j - ν) / (D j * C j j * D j) := by
        rw [le_div_iff₀ (hq j)]
        linarith [g1 h0]
      rw [max_eq_left (h0.le.trans h3)]
      rcases (hw.2 j).2.eq_or_lt with h4 | h4
      · rw [min_eq_right (h4 ▸ h3), h4]
      · have h5 : (t * μ j - ν) / (D j * C j j * D j) ≤ w j := by
          rw [div_le_iff₀ (hq j)]
          linarith [g2 h4]
        rw [min_eq_left (h5.trans h4.le)]
        exact le_antisymm h3 h5
  · rintro ⟨θ, h⟩
    refine isOptimal_of_multiplier hsymm (scaledCov_posDef hC hD).posSemidef hw (t * θ)
      (fun j hj => ?_) (fun j hj => ?_)
    · rw [hg]
      have h1 : 0 < max (t * (μ j - θ) / (D j * C j j * D j)) 0 := by
        have := h j ▸ hj
        exact this.trans_le (min_le_left _ _)
      have h2 : 0 < t * (μ j - θ) / (D j * C j j * D j) := by
        rcases lt_max_iff.1 h1 with h3 | h3
        · exact h3
        · exact absurd h3 (lt_irrefl _)
      have h3 : w j ≤ t * (μ j - θ) / (D j * C j j * D j) := by
        rw [h j, max_eq_left h2.le]
        exact min_le_left _ _
      rw [le_div_iff₀ (hq j)] at h3
      linarith
    · rw [hg]
      have h1 : t * (μ j - θ) / (D j * C j j * D j) ≤ w j := by
        rcases min_choice (max (t * (μ j - θ) / (D j * C j j * D j)) 0) c with h2 | h2
        · rw [h j, h2]
          exact le_max_left _ _
        · rw [h j, h2] at hj
          exact absurd hj (lt_irrefl _)
      rw [div_le_iff₀ (hq j)] at h1
      linarith

/-- For a diagonal positive definite `C`, positive `D` and any real `μ`, whose entries may
coincide, the set of assets held is non-increasing in the risk tolerance `t > 0`. The number of
assets `n` and the position limit `c` are arbitrary. -/
theorem diagonal_support_antitone (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef)
    (hdiag : C.IsDiag) (c : ℝ) (D μ : Fin n → ℝ) (hD : ∀ j, 0 < D j) (s t : ℝ) (hs : 0 < s)
    (hst : s ≤ t) (v w : Fin n → ℝ) (hv : IsOptimal C c D μ s v) (hw : IsOptimal C c D μ t w) :
    {i | 0 < w i} ⊆ {i | 0 < v i} := by
  intro i hi
  have hwi : 0 < w i := hi
  by_contra hvi
  have hvi0 : v i = 0 := le_antisymm (not_lt.1 hvi) (hv.1.2 i).1
  have hsymm := isSymm_of_posDef hC
  have hc : 0 < c := lt_of_lt_of_le hwi (hw.1.2 i).2
  have hq : ∀ j, 0 < D j * C j j * D j := fun j => mul_pos (mul_pos (hD j) hC.diag_pos) (hD j)
  have hle : ∀ j, v j ≤ w j := by
    intro j
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hv.exchange hsymm (p := j) (r := i) (lt_of_le_of_lt (hw.1.2 j).1 hlt)
      (by rw [hvi0]; exact hc)
    have h2 := hw.exchange hsymm (p := i) (r := j) hwi (lt_of_lt_of_le hlt (hv.1.2 j).2)
    simp only [grad, scaledCov_mulVec_of_isDiag hdiag, hvi0, mul_zero, sub_zero] at h1 h2
    have h3 := mul_pos (hq i) hwi
    have h4 := mul_lt_mul_of_pos_left hlt (hq j)
    have h5 := mul_nonneg (hq j).le (hw.1.2 j).1
    have h6 : 0 < μ j - μ i := by
      by_contra hneg
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hst h6.le]
  have := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
    ⟨i, Finset.mem_univ i, by rw [hvi0]; exact hwi⟩
  rw [hv.1.1, hw.1.1] at this
  exact lt_irrefl _ this

/-- For a diagonal positive definite `C` and positive `D`, no asset re-enters. -/
theorem not_reEnters_of_isDiag {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (hdiag : C.IsDiag) (c : ℝ) {D : Fin n → ℝ} (μ : Fin n → ℝ) (hD : ∀ j, 0 < D j) (i : Fin n) :
    ¬ ReEnters C c D μ i := by
  rintro ⟨t₁, t₂, t₃, w₁, w₂, w₃, h1, h12, h23, -, o2, o3, -, z2, p3⟩
  have h : 0 < w₂ i := diagonal_support_antitone n C hC hdiag c D μ hD t₂ t₃ (h1.trans h12) h23.le
    w₂ w₃ o2 o3 p3
  exact h.ne' z2

end PositionLimitsDestroyReentryGuaranteesProve

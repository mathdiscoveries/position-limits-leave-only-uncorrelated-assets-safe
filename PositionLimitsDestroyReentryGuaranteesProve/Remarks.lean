/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A redundant limit

At `c = 1` the limit is redundant, because nonnegative weights with sum `1` are at most `1`. If
`C` is positive definite with no positive off-diagonal entry and `D` is positive, no asset
re-enters then. The covariance matrix of the first instance is of this kind, and yet for every
limit `c` with `1 / 2 ≤ c < 1` some asset re-enters for some data. The file also records the
numbers behind the first instance.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {D μ : Fin n → ℝ}

/-- If `Q` is positive definite with no positive off-diagonal entry, `y` is nonnegative,
`Q x = a` where `x` is positive, `b ≤ Q y`, and `a ≤ b`, then `x ≤ y`. -/
theorem le_of_mulVec_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (hoff : ∀ j l, j ≠ l → Q j l ≤ 0) {x y a b : Fin n → ℝ} (hy : ∀ j, 0 ≤ y j)
    (hxa : ∀ j, 0 < x j → (Q *ᵥ x) j = a j) (hyb : ∀ j, b j ≤ (Q *ᵥ y) j) (hab : ∀ j, a j ≤ b j)
    (j : Fin n) : x j ≤ y j := by
  set z : Fin n → ℝ := fun j => max (x j - y j) 0 with hz
  set u : Fin n → ℝ := fun j => max (y j - x j) 0 with hu
  have hzu : z = (x - y) + u := by
    funext l
    simp only [hz, hu, Pi.add_apply, Pi.sub_apply]
    rcases le_total (x l) (y l) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  have h1 : z ⬝ᵥ Q *ᵥ (x - y) ≤ 0 := by
    refine Finset.sum_nonpos fun l _ => ?_
    rcases le_or_gt (x l) (y l) with h | h
    · have : z l = 0 := max_eq_right (by linarith)
      rw [this, zero_mul]
    · refine mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) ?_
      rw [Matrix.mulVec_sub, Pi.sub_apply, hxa l ((hy l).trans_lt h)]
      linarith [hyb l, hab l]
  have h2 : z ⬝ᵥ Q *ᵥ u ≤ 0 := by
    refine Finset.sum_nonpos fun l _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_nonpos fun k _ => ?_
    have hzl : 0 ≤ z l := le_max_right _ _
    have huk : 0 ≤ u k := le_max_right _ _
    by_cases hlk : l = k
    · subst hlk
      have : z l * u l = 0 := by
        simp only [hz, hu]
        rcases le_total (x l) (y l) with h | h
        · rw [max_eq_right (by linarith : x l - y l ≤ 0), zero_mul]
        · rw [max_eq_right (by linarith : y l - x l ≤ 0), mul_zero]
      have : z l * (Q l l * u l) = Q l l * (z l * u l) := by ring
      rw [this, ‹z l * u l = 0›, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos hzl (mul_nonpos_of_nonpos_of_nonneg (hoff l k hlk) huk)
  have h3 : z = 0 := by
    by_contra hne
    have h4 := hQ.dotProduct_mulVec_pos hne
    rw [star_trivial] at h4
    nth_rewrite 2 [hzu] at h4
    rw [Matrix.mulVec_add, dotProduct_add] at h4
    linarith
  have h5 := congrFun h3 j
  have h6 : x j - y j ≤ z j := le_max_left _ _
  rw [h5, Pi.zero_apply] at h6
  linarith

/-- At `c = 1`, for positive definite `C`, an optimal portfolio has a multiplier that bounds the
whole gradient. -/
theorem IsOptimal.exists_multiplier_one {t : ℝ} {w : Fin n → ℝ} (hC : C.PosDef)
    (h : IsOptimal C 1 D μ t w) :
    ∃ ν, (∀ j, 0 < w j → grad C D μ t w j = ν) ∧ ∀ j, grad C D μ t w j ≤ ν := by
  classical
  obtain ⟨p, hp⟩ := h.1.exists_pos
  have hle : ∀ q, 0 < w q → ∀ j, grad C D μ t w j ≤ grad C D μ t w q := by
    intro q hq j
    by_cases hjq : j = q
    · rw [hjq]
    · refine h.exchange (isSymm_of_posDef hC) hq ?_
      have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ j)
      have h2 : w q ≤ ∑ l ∈ Finset.univ.erase j, w l :=
        Finset.single_le_sum (fun l _ => (h.1.2 l).1)
          (Finset.mem_erase.2 ⟨Ne.symm hjq, Finset.mem_univ q⟩)
      rw [h.1.1] at h1
      linarith
  exact ⟨grad C D μ t w p, fun j hj => le_antisymm (hle p hp j) (hle j hj p), hle p hp⟩

/-- With the redundant limit `c = 1`: if `C` is positive definite with no positive off-diagonal
entry and `D` is positive, no asset re-enters, whatever `μ` is. -/
theorem not_reEnters_one_of_nonpos (hC : C.PosDef) (hoff : ∀ j l, j ≠ l → C j l ≤ 0)
    (hD : ∀ j, 0 < D j) (i : Fin n) : ¬ ReEnters C 1 D μ i := by
  rintro ⟨t₁, t₂, t₃, _, v, w, h1, h12, h23, -, hv, hw, -, hv0, hw0⟩
  have hs : 0 < t₂ := h1.trans h12
  have ht : 0 < t₃ := hs.trans h23
  have hQ := scaledCov_posDef hC hD
  have hQoff : ∀ j l, j ≠ l → scaledCov C D j l ≤ 0 := by
    intro j l hjl
    rw [scaledCov_apply]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hD j).le (hoff j l hjl)) (hD l).le
  -- divide the portfolio by the risk tolerance
  have scale : ∀ {t : ℝ} {x : Fin n → ℝ}, 0 < t → IsOptimal C 1 D μ t x →
      ∃ θ, (∀ j, 0 < (t⁻¹ • x) j → (scaledCov C D *ᵥ (t⁻¹ • x)) j = μ j - θ) ∧
        (∀ j, μ j - θ ≤ (scaledCov C D *ᵥ (t⁻¹ • x)) j) ∧ (∀ j, 0 ≤ (t⁻¹ • x) j) ∧
        ∑ j, (t⁻¹ • x) j = t⁻¹ := by
    intro t x ht hx
    obtain ⟨ν, a1, a2⟩ := hx.exists_multiplier_one hC
    have hti : 0 < t⁻¹ := inv_pos.2 ht
    have hmul : ∀ j, (scaledCov C D *ᵥ (t⁻¹ • x)) j = μ j - t⁻¹ * grad C D μ t x j := by
      intro j
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, grad, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ ht.ne', one_mul]
      ring
    refine ⟨t⁻¹ * ν, fun j hj => ?_, fun j => ?_, fun j => ?_, ?_⟩
    · rw [hmul, a1 j (by simpa [hti] using hj)]
    · rw [hmul]
      linarith [mul_le_mul_of_nonneg_left (a2 j) hti.le]
    · exact mul_nonneg hti.le (hx.1.2 j).1
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, hx.1.1, mul_one]
  obtain ⟨θ₂, a1, a2, a3, a4⟩ := scale hs hv
  obtain ⟨θ₃, b1, b2, b3, b4⟩ := scale ht hw
  rcases le_total θ₂ θ₃ with h | h
  · have hle := le_of_mulVec_le hQ hQoff a3 b1 a2 (fun j => by linarith) i
    simp only [Pi.smul_apply, smul_eq_mul, hv0, mul_zero] at hle
    exact absurd hle (not_le.2 (mul_pos (inv_pos.2 ht) hw0))
  · have hle := le_of_mulVec_le hQ hQoff b3 a1 b2 (fun j => by linarith)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle j
    rw [a4, b4] at hsum
    exact absurd hsum (not_le.2 ((inv_lt_inv₀ ht hs).2 h23))

/-- The covariance matrix of the first instance has no positive off-diagonal entry, so for `c = 1`,
positive `D` and any `μ` no asset re-enters. -/
theorem negative_instance_safe_one {D μ : Fin 3 → ℝ} (hD : ∀ j, 0 < D j) (i : Fin 3) :
    ¬ ReEnters !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] 1 D μ i := by
  refine not_reEnters_one_of_nonpos posDef_negative_instance (fun j l hjl => ?_) hD i
  fin_cases j <;> fin_cases l <;> first | exact absurd rfl hjl | norm_num

/-- With the same covariance matrix and any `c` with `1 / 2 ≤ c < 1`, some asset re-enters for some
positive `D` and some `μ` with pairwise distinct entries. -/
theorem negative_instance_unsafe {c : ℝ} (hc₁ : 1 / 2 ≤ c) (hc₂ : c < 1) :
    ∃ D μ : Fin 3 → ℝ, (∀ j, 0 < D j) ∧ Function.Injective μ ∧
      ∃ i, ReEnters !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] c D μ i := by
  refine exists_reEnters_real le_rfl posDef_negative_instance (fun h => ?_)
    (le_trans (by norm_num) hc₁) hc₂
  have h12 := h (show (1 : Fin 3) ≠ 2 by decide)
  norm_num at h12

/-- The first instance by hand, with `i = 0`, `k = 1`, `b = 2`, `w₀ = (0, 3/4, 1/4)` and
`Q = D C D = C`. First `Q w₀ = (0, 5/8, -1/8)`, and `μ = 8 Q w₀ = (0, 5, -1)`. For the returns
`Q w₀` one has `A = 1/8` and `B = -3/4`, and further `G = -3/2`, `V = 3`, `S = -3/4` and
`G B / V = 3/8`. So `0 < A < G B / V` and `B < 0`. -/
theorem negative_instance_by_hand :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := scaledCov !![1, 0, 0; 0, 1, -1 / 2; 0, -1 / 2, 1] ![1, 1, 1]
    let m := Q *ᵥ ![0, 3 / 4, 1 / 4]
    let A := m 0 - m 2
    let B := m 2 - m 1
    let G := Q 0 2 - Q 0 1 - Q 2 2 + Q 2 1
    let V := Q 2 2 + Q 1 1 - 2 * Q 2 1
    let S := (Q 2 2 * Q 0 1 - Q 0 2 * Q 2 1) + (Q 0 2 * Q 1 1 - Q 0 1 * Q 2 1)
      - (Q 2 2 * Q 1 1 - Q 2 1 ^ 2)
    m = ![0, 5 / 8, -1 / 8] ∧ (![0, 5, -1] : Fin 3 → ℝ) = (8 : ℝ) • m ∧ G = -3 / 2 ∧ V = 3 ∧
      S = -3 / 4 ∧ A = 1 / 8 ∧ B = -3 / 4 ∧ G * B / V = 3 / 8 ∧ 0 < A ∧ A < G * B / V ∧ B < 0 := by
  intro Q m A B G V S
  have hm : m = ![0, 5 / 8, -1 / 8] := by
    funext j
    simp only [m, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three, scaledCov_apply]
    fin_cases j <;> norm_num
  have hG : G = -3 / 2 := by simp only [G, Q, scaledCov_apply]; norm_num
  have hV : V = 3 := by simp only [V, Q, scaledCov_apply]; norm_num
  have hS : S = -3 / 4 := by simp only [S, Q, scaledCov_apply]; norm_num
  have hA : A = 1 / 8 := by simp only [A, hm]; norm_num
  have hB : B = -3 / 4 := by simp only [B, hm]; norm_num
  refine ⟨hm, ?_, hG, hV, hS, hA, hB, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    funext j
    fin_cases j <;> norm_num
  · rw [hG, hB, hV]
    norm_num
  · rw [hA]
    norm_num
  · rw [hA, hG, hB, hV]
    norm_num
  · rw [hB]
    norm_num

end PositionLimitsDestroyReentryGuaranteesProve

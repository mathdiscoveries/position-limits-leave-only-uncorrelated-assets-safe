/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Scaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The sign of `S` and the portfolio of least variance

Take three distinct assets `i`, `k`, `b`, a positive definite `C` and a positive `D`. Among all
portfolios of the three assets whose weights sum to `1`, with short positions allowed and no
position limit, exactly one has the least variance. The number `S` of identity (3) is a negative
multiple of the weight of asset `i` in it, so the two have opposite signs. No position limit `c`
enters.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix

/-- Let `H` be positive definite on a nonempty finite set of assets, and let `x = H⁻¹ (1, …, 1)ᵀ`.
The entries of `x` have a positive sum. Dividing `x` by it gives weights `u` with sum `1`, and every
other real `v` with sum `1`, negative entries allowed, has a strictly larger variance `vᵀ H v`. -/
theorem minVariance_solution {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    0 < ∑ j, (H⁻¹ *ᵥ fun _ => 1) j ∧
    ∃ u : ι → ℝ, u = (∑ j, (H⁻¹ *ᵥ fun _ => 1) j)⁻¹ • (H⁻¹ *ᵥ fun _ => 1) ∧ ∑ j, u j = 1 ∧
      ∀ v : ι → ℝ, ∑ j, v j = 1 → v ≠ u → u ⬝ᵥ H *ᵥ u < v ⬝ᵥ H *ᵥ v := by
  have hone : (fun _ : ι => (1 : ℝ)) ≠ 0 := fun h => by
    simpa using congrFun h (Classical.arbitrary ι)
  have hd : 0 < ∑ j, (H⁻¹ *ᵥ fun _ => 1) j := by
    have := hH.inv.dotProduct_mulVec_pos hone
    simpa [dotProduct] using this
  set d := ∑ j, (H⁻¹ *ᵥ fun _ => 1) j with hdd
  refine ⟨hd, _, rfl, ?_, fun v hv hne => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← hdd, inv_mul_cancel₀ hd.ne']
  set u : ι → ℝ := d⁻¹ • (H⁻¹ *ᵥ fun _ => 1) with hu
  have hsu : ∑ j, u j = 1 := by
    simp only [hu, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← hdd, inv_mul_cancel₀ hd.ne']
  have hdet : IsUnit H.det := hH.det_pos.ne'.isUnit
  have hHu : H *ᵥ u = fun _ => d⁻¹ := by
    rw [hu, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet,
      Matrix.one_mulVec]
    funext j
    simp
  have hz : (v - u) ⬝ᵥ H *ᵥ u = 0 := by
    rw [hHu]
    simp only [dotProduct, Pi.sub_apply]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hv, hsu, sub_self, zero_mul]
  have hz' : u ⬝ᵥ H *ᵥ (v - u) = 0 := by
    have hT : Hᵀ = H := by simpa using hH.isHermitian.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
    exact hz
  have hpos : 0 < (v - u) ⬝ᵥ H *ᵥ (v - u) := by
    simpa using hH.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
  have hv' : v = u + (v - u) := by abel
  have : v ⬝ᵥ H *ᵥ v = u ⬝ᵥ H *ᵥ u + (v - u) ⬝ᵥ H *ᵥ (v - u) := by
    conv_lhs => rw [hv']
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hz, hz']
    ring
  linarith

/-- Let `C` be positive definite, `D` positive and `i`, `k`, `b` distinct, let `Q = D C D`, and let
`S` be the number in identity (3). Let `u` be the weights of least variance among all real weights
of `i`, `k`, `b` (in this order) with sum `1`, negative weights allowed. Then `S` is a negative
multiple of the weight `u 0` of asset `i`. So `S > 0` if and only if `u 0 < 0`, `S < 0` if and only
if `u 0 > 0`, and `S = 0` if and only if `u 0 = 0`. -/
theorem S_eq_neg_mul_minVariance {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {D : Fin n → ℝ}
    (hC : C.PosDef) (hD : ∀ j, 0 < D j) {i k b : Fin n} (hik : i ≠ k) (hib : i ≠ b) (hkb : k ≠ b) :
    let Q := scaledCov C D
    let S := (Q b b * Q i k - Q i b * Q b k) + (Q i b * Q k k - Q i k * Q b k)
      - (Q b b * Q k k - Q b k ^ 2)
    ∃ u : Fin 3 → ℝ, ∑ j, u j = 1 ∧
      (∀ v : Fin 3 → ℝ, ∑ j, v j = 1 → v ≠ u →
        u ⬝ᵥ Q.submatrix ![i, k, b] ![i, k, b] *ᵥ u
          < v ⬝ᵥ Q.submatrix ![i, k, b] ![i, k, b] *ᵥ v) ∧
      (∃ a, 0 < a ∧ S = -(a * u 0)) ∧
      (0 < S ↔ u 0 < 0) ∧ (S < 0 ↔ 0 < u 0) ∧ (S = 0 ↔ u 0 = 0) := by
  intro Q S
  have hsym := scaledCov_isSymm (isSymm_of_posDef hC) D
  have hinj : Function.Injective ![i, k, b] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  have hH : (Q.submatrix ![i, k, b] ![i, k, b]).PosDef := (scaledCov_posDef hC hD).submatrix hinj
  have hM : Q.submatrix ![i, k, b] ![i, k, b]
      = !![Q i i, Q i k, Q i b; Q i k, Q k k, Q b k; Q i b, Q b k, Q b b] := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [Q, hsym.apply i k, hsym.apply i b, hsym.apply b k]
  obtain ⟨hd, u, hu, hsum, hmin⟩ := minVariance_solution hH
  have hdet := hH.det_pos
  have hS : S = -(Q.submatrix ![i, k, b] ![i, k, b]).det *
      ((Q.submatrix ![i, k, b] ![i, k, b])⁻¹ *ᵥ fun _ => 1) 0 := by
    rw [hM] at hdet ⊢
    exact S_eq_neg_det_mul _ _ _ _ _ _ hdet.ne'
  set d := ∑ j, ((Q.submatrix ![i, k, b] ![i, k, b])⁻¹ *ᵥ fun _ => 1) j
  set a := (Q.submatrix ![i, k, b] ![i, k, b]).det * d with ha
  have ha0 : 0 < a := mul_pos hdet hd
  have hSa : S = -(a * u 0) := by
    rw [hS, hu, ha, Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨u, hsum, hmin, ⟨a, ha0, hSa⟩, ?_, ?_, ?_⟩
  · rw [hSa, neg_pos]
    exact ⟨fun h => not_le.1 fun h0 => absurd (mul_nonneg ha0.le h0) (not_le.2 h),
      fun h => mul_neg_of_pos_of_neg ha0 h⟩
  · rw [hSa, neg_lt_zero, mul_pos_iff_of_pos_left ha0]
  · rw [hSa, neg_eq_zero, mul_eq_zero, or_iff_right ha0.ne']

end PositionLimitsDestroyReentryGuaranteesProve

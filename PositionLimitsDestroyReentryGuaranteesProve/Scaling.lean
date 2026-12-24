/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Vertex
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Choosing the assets and the scaling

If `C` is symmetric positive definite and not diagonal, `n ≥ 3` and `1 / (n - 1) ≤ c < 1`, there
are roles `i`, `k`, `b`, `F` and a nonempty open set of positive scalings `D` that meet the sign
condition belonging to `β = 1 - (|F| + 1) c`: that of Criterion I if `β = c`, that of Criterion II
if `β < c`.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix Topology

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}

/-! ## Correlations -/

/-- The correlation `C i j / √(C i i * C j j)`, written with two square roots. -/
noncomputable def corr (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  C i j / (√(C i i) * √(C j j))

theorem corr_self (hC : C.PosDef) (i : Fin n) : corr C i i = 1 := by
  have h : 0 < C i i := hC.diag_pos
  rw [corr, Real.mul_self_sqrt h.le, div_self h.ne']

theorem corr_comm (hC : C.PosDef) (i j : Fin n) : corr C i j = corr C j i := by
  rw [corr, corr, (isSymm_of_posDef hC).apply j i, mul_comm]

/-- For positive definite `C`, distinct assets have a correlation strictly between `-1` and `1`. -/
theorem abs_corr_lt_one (hC : C.PosDef) {i j : Fin n} (hij : i ≠ j) : |corr C i j| < 1 := by
  have hi : 0 < C i i := hC.diag_pos
  have hj : 0 < C j j := hC.diag_pos
  have hs : C j i = C i j := (isSymm_of_posDef hC).apply i j
  have hne : (C j j • Pi.single i 1 - C i j • Pi.single j 1 : Fin n → ℝ) ≠ 0 := by
    intro h
    have := congrFun h i
    simp [hij] at this
    exact hj.ne' this
  have h := hC.dotProduct_mulVec_pos hne
  simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.col_apply, smul_eq_mul, hs] at h
  have h2 : 0 < C j j * (C i i * C j j - C i j ^ 2) := by linarith
  have h3 : C i j ^ 2 < C i i * C j j := by
    have := (mul_pos_iff_of_pos_left hj).1 h2
    linarith
  have h4 : |C i j| < √(C i i) * √(C j j) := by
    rw [← Real.sqrt_mul hi.le]
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    exact h3
  have h5 : 0 < √(C i i) * √(C j j) := mul_pos (Real.sqrt_pos.2 hi) (Real.sqrt_pos.2 hj)
  rw [corr, abs_div, abs_of_pos h5]
  exact (div_lt_one h5).2 h4

theorem corr_eq_zero_iff (hC : C.PosDef) (i j : Fin n) : corr C i j = 0 ↔ C i j = 0 := by
  have h5 : √(C i i) * √(C j j) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.2 hC.diag_pos) (Real.sqrt_pos.2 hC.diag_pos)).ne'
  rw [corr, div_eq_zero_iff, or_iff_left h5]

/-- With scalings `x j / √(C j j)`, the covariance matrix has entries `x a * x l * corr C a l`. -/
theorem scaledCov_div_sqrt (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a l : Fin n) :
    scaledCov C (fun j => x j / √(C j j)) a l = x a * x l * corr C a l := by
  rw [scaledCov_apply, corr]
  ring

/-- The choice of the three assets, for `n ≥ 3` and `C` positive definite and not diagonal. Either
`b` and `k` are negatively correlated, or no correlation among the three is negative, `i` and `k`
are positively correlated and `corr i b * corr b k < corr i k`. -/
theorem exists_triple (hn : 3 ≤ n) (hC : C.PosDef) (hdiag : ¬ C.IsDiag) :
    ∃ i k b : Fin n, i ≠ k ∧ i ≠ b ∧ k ≠ b ∧ (corr C b k < 0 ∨
      (0 < corr C i k ∧ 0 ≤ corr C i b ∧ 0 ≤ corr C b k ∧
        corr C i b * corr C b k < corr C i k)) := by
  classical
  have third : ∀ x y : Fin n, ∃ z, z ≠ x ∧ z ≠ y := by
    intro x y
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {x, y}) (t := (Finset.univ : Finset (Fin n)))
      (lt_of_le_of_lt Finset.card_le_two (by rw [Finset.card_univ, Fintype.card_fin]; omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact ⟨z, hz.1, hz.2⟩
  by_cases hneg : ∃ b k : Fin n, b ≠ k ∧ corr C b k < 0
  · obtain ⟨b, k, hbk, h⟩ := hneg
    obtain ⟨i, hib, hik⟩ := third b k
    exact ⟨i, k, b, hik, hib, hbk.symm, Or.inl h⟩
  · push Not at hneg
    have hex : ∃ x y : Fin n, x ≠ y ∧ C x y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdiag fun x y hxy => hall x y hxy
    obtain ⟨x, y, hxy, hne⟩ := hex
    obtain ⟨⟨i, k⟩, hmem, hmax⟩ := Finset.exists_max_image
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2)
      (fun p => corr C p.1 p.2) ⟨(x, y), by simpa using hxy⟩
    have hik : i ≠ k := by simpa using hmem
    have hpos : 0 < corr C i k := by
      have h1 : 0 < corr C x y :=
        lt_of_le_of_ne (hneg x y hxy) (Ne.symm (mt (corr_eq_zero_iff hC x y).1 hne))
      exact h1.trans_le (hmax (x, y) (by simpa using hxy))
    obtain ⟨b, hbi, hbk⟩ := third i k
    refine ⟨i, k, b, hik, hbi.symm, hbk.symm, Or.inr ⟨hpos, hneg i b hbi.symm, hneg b k hbk, ?_⟩⟩
    rcases (hneg i b hbi.symm).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact hpos
    · have h1 : corr C i b * corr C b k < corr C i b * 1 :=
        mul_lt_mul_of_pos_left (lt_of_abs_lt (abs_corr_lt_one hC hbk)) h
      rw [mul_one] at h1
      exact h1.trans_le (hmax (i, b) (by simpa using hbi.symm))

/-- The size of `F` and the weight `β`. For `n ≥ 3` and `1 / (n - 1) ≤ c < 1` there are a
number `m ≤ n - 3` and a `β` with `0 < β ≤ c` and `c + β + m c = 1`. If `β = c`, then `1 / c = m + 2`. -/
theorem exists_filler (hn : 3 ≤ n) {c : ℝ} (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1) :
    ∃ m : ℕ, m ≤ n - 3 ∧ 0 < 1 - (m + 1) * c ∧ 1 - (m + 1) * c ≤ c := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < c := lt_of_lt_of_le (one_div_pos.2 (by linarith)) hc₁
  have h1 : 1 < ⌈1 / c⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_one]
    exact (one_lt_div hc).2 hc₂
  have h2 : ⌈1 / c⌉₊ ≤ n - 1 := by
    rw [Nat.ceil_le, Nat.cast_sub (by omega), Nat.cast_one]
    exact (one_div_le (by linarith) hc).1 hc₁
  have h3 : (⌈1 / c⌉₊ : ℝ) < 1 / c + 1 := Nat.ceil_lt_add_one (one_div_pos.2 hc).le
  have h4 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
  obtain ⟨m, hm⟩ : ∃ m, ⌈1 / c⌉₊ = m + 2 := ⟨⌈1 / c⌉₊ - 2, by omega⟩
  rw [hm] at h2 h3 h4
  push_cast at h3 h4
  refine ⟨m, by omega, ?_, ?_⟩
  · have : (m + 1 : ℝ) * c < 1 / c * c := mul_lt_mul_of_pos_right (by linarith) hc
    rw [one_div_mul_cancel hc.ne'] at this
    linarith
  · have : 1 / c * c ≤ (m + 2 : ℝ) * c := mul_le_mul_of_nonneg_right h4 hc.le
    rw [one_div_mul_cancel hc.ne'] at this
    linarith

/-! ## The identity behind Case II -/

/-- Identity (3): with `A`, `B`, `G`, `V` written in the entries of the block of `Q` on `i`, `k`,
`b`, one has `A V - G B = (c + β) S`. -/
theorem gap_identity (c β ib ik bk bb kk : ℝ) :
    (c * (ik - bk) + β * (ib - bb)) * (bb + kk - 2 * bk)
      - (ib - ik - bb + bk) * (c * (bk - kk) + β * (bb - bk))
      = (c + β) * ((bb * ik - ib * bk) + (ib * kk - ik * bk) - (bb * kk - bk ^ 2)) := by
  ring

/-- `S` is `-det Q'` times the `i`-th entry of `Q'⁻¹ (1, 1, 1)ᵀ`, where `Q'` is the symmetric block
of `Q` on `i`, `k`, `b`, assumed to have a nonzero determinant. -/
theorem S_eq_neg_det_mul (ii ib ik bk bb kk : ℝ)
    (hdet : (!![ii, ik, ib; ik, kk, bk; ib, bk, bb] : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0) :
    (bb * ik - ib * bk) + (ib * kk - ik * bk) - (bb * kk - bk ^ 2)
      = -(!![ii, ik, ib; ik, kk, bk; ib, bk, bb] : Matrix (Fin 3) (Fin 3) ℝ).det *
        ((!![ii, ik, ib; ik, kk, bk; ib, bk, bb] : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *ᵥ
          fun _ => 1) 0 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, neg_mul, mul_inv_cancel₀ hdet, Matrix.adjugate_fin_three]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The consequence of the identity. For `G < 0`, `V > 0` and `s = c + β > 0`, if `A < 0 < S` or
`S < 0 < A`, the sign condition of Criterion II holds. -/
theorem sign_consequence {A B G V S s : ℝ} (hs : 0 < s) (hid : A * V - G * B = s * S) (hG : G < 0)
    (hV : 0 < V) (h : (A < 0 ∧ 0 < S) ∨ (0 < A ∧ S < 0)) :
    (G * B < A * V ∧ A < 0 ∧ 0 < B) ∨ (0 < A ∧ A * V < G * B ∧ B < 0) := by
  rcases h with ⟨hA, hS⟩ | ⟨hA, hS⟩
  · have h1 := mul_pos hs hS
    have h2 := mul_neg_of_neg_of_pos hA hV
    exact Or.inl ⟨by linarith, hA, pos_of_mul_neg_right (by linarith : G * B < 0) hG.le⟩
  · have h1 := mul_neg_of_pos_of_neg hs hS
    have h2 := mul_pos hA hV
    exact Or.inr ⟨hA, by linarith, neg_of_mul_pos_right (by linarith : 0 < G * B) hG.le⟩

/-- What holds near `0` holds at some positive number. -/
theorem exists_pos_of_eventually {P : ℝ → Prop} (h : ∀ᶠ ε in 𝓝 (0 : ℝ), P ε) :
    ∃ ε, P ε ∧ 0 < ε := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε := mem_nhdsWithin_of_mem_nhds h
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact (h1.and h2).exists

namespace Roles

variable (r : Roles n) (C : Matrix (Fin n) (Fin n) ℝ) (c β : ℝ)

/-- The difference of the returns `(D C D) w₀` of assets `a` and `l`. -/
def gap (a l : Fin n) (D : Fin n → ℝ) : ℝ :=
  (scaledCov C D *ᵥ r.vertex c β) a - (scaledCov C D *ᵥ r.vertex c β) l

/-- `G = Q i b - Q i k - Q b b + Q b k` with `Q = D C D`. -/
def crossTerm (D : Fin n → ℝ) : ℝ :=
  scaledCov C D r.i r.b - scaledCov C D r.i r.k - scaledCov C D r.b r.b + scaledCov C D r.b r.k

/-- `V = Q b b + Q k k - 2 Q b k` with `Q = D C D`. -/
def spread (D : Fin n → ℝ) : ℝ :=
  scaledCov C D r.b r.b + scaledCov C D r.k r.k - 2 * scaledCov C D r.b r.k

/-- The sign condition of Criterion I. -/
def SignOne (D : Fin n → ℝ) : Prop := r.gap C c β r.i r.b D * r.gap C c β r.i r.k D < 0

/-- The sign condition of Criterion II. -/
def SignTwo (D : Fin n → ℝ) : Prop :=
  (r.crossTerm C D * r.gap C c β r.b r.k D < r.gap C c β r.i r.b D * r.spread C D ∧
    r.gap C c β r.i r.b D < 0 ∧ 0 < r.gap C c β r.b r.k D) ∨
  (0 < r.gap C c β r.i r.b D ∧
    r.gap C c β r.i r.b D * r.spread C D < r.crossTerm C D * r.gap C c β r.b r.k D ∧
    r.gap C c β r.b r.k D < 0)

theorem continuous_scaledCov (a l : Fin n) : Continuous fun D => scaledCov C D a l := by
  simp only [scaledCov_apply]
  fun_prop

theorem continuous_gap (a l : Fin n) : Continuous (r.gap C c β a l) := by
  unfold gap
  simp only [Matrix.mulVec, dotProduct, scaledCov_apply]
  fun_prop

theorem continuous_crossTerm : Continuous (r.crossTerm C) := by
  unfold crossTerm
  simp only [scaledCov_apply]
  fun_prop

theorem continuous_spread : Continuous (r.spread C) := by
  unfold spread
  simp only [scaledCov_apply]
  fun_prop

theorem isOpen_signOne : IsOpen {D | r.SignOne C c β D} :=
  isOpen_lt ((r.continuous_gap C c β _ _).mul (r.continuous_gap C c β _ _)) continuous_const

theorem isOpen_signTwo : IsOpen {D | r.SignTwo C c β D} := by
  have h1 := r.continuous_gap C c β r.i r.b
  have h2 := r.continuous_gap C c β r.b r.k
  have h3 := (r.continuous_crossTerm C).mul h2
  have h4 := h1.mul (r.continuous_spread C)
  exact ((isOpen_lt h3 h4).inter ((isOpen_lt h1 continuous_const).inter
    (isOpen_lt continuous_const h2))).union ((isOpen_lt continuous_const h1).inter
    ((isOpen_lt h4 h3).inter (isOpen_lt h2 continuous_const)))

/-- The scaling with `D j √(C j j)` equal to `xi`, `xk`, `xb` on the three assets and `0` on all
others. -/
noncomputable def base (xi xk xb : ℝ) (j : Fin n) : ℝ :=
  (if j = r.i then xi else if j = r.k then xk else if j = r.b then xb else 0) / √(C j j)

theorem base_nonneg {xi xk xb : ℝ} (hi : 0 ≤ xi) (hk : 0 ≤ xk) (hb : 0 ≤ xb) (j : Fin n) :
    0 ≤ r.base C xi xk xb j := by
  unfold base
  refine div_nonneg ?_ (Real.sqrt_nonneg _)
  split_ifs <;> first | assumption | exact le_rfl

variable {C} (xi xk xb : ℝ)

theorem scaledCov_base (hC : C.PosDef) :
    scaledCov C (r.base C xi xk xb) r.i r.k = xi * xk * corr C r.i r.k ∧
    scaledCov C (r.base C xi xk xb) r.i r.b = xi * xb * corr C r.i r.b ∧
    scaledCov C (r.base C xi xk xb) r.b r.k = xb * xk * corr C r.b r.k ∧
    scaledCov C (r.base C xi xk xb) r.k r.b = xb * xk * corr C r.b r.k ∧
    scaledCov C (r.base C xi xk xb) r.b r.b = xb ^ 2 ∧
    scaledCov C (r.base C xi xk xb) r.k r.k = xk ^ 2 := by
  have h := scaledCov_div_sqrt C
    (fun j => if j = r.i then xi else if j = r.k then xk else if j = r.b then xb else 0)
  have hb : r.base C xi xk xb = fun j =>
      (if j = r.i then xi else if j = r.k then xk else if j = r.b then xb else 0) / √(C j j) := rfl
  rw [hb]
  simp only [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [r.hik.symm]
  · simp [r.hib.symm, r.hkb.symm]
  · simp [r.hib.symm, r.hkb.symm, r.hik.symm]
  · simp [r.hib.symm, r.hkb.symm, r.hik.symm, corr_comm hC r.k r.b, mul_comm xk xb]
  · simp [r.hib.symm, r.hkb.symm, corr_self hC, sq]
  · simp [r.hik.symm, corr_self hC, sq]

theorem scaledCov_base_F {f : Fin n} (hf : f ∈ r.F) (a : Fin n) :
    scaledCov C (r.base C xi xk xb) a f = 0 := by
  have h1 : f ≠ r.i := fun h => r.hiF (h ▸ hf)
  have h2 : f ≠ r.k := fun h => r.hkF (h ▸ hf)
  have h3 : f ≠ r.b := fun h => r.hbF (h ▸ hf)
  simp [scaledCov_apply, base, h1, h2, h3]

theorem gap_base (a l : Fin n) : r.gap C c β a l (r.base C xi xk xb) =
    c * (scaledCov C (r.base C xi xk xb) a r.k - scaledCov C (r.base C xi xk xb) l r.k) +
    β * (scaledCov C (r.base C xi xk xb) a r.b - scaledCov C (r.base C xi xk xb) l r.b) := by
  have h : ∀ a, (scaledCov C (r.base C xi xk xb) *ᵥ r.vertex c β) a =
      c * scaledCov C (r.base C xi xk xb) a r.k + β * scaledCov C (r.base C xi xk xb) a r.b := by
    intro a
    rw [Matrix.mulVec, dotProduct,
      r.sum_eq _ fun e he => by rw [r.vertex_excluded c β he, mul_zero],
      Finset.sum_eq_zero fun f hf => by rw [r.scaledCov_base_F xi xk xb hf a, zero_mul],
      vertex_i, vertex_k, vertex_b]
    ring
  rw [gap, h, h]
  ring

variable {c β}

/-- The dichotomy of `exists_triple` for the assets of `r`. -/
def Pair (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  corr C r.b r.k < 0 ∨ (0 < corr C r.i r.k ∧ 0 ≤ corr C r.i r.b ∧ 0 ≤ corr C r.b r.k ∧
    corr C r.i r.b * corr C r.b r.k < corr C r.i r.k)

/-- Case I, `β = c > 0`, with `C` positive definite and roles that satisfy `r.Pair C`: the sign
condition `SignOne` holds at some nonnegative scaling. -/
theorem exists_signOne (hC : C.PosDef) (hc : 0 < c) (h : r.Pair C) :
    ∃ D, (∀ j, 0 ≤ D j) ∧ r.SignOne C c c D := by
  rcases h with hs | ⟨hr, -, -, -⟩
  · -- `x_i = 0`, `x_b = 1`, `x_k = 2 / σ` with `σ = -corr b k`
    set s := corr C r.b r.k with hsdef
    have hs1 : -1 < s := neg_lt_of_abs_lt (abs_corr_lt_one hC r.hkb.symm)
    have hy : 0 < 2 / -s := div_pos two_pos (neg_pos.2 hs)
    refine ⟨r.base C 0 (2 / -s) 1, r.base_nonneg C le_rfl hy.le zero_le_one, ?_⟩
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := r.scaledCov_base 0 (2 / -s) 1 hC
    rw [SignOne, gap_base, gap_base, e1, e2, e3, e4, e5, e6, ← hsdef]
    have h1 : 2 / -s * s = -2 := by
      have : 2 / -s * -s = 2 := div_mul_cancel₀ _ (neg_pos.2 hs).ne'
      linarith
    have h2 : 2 < 2 / -s := by
      rw [lt_div_iff₀ (neg_pos.2 hs)]
      linarith
    have h3 : 0 < c * c := mul_pos hc hc
    have h4 : 2 - (2 / -s) ^ 2 < 0 := by nlinarith
    have h5 : (c * (0 * (2 / -s) * corr C r.i r.k - 1 * (2 / -s) * s)
        + c * (0 * 1 * corr C r.i r.b - 1 ^ 2)) *
        (c * (0 * (2 / -s) * corr C r.i r.k - (2 / -s) ^ 2)
        + c * (0 * 1 * corr C r.i r.b - 1 * (2 / -s) * s))
        = c * c * ((-(2 / -s * s) - 1) * (-(2 / -s) ^ 2 - 2 / -s * s)) := by ring
    rw [h5, h1]
    nlinarith
  · -- `x_b = 0`, `x_k = 1`, `x_i = 1 / 2`
    set t := corr C r.i r.k with htdef
    have ht1 : t < 1 := lt_of_abs_lt (abs_corr_lt_one hC r.hik)
    refine ⟨r.base C (1 / 2) 1 0, r.base_nonneg C (by norm_num) zero_le_one le_rfl, ?_⟩
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := r.scaledCov_base (1 / 2) 1 0 hC
    rw [SignOne, gap_base, gap_base, e1, e2, e3, e4, e5, e6, ← htdef]
    have h3 : 0 < c * c := mul_pos hc hc
    have h5 : 0 < t / 2 * (1 - t / 2) := mul_pos (by linarith) (by linarith)
    nlinarith [mul_pos h3 h5]

/-- Case II, with `β > 0`, `c > 0`, `C` positive definite and roles that satisfy `r.Pair C`: the
sign condition `SignTwo` holds at some nonnegative scaling. -/
theorem exists_signTwo (hC : C.PosDef) (hβ : 0 < β) (hc : 0 < c) (h : r.Pair C) :
    ∃ D, (∀ j, 0 ≤ D j) ∧ r.SignTwo C c β D := by
  have hcβ : 0 < c + β := add_pos hc hβ
  rcases h with hs | ⟨hr, hp, hs, hlt⟩
  · -- `x_i = 0`, `x_b = 1`, `x_k = 2 β / (c σ)` with `σ = -corr b k`
    set s := corr C r.b r.k with hsdef
    have hs1 : -1 < s := neg_lt_of_abs_lt (abs_corr_lt_one hC r.hkb.symm)
    have hσ : 0 < c * -s := mul_pos hc (neg_pos.2 hs)
    set y := 2 * β / (c * -s) with hydef
    have hy : 0 < y := div_pos (mul_pos two_pos hβ) hσ
    have hcy : c * y * s = -(2 * β) := by
      have : y * (c * -s) = 2 * β := div_mul_cancel₀ _ hσ.ne'
      linarith
    have hys : y * s < 0 := mul_neg_of_pos_of_neg hy hs
    refine ⟨r.base C 0 y 1, r.base_nonneg C le_rfl hy.le zero_le_one, ?_⟩
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := r.scaledCov_base 0 y 1 hC
    have hid := gap_identity c β (0 * 1 * corr C r.i r.b) (0 * y * corr C r.i r.k) (1 * y * s)
      (1 ^ 2) (y ^ 2)
    rw [SignTwo, gap_base, gap_base, crossTerm, spread, e1, e2, e3, e4, e5, e6, ← hsdef]
    refine sign_consequence hcβ hid (by linarith) (by nlinarith [sq_nonneg y]) (Or.inr ⟨?_, ?_⟩)
    · linarith
    · have h1 : 0 < 1 - s ^ 2 := by nlinarith
      nlinarith [mul_pos (pow_pos hy 2) h1]
  · -- `x_b = 1`, `x_i = 1 / 2`, `x_k = ε` small
    set p := corr C r.i r.b with hpdef
    set s := corr C r.b r.k with hsdef
    set t := corr C r.i r.k with htdef
    have hp1 : p < 1 := lt_of_abs_lt (abs_corr_lt_one hC r.hib)
    have hs1 : s < 1 := lt_of_abs_lt (abs_corr_lt_one hC r.hkb.symm)
    have g1 : ∀ᶠ ε in 𝓝 (0 : ℝ), 1 / 2 * 1 * p - 1 / 2 * ε * t - 1 ^ 2 + 1 * ε * s < 0 := by
      have : ContinuousAt (fun ε : ℝ => 1 / 2 * 1 * p - 1 / 2 * ε * t - 1 ^ 2 + 1 * ε * s) 0 := by
        fun_prop
      exact this.eventually_lt continuousAt_const (by norm_num; linarith)
    have g2 : ∀ᶠ ε in 𝓝 (0 : ℝ),
        c * (1 / 2 * ε * t - 1 * ε * s) + β * (1 / 2 * 1 * p - 1 ^ 2) < 0 := by
      have : ContinuousAt (fun ε : ℝ =>
          c * (1 / 2 * ε * t - 1 * ε * s) + β * (1 / 2 * 1 * p - 1 ^ 2)) 0 := by fun_prop
      exact this.eventually_lt continuousAt_const (by norm_num; nlinarith)
    have g3 : ∀ᶠ ε in 𝓝 (0 : ℝ),
        0 < (t - p * s) / 2 + ε * (p / 2 - t * s / 2 - 1 + s ^ 2) := by
      have : ContinuousAt (fun ε : ℝ =>
          (t - p * s) / 2 + ε * (p / 2 - t * s / 2 - 1 + s ^ 2)) 0 := by fun_prop
      exact continuousAt_const.eventually_lt this (by norm_num; linarith)
    obtain ⟨ε, ⟨k1, k2, k3⟩, hε⟩ := exists_pos_of_eventually (g1.and (g2.and g3))
    refine ⟨r.base C (1 / 2) ε 1, r.base_nonneg C (by norm_num) hε.le zero_le_one, ?_⟩
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := r.scaledCov_base (1 / 2) ε 1 hC
    have hid := gap_identity c β (1 / 2 * 1 * p) (1 / 2 * ε * t) (1 * ε * s) (1 ^ 2) (ε ^ 2)
    rw [SignTwo, gap_base, gap_base, crossTerm, spread, e1, e2, e3, e4, e5, e6, ← hpdef, ← hsdef,
      ← htdef]
    refine sign_consequence hcβ hid k1 (by nlinarith [sq_nonneg (ε - s)]) (Or.inl ⟨k2, ?_⟩)
    have := mul_pos hε k3
    nlinarith

/-! ## Positive scalings with distinct returns -/

/-- An open set that contains a nonnegative scaling contains a positive one. -/
theorem exists_pos_mem {O : Set (Fin n → ℝ)} (hO : IsOpen O) {D : Fin n → ℝ} (hD : D ∈ O)
    (h0 : ∀ j, 0 ≤ D j) : ∃ D' ∈ O, ∀ j, 0 < D' j := by
  have hcont : ContinuousAt (fun ε : ℝ => fun j => D j + ε) 0 := by fun_prop
  have hmem : ∀ᶠ ε in 𝓝 (0 : ℝ), (fun j => D j + ε) ∈ O :=
    hcont.eventually (hO.mem_nhds (by simpa using hD))
  obtain ⟨ε, h1, h2⟩ := exists_pos_of_eventually hmem
  exact ⟨_, h1, fun j => add_pos_of_nonneg_of_pos (h0 j) h2⟩

/-- As a function of `D k`, the difference of the returns of `i` and `k` is quadratic with leading
coefficient `-c C k k`. This is its second difference. -/
theorem gap_second_difference (D : Fin n → ℝ) (h : ℝ) :
    r.gap C c β r.i r.k (D + h • Pi.single r.k 1) + r.gap C c β r.i r.k (D + (-h) • Pi.single r.k 1)
      - 2 * r.gap C c β r.i r.k D = -(2 * c * C r.k r.k * h ^ 2) := by
  have hik := r.hik
  simp only [gap, Matrix.mulVec, dotProduct, scaledCov_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single r.k]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hik,
      smul_eq_mul, vertex_k]
    ring
  · intro l _ hl
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hik,
      Pi.single_eq_of_ne hl, smul_eq_mul]
    ring
  · exact fun h => absurd (Finset.mem_univ _) h

/-- For positive definite `C` and `c > 0`, an open set that contains a scaling contains one at which
`i` and `k` have different returns. -/
theorem exists_gap_ne (hC : C.PosDef) (hc : 0 < c) {O : Set (Fin n → ℝ)} (hO : IsOpen O)
    {D : Fin n → ℝ} (hD : D ∈ O) : ∃ D' ∈ O, r.gap C c β r.i r.k D' ≠ 0 := by
  by_contra hall
  push Not at hall
  have h1 : ContinuousAt (fun h : ℝ => D + h • (Pi.single r.k 1 : Fin n → ℝ)) 0 := by fun_prop
  have h2 : ContinuousAt (fun h : ℝ => D + (-h) • (Pi.single r.k 1 : Fin n → ℝ)) 0 := by fun_prop
  have m1 := h1.eventually (hO.mem_nhds (by simpa using hD))
  have m2 := h2.eventually (hO.mem_nhds (by simpa using hD))
  obtain ⟨h, ⟨k1, k2⟩, hpos⟩ := exists_pos_of_eventually (m1.and m2)
  have hsd := r.gap_second_difference (C := C) (c := c) (β := β) D h
  rw [hall _ k1, hall _ k2, hall _ hD] at hsd
  have : 0 < 2 * c * C r.k r.k * h ^ 2 :=
    mul_pos (mul_pos (mul_pos two_pos hc) hC.diag_pos) (pow_pos hpos 2)
  linarith

end Roles

/-- For `n ≥ 3`, `C` positive definite and not diagonal, and `1 / (n - 1) ≤ c < 1`, there are roles
`r` with `0 < β ≤ c` for `β = 1 - (|F| + 1) c`, and a nonempty open set of positive scalings, such
that at each of them the sign condition of Criterion I holds (if `β = c`) or that of Criterion II
holds (if `β < c`), and the returns `(D C D) w₀` of `i`, `k`, `b` are pairwise distinct. -/
theorem exists_open_scalings (hn : 3 ≤ n) (hC : C.PosDef) (hdiag : ¬ C.IsDiag) {c : ℝ}
    (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1) :
    ∃ (r : Roles n) (β : ℝ) (O : Set (Fin n → ℝ)), β = 1 - (r.F.card + 1) * c ∧ 0 < β ∧ β ≤ c ∧
      IsOpen O ∧ O.Nonempty ∧ ∀ D ∈ O, (∀ j, 0 < D j) ∧
        ((β = c ∧ r.SignOne C c β D) ∨ (β < c ∧ r.SignTwo C c β D)) ∧
        r.gap C c β r.i r.b D ≠ 0 ∧ r.gap C c β r.i r.k D ≠ 0 ∧ r.gap C c β r.b r.k D ≠ 0 := by
  classical
  obtain ⟨i, k, b, hik, hib, hkb, hpair⟩ := exists_triple hn hC hdiag
  obtain ⟨m, hm, hβ, hβc⟩ := exists_filler hn hc₁ hc₂
  have hcard : m ≤ (Finset.univ \ {i, k, b} : Finset (Fin n)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_eq_three.2 ⟨i, k, b, hik, hib, hkb, rfl⟩]
    exact hm
  obtain ⟨F, hF, hFm⟩ := Finset.exists_subset_card_eq hcard
  have hnot : ∀ x ∈ ({i, k, b} : Finset (Fin n)), x ∉ F :=
    fun x hx hxF => (Finset.mem_sdiff.1 (hF hxF)).2 hx
  let r : Roles n :=
    ⟨i, k, b, F, hik, hib, hkb, hnot i (by simp), hnot k (by simp), hnot b (by simp)⟩
  have hc : 0 < c := hβ.trans_le hβc
  have hpos : IsOpen {D : Fin n → ℝ | ∀ j, 0 < D j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have hne : ∀ β, IsOpen {D : Fin n → ℝ | r.gap C c β r.i r.k D ≠ 0} := fun β =>
    isOpen_ne_fun (r.continuous_gap C c β _ _) continuous_const
  have hgapsub : ∀ β D, r.gap C c β r.i r.k D = r.gap C c β r.i r.b D + r.gap C c β r.b r.k D := by
    intro β D
    simp only [Roles.gap]
    ring
  have hFr : (r.F.card : ℝ) = m := by exact_mod_cast hFm
  refine ⟨r, 1 - (m + 1) * c, ?_⟩
  generalize hβe : 1 - ((m : ℝ) + 1) * c = β at hβ hβc
  rw [hFr]
  rcases hβc.eq_or_lt with heq | hlt
  · obtain ⟨D, hD0, hD⟩ := r.exists_signOne hC hc hpair
    replace hD : r.SignOne C c β D := by rw [heq]; exact hD
    -- for `β = c` the returns of `b` and `k` differ because the two gaps have opposite signs
    obtain ⟨D₁, h1, h1pos⟩ := Roles.exists_pos_mem (r.isOpen_signOne C c β) hD hD0
    refine ⟨{D | r.SignOne C c β D} ∩ {D | ∀ j, 0 < D j}, hβe.symm, hβ, hβc,
      (r.isOpen_signOne C c β).inter hpos, ⟨D₁, h1, h1pos⟩, fun D hD => ⟨hD.2,
        Or.inl ⟨heq, hD.1⟩, ?_, ?_, ?_⟩⟩
    · exact fun h => by have := hD.1; simp [Roles.SignOne, h] at this
    · exact fun h => by have := hD.1; simp [Roles.SignOne, h] at this
    · intro h
      have h2 : r.gap C c β r.i r.b D * r.gap C c β r.i r.k D < 0 := hD.1
      rw [hgapsub, h, add_zero] at h2
      exact absurd h2 (not_lt.2 (mul_self_nonneg _))
  · obtain ⟨D, hD0, hD⟩ := r.exists_signTwo hC hβ hc hpair
    obtain ⟨D₁, h1, h1pos⟩ := Roles.exists_pos_mem (r.isOpen_signTwo C c β) hD hD0
    obtain ⟨D₂, h2, h2ne⟩ := r.exists_gap_ne (β := β) hC hc
      ((r.isOpen_signTwo C c β).inter hpos) ⟨h1, h1pos⟩
    refine ⟨({D | r.SignTwo C c β D} ∩ {D | ∀ j, 0 < D j}) ∩ {D | r.gap C c β r.i r.k D ≠ 0},
      hβe.symm, hβ, hβc, ((r.isOpen_signTwo C c β).inter hpos).inter (hne β), ⟨D₂, h2, h2ne⟩,
      fun D hD => ⟨hD.1.2, Or.inr ⟨hlt, hD.1.1⟩, ?_, hD.2, ?_⟩⟩
    · rcases hD.1.1 with h | h
      · exact h.2.1.ne
      · exact h.1.ne'
    · rcases hD.1.1 with h | h
      · exact h.2.2.ne'
      · exact h.2.2.ne

end PositionLimitsDestroyReentryGuaranteesProve

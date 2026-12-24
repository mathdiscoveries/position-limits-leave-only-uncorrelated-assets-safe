/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Reentry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# An open set of data with re-entry

Let `n ≥ 3`, let `C` be positive definite and not diagonal, and let `1 / (n - 1) ≤ c < 1`. Take
the roles and a positive scaling `D` from `Scaling.lean`, at which the sign condition that belongs
to `β` holds, and returns `μ` as in `Reentry.lean`. Then asset `i` has weight `0` at `t = 1` and
is held at some `t₁` and `t₃` with `0 < t₁ < 1 < t₃`. If its return is lowered by a small enough
amount, it is still held at `t₁` and `t₃`, and it has weight `0` for all data near `t = 1`, `D`
and the lowered returns.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix Topology

/-- Let `C` be positive definite, `D` positive, `0 < β ≤ c` and `c + β + |F| c = 1`. Let the
returns `μ` equal `(D C D) w₀` on `k` and `b`, exceed it on `F` and be smaller on the excluded
assets. If the return of asset `i` lies strictly below its value `(D C D) w₀` at the vertex, asset
`i` has weight `0` in the optimal portfolio for all data `(t', D', μ')` near `(1, D, μ)`. -/
theorem Roles.eventually_zero {n : ℕ} (r : Roles n) {C : Matrix (Fin n) (Fin n) ℝ} {c β : ℝ}
    {D μ : Fin n → ℝ} (hC : C.PosDef) (hD : ∀ j, 0 < D j) (hβ : 0 < β) (hβc : β ≤ c)
    (hsum : c + β + r.F.card * c = 1) (hμ : r.Frame (scaledCov C D *ᵥ r.vertex c β) μ)
    (hi : μ r.i < (scaledCov C D *ᵥ r.vertex c β) r.i) :
    ∀ᶠ p in 𝓝 ((1, D, μ) : Param n), ∀ w, IsOptimal C c p.2.1 p.2.2 p.1 w → w r.i = 0 := by
  have hopt := r.isOptimal_vertex hC hD hβ hβc hsum hμ hi.le
  have hcont : ∀ j, ContinuousAt (fun z : Param n × (Fin n → ℝ) =>
      grad C z.1.2.1 z.1.2.2 z.1.1 z.2 j) ((1, D, μ), r.vertex c β) :=
    fun j => (continuous_grad C j).continuousAt
  have hall : ∀ᶠ z : Param n × (Fin n → ℝ) in 𝓝 ((1, D, μ), r.vertex c β),
      ∀ j, (j = r.k ∨ j = r.b ∨ j ∈ r.F) → grad C z.1.2.1 z.1.2.2 z.1.1 z.2 r.i
        < grad C z.1.2.1 z.1.2.2 z.1.1 z.2 j := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j = r.k ∨ j = r.b ∨ j ∈ r.F
    · refine ((hcont r.i).eventually_lt (hcont j) ?_).mono fun z hz _ => hz
      simp only [Roles.grad_one]
      have hj' : (scaledCov C D *ᵥ r.vertex c β) j ≤ μ j := by
        rcases hj with rfl | rfl | h
        · exact hμ.1.ge
        · exact hμ.2.1.ge
        · exact (hμ.2.2.1 j h).le
      linarith
    · exact Filter.Eventually.of_forall fun z h => absurd h hj
  refine (eventually_of_isOptimal (p₀ := (1, D, μ))
    (R := fun p w => ∀ j, (j = r.k ∨ j = r.b ∨ j ∈ r.F) →
      grad C p.2.1 p.2.2 p.1 w r.i < grad C p.2.1 p.2.2 p.1 w j) hC hD hopt hall).mono
    fun p hp w hw => ?_
  by_contra hne
  have hpos : 0 < w r.i := lt_of_le_of_ne (hw.1.2 r.i).1 (Ne.symm hne)
  -- all assets of `F`, `k` and `b` are at the limit, which exceeds the budget
  have hfull : ∀ j, (j = r.k ∨ j = r.b ∨ j ∈ r.F) → w j = c := by
    intro j hj
    by_contra hjc
    exact absurd (hw.exchange (isSymm_of_posDef hC) hpos (lt_of_le_of_ne (hw.1.2 j).2 hjc))
      (not_le.2 (hp w hw j hj))
  classical
  have hsub : ∑ j ∈ insert r.i (insert r.k (insert r.b r.F)), w j ≤ ∑ j, w j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => (hw.1.2 j).1
  rw [hw.1.1, Finset.sum_insert (by simp [r.hik, r.hib, r.hiF]),
    Finset.sum_insert (by simp [r.hkb, r.hkF]), Finset.sum_insert r.hbF,
    hfull r.k (Or.inl rfl), hfull r.b (Or.inr (Or.inl rfl)),
    Finset.sum_congr rfl fun f hf => hfull f (Or.inr (Or.inr hf)), Finset.sum_const,
    nsmul_eq_mul] at hsub
  linarith

/-- Let `n ≥ 3`, let `C` be a real symmetric positive definite matrix that is not diagonal, and
let `c` be real with `1 / (n - 1) ≤ c < 1`. Then there are an asset `i`, a nonempty open set `U`
of pairs `(D, μ)`, and fixed numbers `0 < t₁ < a < 1 < b < t₃` such that for every pair in `U` the
scaling `D` is positive, asset `i` has a positive weight at `t₁` and at `t₃`, and its weight is
zero at every `t` in `[a, b]`. -/
theorem exists_open_uniform (n : ℕ) (hn : 3 ≤ n) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosDef) (hdiag : ¬ C.IsDiag) (c : ℝ) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1) :
    ∃ i : Fin n, ∃ U : Set ((Fin n → ℝ) × (Fin n → ℝ)), ∃ t₁ a b t₃ : ℝ, IsOpen U ∧ U.Nonempty ∧
      0 < t₁ ∧ t₁ < a ∧ a < 1 ∧ 1 < b ∧ b < t₃ ∧
      ∀ p ∈ U, (∀ j, 0 < p.1 j) ∧
        (∃ w, IsOptimal C c p.1 p.2 t₁ w ∧ 0 < w i) ∧
        (∀ t ∈ Set.Icc a b, ∃ w, IsOptimal C c p.1 p.2 t w ∧ w i = 0) ∧
        ∃ w, IsOptimal C c p.1 p.2 t₃ w ∧ 0 < w i := by
  obtain ⟨r, β, O, hβe, hβ, hβc, -, ⟨D, hDO⟩, hO⟩ := exists_open_scalings hn hC hdiag hc₁ hc₂
  obtain ⟨hD, hsign, g1, g2, g3⟩ := hO D hDO
  have hsum : c + β + r.F.card * c = 1 := by rw [hβe]; ring
  obtain ⟨μ, -, hfr, hi⟩ := r.exists_frame (scaledCov C D *ᵥ r.vertex c β)
    (sub_ne_zero.1 g1) (sub_ne_zero.1 g2) (sub_ne_zero.1 g3)
  obtain ⟨t₁, t₃, w₁, w₃, h0, h1, h3, o1, o3, p1, p3⟩ :=
    r.exists_times hn hC hc₁ hD (r.eventually_pos hC hD hβ hsum hfr hi hsign)
  -- where the weight of `i` is positive, it stays positive for nearby data
  have stay : ∀ {t : ℝ} {D₀ μ₀ w₀ : Fin n → ℝ}, (∀ j, 0 < D₀ j) → IsOptimal C c D₀ μ₀ t w₀ →
      0 < w₀ r.i → ∀ᶠ p in 𝓝 ((t, D₀, μ₀) : Param n), ∀ w,
        IsOptimal C c p.2.1 p.2.2 p.1 w → 0 < w r.i := by
    intro t D₀ μ₀ w₀ hD₀ ho hp
    refine eventually_of_isOptimal (p₀ := (t, D₀, μ₀)) (R := fun _ w => 0 < w r.i) hC hD₀ ho ?_
    have : ContinuousAt (fun z : Param n × (Fin n → ℝ) => z.2 r.i) ((t, D₀, μ₀), w₀) :=
      ((continuous_apply r.i).comp continuous_snd).continuousAt
    exact continuousAt_const.eventually_lt this hp
  -- lower the return of asset `i` by a small `η`
  have hpath : ∀ t : ℝ, ContinuousAt
      (fun η : ℝ => ((t, D, μ - η • Pi.single r.i 1) : Param n)) 0 := by
    intro t
    fun_prop
  have e1 := (hpath t₁).eventually (by simpa using stay hD o1 p1)
  have e3 := (hpath t₃).eventually (by simpa using stay hD o3 p3)
  obtain ⟨η, ⟨k1, k3⟩, hη⟩ := exists_pos_of_eventually (e1.and e3)
  set μ' : Fin n → ℝ := μ - η • Pi.single r.i 1 with hμ'
  have hoff : ∀ j, j ≠ r.i → μ' j = μ j := fun j hj => by simp [hμ', hj]
  have hfr' : r.Frame (scaledCov C D *ᵥ r.vertex c β) μ' := by
    refine ⟨?_, ?_, fun f hf => ?_, fun e he => ?_⟩
    · rw [hoff _ r.hik.symm]
      exact hfr.1
    · rw [hoff _ r.hib.symm]
      exact hfr.2.1
    · rw [hoff f fun h => r.hiF (h ▸ hf)]
      exact hfr.2.2.1 f hf
    · rw [hoff e he.1]
      exact hfr.2.2.2 e he
  have hi' : μ' r.i < (scaledCov C D *ᵥ r.vertex c β) r.i := by
    rw [← hi]
    simp [hμ', hη]
  obtain ⟨v₁, q1, -⟩ := existsUnique_isOptimal n hn C hC c hc₁ D μ' hD t₁
  obtain ⟨v₃, q3, -⟩ := existsUnique_isOptimal n hn C hC c hc₁ D μ' hD t₃
  have near : ∀ t : ℝ, ContinuousAt
      (fun q : (Fin n → ℝ) × (Fin n → ℝ) => ((t, q) : Param n)) (D, μ') := by
    intro t
    fun_prop
  have s1 := (near t₁).eventually (stay hD q1 (k1 v₁ q1))
  have s3 := (near t₃).eventually (stay hD q3 (k3 v₃ q3))
  have hz := r.eventually_zero hC hD hβ hβc hsum hfr' hi'
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hz
  obtain ⟨Pt, hPt, Pq, hPq, hzero⟩ := hz
  have hDpos : ∀ᶠ q : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (D, μ'), ∀ j, 0 < q.1 j := by
    refine Filter.eventually_all.2 fun j => ?_
    have : ContinuousAt (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 j) (D, μ') :=
      ((continuous_apply j).comp continuous_fst).continuousAt
    exact continuousAt_const.eventually_lt this (hD j)
  obtain ⟨U, hU, hUo, hUmem⟩ := mem_nhds_iff.1 (hDpos.and (hPq.and (s1.and s3)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hPt
  set δ := min (ε / 2) (min ((1 - t₁) / 2) ((t₃ - 1) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have d1 : δ ≤ ε / 2 := min_le_left _ _
  have d2 : δ ≤ (1 - t₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ (t₃ - 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r.i, U, t₁, 1 - δ, 1 + δ, t₃, hUo, ⟨_, hUmem⟩, h0, by linarith, by linarith, by linarith,
    by linarith, fun p hp => ?_⟩
  obtain ⟨u0, u1, u2, u3⟩ := hU hp
  obtain ⟨x₁, x1, -⟩ := existsUnique_isOptimal n hn C hC c hc₁ p.1 p.2 u0 t₁
  obtain ⟨x₃, x3, -⟩ := existsUnique_isOptimal n hn C hC c hc₁ p.1 p.2 u0 t₃
  have hmid : ∀ t ∈ Set.Icc (1 - δ) (1 + δ), ∃ w, IsOptimal C c p.1 p.2 t w ∧ w r.i = 0 := by
    intro t ht
    obtain ⟨w, hw, -⟩ := existsUnique_isOptimal n hn C hC c hc₁ p.1 p.2 u0 t
    have hPtt : Pt t := by
      refine hball ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    exact ⟨w, hw, hzero hPtt u1 w hw⟩
  exact ⟨u0, ⟨x₁, x1, u2 _ x1⟩, hmid, ⟨x₃, x3, u3 _ x3⟩⟩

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
  obtain ⟨i, U, t₁, a, b, t₃, hUo, hUn, h0, h1, ha, hb, h3, h⟩ :=
    exists_open_uniform n hn C hC hdiag c hc₁ hc₂
  refine ⟨i, U, hUo, hUn, fun p hp => ?_⟩
  obtain ⟨hD, ⟨w₁, o1, p1⟩, hmid, w₃, o3, p3⟩ := h p hp
  obtain ⟨w₂, o2, z2⟩ := hmid 1 ⟨ha.le, hb.le⟩
  exact ⟨hD, ⟨t₁, 1, t₃, w₁, w₂, w₃, h0, h1.trans ha, hb.trans h3, o1, o2, o3, p1, z2, p3⟩,
    t₁, a, b, t₃, h0, h1, ha.trans hb, h3, ⟨w₁, o1, p1⟩, hmid, ⟨w₃, o3, p3⟩⟩

end PositionLimitsDestroyReentryGuaranteesProve

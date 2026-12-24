/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Scaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Re-entry at the vertex

As in `Vertex.lean`, `C` is positive definite, `D` is positive, `0 < β ≤ c`, `c + β + |F| c = 1`,
and the returns `μ` fit the vertex: they equal `(D C D) w₀` on `i`, `k`, `b`, are larger on `F`
and smaller on the other assets. The scaling meets the sign condition that belongs to `β`, which
is `SignOne` if `β = c` and `SignTwo` if `β < c`. Then asset `i` has weight `0` at `t = 1` and a
positive weight at all other `t` near `1`.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix Topology

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {c β : ℝ} {D μ : Fin n → ℝ}

namespace Roles

variable (r : Roles n)

/-- In the setting of this file, with `SignOne` if `β = c` or `SignTwo` if `β < c`, asset `i` is
held at all `t ≠ 1` near `1`. -/
theorem eventually_pos (hC : C.PosDef) (hD : ∀ j, 0 < D j) (hβ : 0 < β)
    (hsum : c + β + r.F.card * c = 1) (hμ : r.Frame (scaledCov C D *ᵥ r.vertex c β) μ)
    (hi : μ r.i = (scaledCov C D *ᵥ r.vertex c β) r.i)
    (hsign : (β = c ∧ r.SignOne C c β D) ∨ (β < c ∧ r.SignTwo C c β D)) :
    ∀ᶠ t in 𝓝[≠] (1 : ℝ), ∀ w, IsOptimal C c D μ t w → 0 < w r.i := by
  rcases hsign with ⟨h, hs⟩ | ⟨h, hs⟩
  · refine r.criterion_one hC hD hβ h hsum hμ hi ?_
    rw [hi, hμ.1, hμ.2.1]
    exact hs
  · refine r.criterion_two hC hD hβ h hsum hμ hi rfl rfl rfl rfl ?_
    rw [hi, hμ.1, hμ.2.1]
    exact hs

/-- Let `n ≥ 3`, `C` positive definite, `D` positive and `1 / (n - 1) ≤ c`. If asset `i` is held at
all `t ≠ 1` near `1`, there are times `0 < t₁ < 1 < t₃` at which it is held. -/
theorem exists_times (hn : 3 ≤ n) (hC : C.PosDef) (hc : 1 / ((n : ℝ) - 1) ≤ c)
    (hD : ∀ j, 0 < D j)
    (h : ∀ᶠ t in 𝓝[≠] (1 : ℝ), ∀ w, IsOptimal C c D μ t w → 0 < w r.i) :
    ∃ t₁ t₃ w₁ w₃, 0 < t₁ ∧ t₁ < 1 ∧ 1 < t₃ ∧ IsOptimal C c D μ t₁ w₁ ∧
      IsOptimal C c D μ t₃ w₃ ∧ 0 < w₁ r.i ∧ 0 < w₃ r.i := by
  have hlt : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ w, IsOptimal C c D μ t w → 0 < w r.i :=
    h.filter_mono (nhdsWithin_mono _ fun _ ht => ne_of_lt ht)
  have hgt : ∀ᶠ t in 𝓝[>] (1 : ℝ), ∀ w, IsOptimal C c D μ t w → 0 < w r.i :=
    h.filter_mono (nhdsWithin_mono _ fun _ ht => ne_of_gt ht)
  have hpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
  have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  have h3 : ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t := self_mem_nhdsWithin
  obtain ⟨t₁, a1, a2, a3⟩ := (hlt.and (hpos.and h1)).exists
  obtain ⟨t₃, b1, b2⟩ := (hgt.and h3).exists
  obtain ⟨w₁, o1, -⟩ := existsUnique_isOptimal n hn C hC c hc D μ hD t₁
  obtain ⟨w₃, o3, -⟩ := existsUnique_isOptimal n hn C hC c hc D μ hD t₃
  exact ⟨t₁, t₃, w₁, w₃, a2, a3, b2, o1, o3, a1 _ o1, b1 _ o3⟩

/-- In the setting of this file, with `SignOne` if `β = c` or `SignTwo` if `β < c`, and for `n ≥ 3`
and `1 / (n - 1) ≤ c`, asset `i` re-enters, with `t₂ = 1`. -/
theorem reEnters (hn : 3 ≤ n) (hC : C.PosDef) (hc : 1 / ((n : ℝ) - 1) ≤ c)
    (hD : ∀ j, 0 < D j) (hβ : 0 < β) (hβc : β ≤ c)
    (hsum : c + β + r.F.card * c = 1) (hμ : r.Frame (scaledCov C D *ᵥ r.vertex c β) μ)
    (hi : μ r.i = (scaledCov C D *ᵥ r.vertex c β) r.i)
    (hsign : (β = c ∧ r.SignOne C c β D) ∨ (β < c ∧ r.SignTwo C c β D)) :
    ReEnters C c D μ r.i := by
  obtain ⟨t₁, t₃, w₁, w₃, h0, h1, h3, o1, o3, p1, p3⟩ :=
    r.exists_times hn hC hc hD (r.eventually_pos hC hD hβ hsum hμ hi hsign)
  exact ⟨t₁, 1, t₃, w₁, _, w₃, h0, h1, h3, o1, r.isOptimal_vertex hC hD hβ hβc hsum hμ hi.le, o3,
    p1, r.vertex_i c β, p3⟩

/-- Returns with pairwise distinct entries that fit the vertex, if `m` is pairwise distinct on `i`,
`k` and `b`. They exist in the same ordered field as `m`, so they are rational if `m` is. -/
theorem exists_frame {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m : Fin n → K)
    (h1 : m r.i ≠ m r.b) (h2 : m r.i ≠ m r.k) (h3 : m r.b ≠ m r.k) :
    ∃ μ : Fin n → K, Function.Injective μ ∧ r.Frame m μ ∧ μ r.i = m r.i := by
  classical
  set M : K := ∑ j, |m j| with hM
  have hle : ∀ j, |m j| ≤ M := fun j =>
    Finset.single_le_sum (f := fun j => |m j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  let μ : Fin n → K := fun j => if j ∈ r.F then M + 1 + (j : ℕ) else
    if j = r.i ∨ j = r.k ∨ j = r.b then m j else -M - 1 - (j : ℕ)
  have hF : ∀ j ∈ r.F, μ j = M + 1 + (j : ℕ) := fun j hj => by simp [μ, hj]
  have hi : μ r.i = m r.i := by simp [μ, r.hiF]
  have hk : μ r.k = m r.k := by simp [μ, r.hkF]
  have hb : μ r.b = m r.b := by simp [μ, r.hbF]
  have hE : ∀ j, r.Excluded j → μ j = -M - 1 - (j : ℕ) := fun j hj => by
    simp [μ, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
  have hnn : ∀ j : Fin n, (0 : K) ≤ ((j : ℕ) : K) := fun j => Nat.cast_nonneg _
  have hbd : ∀ j, -M ≤ m j ∧ m j ≤ M := fun j => abs_le.1 (hle j)
  refine ⟨μ, fun x y hxy => ?_, ⟨hk, hb, fun f hf => ?_, fun e he => ?_⟩, hi⟩
  · have class3 : ∀ j, (j ∈ r.F ∧ M < μ j) ∨ ((j = r.i ∨ j = r.k ∨ j = r.b) ∧ -M ≤ μ j ∧ μ j ≤ M) ∨
        (r.Excluded j ∧ μ j < -M) := by
      intro j
      rcases r.cases j with h | h | h | h | h
      · exact Or.inr (Or.inl ⟨Or.inl h, by rw [h, hi]; exact hbd _⟩)
      · exact Or.inr (Or.inl ⟨Or.inr (Or.inl h), by rw [h, hk]; exact hbd _⟩)
      · exact Or.inr (Or.inl ⟨Or.inr (Or.inr h), by rw [h, hb]; exact hbd _⟩)
      · exact Or.inl ⟨h, by rw [hF j h]; linarith [hnn j]⟩
      · exact Or.inr (Or.inr ⟨h, by rw [hE j h]; linarith [hnn j]⟩)
    rcases class3 x with ⟨hx, lx⟩ | ⟨hx, lx, lx'⟩ | ⟨hx, lx⟩ <;>
      rcases class3 y with ⟨hy, ly⟩ | ⟨hy, ly, ly'⟩ | ⟨hy, ly⟩
    · rw [hF x hx, hF y hy] at hxy
      exact Fin.ext (Nat.cast_injective (R := K) (by linarith))
    · linarith
    · linarith [hle x, abs_nonneg (m x)]
    · linarith
    · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first
        | rfl
        | (simp only [hi, hk, hb] at hxy
           first
           | exact absurd hxy h1
           | exact absurd hxy h2
           | exact absurd hxy h3
           | exact absurd hxy.symm h1
           | exact absurd hxy.symm h2
           | exact absurd hxy.symm h3)
    · linarith
    · linarith [hle x, abs_nonneg (m x)]
    · linarith
    · rw [hE x hx, hE y hy] at hxy
      exact Fin.ext (Nat.cast_injective (R := K) (by linarith))
  · rw [hF f hf]
    linarith [(hbd f).2, hnn f]
  · rw [hE e he]
    linarith [(hbd e).1, hnn e]

end Roles

/-- For `n ≥ 3`, a real positive definite `C` that is not diagonal, and `1 / (n - 1) ≤ c < 1`, some
asset re-enters for some positive real `D` and some real `μ` with pairwise distinct entries. -/
theorem exists_reEnters_real (hn : 3 ≤ n) (hC : C.PosDef) (hdiag : ¬ C.IsDiag)
    (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1) :
    ∃ D μ : Fin n → ℝ, (∀ j, 0 < D j) ∧ Function.Injective μ ∧ ∃ i, ReEnters C c D μ i := by
  obtain ⟨r, β, O, hβe, hβ, hβc, -, ⟨D, hDO⟩, hO⟩ := exists_open_scalings hn hC hdiag hc₁ hc₂
  obtain ⟨hD, hsign, h1, h2, h3⟩ := hO D hDO
  obtain ⟨μ, hinj, hfr, hi⟩ := r.exists_frame (scaledCov C D *ᵥ r.vertex c β)
    (sub_ne_zero.1 h1) (sub_ne_zero.1 h2) (sub_ne_zero.1 h3)
  exact ⟨D, μ, hD, hinj, r.i,
    r.reEnters hn hC hc₁ hD hβ hβc (by rw [hβe]; ring) hfr hi hsign⟩

/-- The same for rational data. For `n ≥ 3`, a rational positive definite `C` that is not diagonal
and a rational `c` with `1 / (n - 1) ≤ c < 1`, some asset re-enters for some positive rational `D`
and some rational `μ` with pairwise distinct entries. -/
theorem exists_reEnters_rat (hn : 3 ≤ n) {C : Matrix (Fin n) (Fin n) ℚ}
    (hC : (C.map (fun x : ℚ => (x : ℝ))).PosDef) (hdiag : ¬ C.IsDiag) {c : ℚ}
    (hc₁ : 1 / ((n : ℚ) - 1) ≤ c) (hc₂ : c < 1) :
    ∃ D μ : Fin n → ℚ, (∀ j, 0 < D j) ∧ Function.Injective μ ∧ ∃ i,
      ReEnters (C.map (fun x : ℚ => (x : ℝ))) (c : ℝ) (fun j => (D j : ℝ)) (fun j => (μ j : ℝ))
        i := by
  have hdiag' : ¬ (C.map (fun x : ℚ => (x : ℝ))).IsDiag := by
    intro h
    refine hdiag fun a l hal => ?_
    have := h hal
    simpa using this
  have hc₁' : 1 / ((n : ℝ) - 1) ≤ (c : ℝ) := by
    have : ((1 / ((n : ℚ) - 1) : ℚ) : ℝ) ≤ (c : ℝ) := Rat.cast_le.2 hc₁
    push_cast at this
    exact this
  have hc₂' : (c : ℝ) < 1 := by exact_mod_cast hc₂
  obtain ⟨r, β, O, hβe, hβ, hβc, hOo, hOne, hO⟩ :=
    exists_open_scalings hn hC hdiag' hc₁' hc₂'
  have hdense : DenseRange (fun (q : Fin n → ℚ) (j : Fin n) => (q j : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨D, hDO⟩ := hdense.exists_mem_open hOo hOne
  obtain ⟨hD, hsign, h1, h2, h3⟩ := hO _ hDO
  -- the vertex and its returns are rational
  set β' : ℚ := 1 - (r.F.card + 1) * c with hβ'
  have hββ' : β = (β' : ℝ) := by rw [hβe, hβ']; push_cast; ring
  let m : Fin n → ℚ := fun a => ∑ l, D a * C a l * D l * r.vertex c β' l
  have hv : ∀ l, r.vertex (c : ℝ) β l = ((r.vertex c β' l : ℚ) : ℝ) := by
    intro l
    unfold Roles.vertex
    split_ifs
    · exact hββ'
    · rfl
    · simp
  have hm : ∀ a, (scaledCov (C.map (fun x : ℚ => (x : ℝ))) (fun j => (D j : ℝ)) *ᵥ
      r.vertex (c : ℝ) β) a = (m a : ℝ) := by
    intro a
    simp only [m, Matrix.mulVec, dotProduct, scaledCov_apply, hv, Matrix.map_apply]
    push_cast
    rfl
  have hne : ∀ a l, r.gap (C.map (fun x : ℚ => (x : ℝ))) (c : ℝ) β a l (fun j => (D j : ℝ)) ≠ 0 →
      m a ≠ m l := by
    intro a l h he
    apply h
    rw [Roles.gap, hm, hm, he, sub_self]
  obtain ⟨μ, hinj, hfr, hi⟩ := r.exists_frame m (hne _ _ h1) (hne _ _ h2) (hne _ _ h3)
  refine ⟨D, μ, fun j => by exact_mod_cast hD j, hinj, r.i, r.reEnters hn hC hc₁' hD hβ hβc
    (by rw [hβe]; ring) ⟨?_, ?_, fun f hf => ?_, fun e he => ?_⟩ ?_ hsign⟩
  · exact (congrArg _ hfr.1).trans (hm _).symm
  · exact (congrArg _ hfr.2.1).trans (hm _).symm
  · rw [hm]
    exact Rat.cast_lt.2 (hfr.2.2.1 f hf)
  · rw [hm]
    exact Rat.cast_lt.2 (hfr.2.2.2 e he)
  · exact (congrArg _ hi).trans (hm _).symm

end PositionLimitsDestroyReentryGuaranteesProve

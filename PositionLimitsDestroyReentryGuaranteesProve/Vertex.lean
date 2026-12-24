/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Leaving a degenerate vertex

The assets `i`, `k`, `b` are distinct, and `F` is a set of other assets. The vertex `w₀` has weight
`0` on `i`, `β` on `b`, and the limit `c` on `k` and on `F`. All other assets have weight `0`. The
returns `μ` equal `(D C D) w₀` on `i`, `k`, `b`, are larger on `F` and smaller on the other assets.
Then `w₀` is optimal at `t = 1`. The two criteria give sufficient conditions for asset `i` to be
held just before and just after `t = 1`.

Throughout, `C` is positive definite, `D` is positive, `0 < β ≤ c`, and `c + β + |F| c = 1`, so that
`w₀` lies in the polytope.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix Topology

/-- The three distinct assets `i`, `k`, `b` and the set `F` of assets held at the limit. -/
structure Roles (n : ℕ) where
  i : Fin n
  k : Fin n
  b : Fin n
  F : Finset (Fin n)
  hik : i ≠ k
  hib : i ≠ b
  hkb : k ≠ b
  hiF : i ∉ F
  hkF : k ∉ F
  hbF : b ∉ F

namespace Roles

variable {n : ℕ} (r : Roles n)

/-- `e` is none of `i`, `k`, `b` and not in `F`. -/
def Excluded (e : Fin n) : Prop := e ≠ r.i ∧ e ≠ r.k ∧ e ≠ r.b ∧ e ∉ r.F

/-- The vertex: `β` on `b`, the limit `c` on `k` and on `F`, and `0` elsewhere. -/
def vertex {K : Type} [Zero K] (c β : K) (j : Fin n) : K :=
  if j = r.b then β else if j = r.k ∨ j ∈ r.F then c else 0

/-- Apart from asset `i`, the returns `μ` agree with `m` on `k` and `b`, exceed it on `F` and are
smaller on the excluded assets. -/
def Frame {K : Type} [LT K] (m μ : Fin n → K) : Prop :=
  μ r.k = m r.k ∧ μ r.b = m r.b ∧ (∀ f ∈ r.F, m f < μ f) ∧ ∀ e, r.Excluded e → μ e < m e

section
variable {K : Type} [Zero K] (c β : K)

theorem vertex_i : r.vertex c β r.i = 0 := by simp [vertex, r.hib, r.hik, r.hiF]
theorem vertex_k : r.vertex c β r.k = c := by simp [vertex, r.hkb]
theorem vertex_b : r.vertex c β r.b = β := by simp [vertex]
theorem vertex_F {f : Fin n} (hf : f ∈ r.F) : r.vertex c β f = c := by
  have : f ≠ r.b := fun h => r.hbF (h ▸ hf)
  simp [vertex, this, hf]
theorem vertex_excluded {e : Fin n} (he : r.Excluded e) : r.vertex c β e = 0 := by
  simp [vertex, he.2.1, he.2.2.1, he.2.2.2]

end

theorem cases (j : Fin n) : j = r.i ∨ j = r.k ∨ j = r.b ∨ j ∈ r.F ∨ r.Excluded j := by
  unfold Excluded
  tauto

/-- A sum of terms that vanish on the excluded assets. -/
theorem sum_eq {K : Type} [AddCommMonoid K] (f : Fin n → K) (h : ∀ e, r.Excluded e → f e = 0) :
    ∑ j, f j = f r.i + (f r.k + (f r.b + ∑ j ∈ r.F, f j)) := by
  classical
  have hsub : ∑ j ∈ insert r.i (insert r.k (insert r.b r.F)), f j = ∑ j, f j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => h j ?_
    simpa [Excluded] using hj
  rw [← hsub, Finset.sum_insert (by simp [r.hik, r.hib, r.hiF]),
    Finset.sum_insert (by simp [r.hkb, r.hkF]), Finset.sum_insert r.hbF]

theorem sum_vertex (c β : ℝ) : ∑ j, r.vertex c β j = c + β + r.F.card * c := by
  rw [r.sum_eq _ fun e he => r.vertex_excluded c β he, vertex_i, vertex_k, vertex_b,
    Finset.sum_congr rfl fun f hf => r.vertex_F c β hf, Finset.sum_const, nsmul_eq_mul]
  ring

variable {c β : ℝ}

theorem feasible_vertex (hβ : 0 < β) (hβc : β ≤ c) (hsum : c + β + r.F.card * c = 1) :
    Feasible c (r.vertex c β) := by
  refine ⟨(r.sum_vertex c β).trans hsum, fun j => ?_⟩
  unfold vertex
  split_ifs
  · exact ⟨hβ.le, hβc⟩
  · exact ⟨(hβ.trans_le hβc).le, le_rfl⟩
  · exact ⟨le_rfl, (hβ.trans_le hβc).le⟩

variable {C : Matrix (Fin n) (Fin n) ℝ} {D μ : Fin n → ℝ}

theorem grad_one (C : Matrix (Fin n) (Fin n) ℝ) (D μ w : Fin n → ℝ) (j : Fin n) :
    grad C D μ 1 w j = μ j - (scaledCov C D *ᵥ w) j := by
  simp [grad]

/-- The vertex is optimal at `t = 1`. Here the return of asset `i` is at most `(D C D) w₀`. -/
theorem isOptimal_vertex (hC : C.PosDef) (hD : ∀ j, 0 < D j) (hβ : 0 < β) (hβc : β ≤ c)
    (hsum : c + β + r.F.card * c = 1) (hμ : r.Frame (scaledCov C D *ᵥ r.vertex c β) μ)
    (hi : μ r.i ≤ (scaledCov C D *ᵥ r.vertex c β) r.i) :
    IsOptimal C c D μ 1 (r.vertex c β) := by
  refine isOptimal_of_multiplier (isSymm_of_posDef hC) (scaledCov_posDef hC hD).posSemidef
    (r.feasible_vertex hβ hβc hsum) 0 (fun j hj => ?_) (fun j hj => ?_)
  · rw [grad_one]
    rcases r.cases j with rfl | rfl | rfl | h | h
    · exact absurd hj (by rw [vertex_i]; exact lt_irrefl _)
    · rw [hμ.1, sub_self]
    · rw [hμ.2.1, sub_self]
    · exact (sub_pos.2 (hμ.2.2.1 j h)).le
    · exact absurd hj (by rw [r.vertex_excluded c β h]; exact lt_irrefl _)
  · rw [grad_one]
    rcases r.cases j with rfl | rfl | rfl | h | h
    · exact sub_nonpos.2 hi
    · rw [hμ.1, sub_self]
    · rw [hμ.2.1, sub_self]
    · exact absurd hj (by rw [r.vertex_F c β h]; exact lt_irrefl _)
    · exact (sub_neg.2 (hμ.2.2.2 j h)).le

/-- **Claim A.** For all `t` near `1` the optimal portfolio is `0` on the excluded assets, and if it
is `0` on asset `i`, it is `c` on `F`. It is also positive on `b` and `k`. -/
theorem claimA (hC : C.PosDef) (hD : ∀ j, 0 < D j) (hβ : 0 < β) (hβc : β ≤ c)
    (hsum : c + β + r.F.card * c = 1) (hμ : r.Frame (scaledCov C D *ᵥ r.vertex c β) μ)
    (hi : μ r.i = (scaledCov C D *ᵥ r.vertex c β) r.i) :
    ∀ᶠ t in 𝓝 (1 : ℝ), ∀ w, IsOptimal C c D μ t w →
      (∀ e, r.Excluded e → w e = 0) ∧ (∀ f ∈ r.F, w f = c) ∧ 0 < w r.b ∧ 0 < w r.k := by
  have hc : 0 < c := hβ.trans_le hβc
  have hopt := r.isOptimal_vertex hC hD hβ hβc hsum hμ hi.le
  have hcont : ∀ j, ContinuousAt (fun z : Param n × (Fin n → ℝ) =>
      grad C z.1.2.1 z.1.2.2 z.1.1 z.2 j) ((1, D, μ), r.vertex c β) :=
    fun j => (continuous_grad C j).continuousAt
  have hw : ∀ j, ContinuousAt (fun z : Param n × (Fin n → ℝ) => z.2 j)
      (((1, D, μ), r.vertex c β) : Param n × (Fin n → ℝ)) :=
    fun j => ((continuous_apply j).comp continuous_snd).continuousAt
  have hE : ∀ᶠ z : Param n × (Fin n → ℝ) in 𝓝 ((1, D, μ), r.vertex c β),
      ∀ e, r.Excluded e → grad C z.1.2.1 z.1.2.2 z.1.1 z.2 e
        < grad C z.1.2.1 z.1.2.2 z.1.1 z.2 r.i := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : r.Excluded e
    · refine ((hcont e).eventually_lt (hcont r.i) ?_).mono fun z hz _ => hz
      simp only [grad_one]
      have := hμ.2.2.2 e he
      linarith
    · exact Filter.Eventually.of_forall fun z h => absurd h he
  have hF : ∀ᶠ z : Param n × (Fin n → ℝ) in 𝓝 ((1, D, μ), r.vertex c β),
      ∀ f, f ∈ r.F → grad C z.1.2.1 z.1.2.2 z.1.1 z.2 r.b
        < grad C z.1.2.1 z.1.2.2 z.1.1 z.2 f := by
    refine Filter.eventually_all.2 fun f => ?_
    by_cases hf : f ∈ r.F
    · refine ((hcont r.b).eventually_lt (hcont f) ?_).mono fun z hz _ => hz
      simp only [grad_one]
      have := hμ.2.2.1 f hf
      have := hμ.2.1
      linarith
    · exact Filter.Eventually.of_forall fun z h => absurd h hf
  have h1 : ∀ᶠ z : Param n × (Fin n → ℝ) in 𝓝 ((1, D, μ), r.vertex c β), z.2 r.i < c :=
    (hw r.i).eventually_lt continuousAt_const (by simpa [vertex_i] using hc)
  have h2 : ∀ᶠ z : Param n × (Fin n → ℝ) in 𝓝 ((1, D, μ), r.vertex c β), 0 < z.2 r.b :=
    continuousAt_const.eventually_lt (hw r.b) (by simpa [vertex_b] using hβ)
  have h3 : ∀ᶠ z : Param n × (Fin n → ℝ) in 𝓝 ((1, D, μ), r.vertex c β), 0 < z.2 r.k :=
    continuousAt_const.eventually_lt (hw r.k) (by simpa [vertex_k] using hc)
  have hall := eventually_of_isOptimal (p₀ := (1, D, μ))
    (R := fun p w =>
      (∀ e, r.Excluded e → grad C p.2.1 p.2.2 p.1 w e < grad C p.2.1 p.2.2 p.1 w r.i) ∧
      (∀ f, f ∈ r.F → grad C p.2.1 p.2.2 p.1 w r.b < grad C p.2.1 p.2.2 p.1 w f) ∧
      w r.i < c ∧ 0 < w r.b ∧ 0 < w r.k) hC hD hopt
    (hE.and (hF.and (h1.and (h2.and h3))))
  have hpath : ContinuousAt (fun t : ℝ => ((t, D, μ) : Param n)) 1 := by fun_prop
  filter_upwards [hpath.eventually hall] with t ht w hopt'
  obtain ⟨gE, gF, wi, wb, wk⟩ := ht w hopt'
  have hs := isSymm_of_posDef hC
  refine ⟨fun e he => ?_, fun f hf => ?_, wb, wk⟩
  · by_contra hne
    have hpos : 0 < w e := lt_of_le_of_ne (hopt'.1.2 e).1 (Ne.symm hne)
    exact absurd (hopt'.exchange hs hpos wi) (not_le.2 (gE e he))
  · by_contra hne
    have hlt : w f < c := lt_of_le_of_ne (hopt'.1.2 f).2 hne
    exact absurd (hopt'.exchange hs wb hlt) (not_le.2 (gF f hf))

/-- A portfolio that is `0` on `i` and the excluded assets and `c` on `F` differs from the vertex by
a shift from `k` to `b`. -/
theorem eq_vertex_add (hsum : c + β + r.F.card * c = 1) {w : Fin n → ℝ} (hw : ∑ j, w j = 1)
    (hi : w r.i = 0) (hE : ∀ e, r.Excluded e → w e = 0) (hF : ∀ f ∈ r.F, w f = c) :
    w = r.vertex c β + (w r.b - β) • (Pi.single r.b 1 - Pi.single r.k 1) := by
  have hk : w r.k = c - (w r.b - β) := by
    rw [r.sum_eq _ hE, hi, Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul] at hw
    linarith
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rcases r.cases j with rfl | rfl | rfl | h | h
  · simp [hi, vertex_i, r.hib, r.hik]
  · rw [hk]
    simp [vertex_k, r.hkb]
    ring
  · simp [vertex_b, r.hkb.symm]
  · have h1 : j ≠ r.b := fun e => r.hbF (e ▸ h)
    have h2 : j ≠ r.k := fun e => r.hkF (e ▸ h)
    simp [hF j h, r.vertex_F c β h, h1, h2]
  · simp [hE j h, r.vertex_excluded c β h, h.2.1, h.2.2.1]

/-- The gradient after a shift of size `y` from `k` to `b`, at an asset whose return equals
`(D C D) w₀`. -/
theorem grad_shift (C : Matrix (Fin n) (Fin n) ℝ) (D μ : Fin n → ℝ) (t y : ℝ) {j : Fin n}
    (hj : μ j = (scaledCov C D *ᵥ r.vertex c β) j) :
    grad C D μ t (r.vertex c β + y • (Pi.single r.b 1 - Pi.single r.k 1)) j
      = (t - 1) * μ j - y * (scaledCov C D j r.b - scaledCov C D j r.k) := by
  simp only [grad, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply, ← hj]
  ring

/-- What the exchange criterion says when asset `i` has weight `0` at some `t` near `1`: the
portfolio is a shift of size `y ≥ 0` from `k` to `b`, with the displayed inequalities. -/
theorem shift_of_zero (hC : C.PosDef) (hD : ∀ j, 0 < D j) (hβ : 0 < β) (hβc : β ≤ c)
    (hsum : c + β + r.F.card * c = 1) (hμ : r.Frame (scaledCov C D *ᵥ r.vertex c β) μ)
    (hi : μ r.i = (scaledCov C D *ᵥ r.vertex c β) r.i) :
    ∀ᶠ t in 𝓝 (1 : ℝ), ∀ w, IsOptimal C c D μ t w → w r.i = 0 →
      ∃ y, 0 ≤ y ∧ y ≤ c - β ∧ w = r.vertex c β + y • (Pi.single r.b 1 - Pi.single r.k 1) ∧
        grad C D μ t w r.i ≤ grad C D μ t w r.b ∧ grad C D μ t w r.i ≤ grad C D μ t w r.k ∧
        (0 < y → grad C D μ t w r.k ≤ grad C D μ t w r.b) ∧
        (y < c - β → grad C D μ t w r.b ≤ grad C D μ t w r.k) := by
  filter_upwards [r.claimA hC hD hβ hβc hsum hμ hi] with t ht w hopt hw0
  obtain ⟨hE, hF, wb, wk⟩ := ht w hopt
  have hs := isSymm_of_posDef hC
  have hc : 0 < c := hβ.trans_le hβc
  have heq := r.eq_vertex_add hsum hopt.1.1 hw0 hE hF
  have hk : w r.k = c - (w r.b - β) := by
    have := congrFun heq r.k
    simp [vertex_k, r.hkb] at this
    linarith
  have hkc := (hopt.1.2 r.k).2
  have hbc := (hopt.1.2 r.b).2
  refine ⟨w r.b - β, by linarith, by linarith, heq, hopt.exchange hs wb (by rw [hw0]; exact hc),
    hopt.exchange hs wk (by rw [hw0]; exact hc), fun hy => hopt.exchange hs wb (by linarith),
    fun hy => hopt.exchange hs wk (by linarith)⟩

/-- **Criterion I.** Let `β = c`. If `μ i - μ b` and `μ i - μ k` are nonzero with opposite signs,
asset `i` is held at all `t ≠ 1` near `1`. -/
theorem criterion_one (hC : C.PosDef) (hD : ∀ j, 0 < D j) (hβ : 0 < β) (hβc : β = c)
    (hsum : c + β + r.F.card * c = 1) (hμ : r.Frame (scaledCov C D *ᵥ r.vertex c β) μ)
    (hi : μ r.i = (scaledCov C D *ᵥ r.vertex c β) r.i)
    (hsign : (μ r.i - μ r.b) * (μ r.i - μ r.k) < 0) :
    ∀ᶠ t in 𝓝[≠] (1 : ℝ), ∀ w, IsOptimal C c D μ t w → 0 < w r.i := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (r.shift_of_zero hC hD hβ hβc.le hsum hμ hi),
    self_mem_nhdsWithin] with t ht htne w hopt
  by_contra hneg
  have hw0 : w r.i = 0 := le_antisymm (not_lt.1 hneg) (hopt.1.2 r.i).1
  obtain ⟨y, hy0, hy1, heq, h1, h2, -, -⟩ := ht w hopt hw0
  have hy : y = 0 := by linarith
  rw [heq, r.grad_shift C D μ t y hi, r.grad_shift C D μ t y hμ.2.1, hy] at h1
  rw [heq, r.grad_shift C D μ t y hi, r.grad_shift C D μ t y hμ.1, hy] at h2
  have ht0 : t - 1 ≠ 0 := sub_ne_zero.2 htne
  have h1' : (t - 1) * (μ r.i - μ r.b) ≤ 0 := by linarith
  have h2' : (t - 1) * (μ r.i - μ r.k) ≤ 0 := by linarith
  have h3 := mul_nonneg_of_nonpos_of_nonpos h1' h2'
  have h4 : 0 < (t - 1) ^ 2 := by positivity
  nlinarith

/-- **Criterion II.** Let `0 < β < c`, and write `A = μ i - μ b`, `B = μ b - μ k`,
`G = Q i b - Q i k - Q b b + Q b k` and `V = Q b b + Q k k - 2 Q b k > 0`, where `Q = D C D`. If
`G B / V < A < 0` and `B > 0`, or `0 < A < G B / V` and `B < 0`, asset `i` is held at all `t ≠ 1`
near `1`. The conditions are written without the division by `V`. -/
theorem criterion_two (hC : C.PosDef) (hD : ∀ j, 0 < D j) (hβ : 0 < β) (hβc : β < c)
    (hsum : c + β + r.F.card * c = 1) (hμ : r.Frame (scaledCov C D *ᵥ r.vertex c β) μ)
    (hi : μ r.i = (scaledCov C D *ᵥ r.vertex c β) r.i) {A B G V : ℝ}
    (hA : A = μ r.i - μ r.b) (hB : B = μ r.b - μ r.k)
    (hG : G = scaledCov C D r.i r.b - scaledCov C D r.i r.k - scaledCov C D r.b r.b
      + scaledCov C D r.b r.k)
    (hV : V = scaledCov C D r.b r.b + scaledCov C D r.k r.k - 2 * scaledCov C D r.b r.k)
    (hcrit : (G * B < A * V ∧ A < 0 ∧ 0 < B) ∨ (0 < A ∧ A * V < G * B ∧ B < 0)) :
    ∀ᶠ t in 𝓝[≠] (1 : ℝ), ∀ w, IsOptimal C c D μ t w → 0 < w r.i := by
  have hsymm : scaledCov C D r.k r.b = scaledCov C D r.b r.k :=
    (scaledCov_isSymm (isSymm_of_posDef hC) D).apply r.b r.k
  have hVpos : 0 < V := by
    have hne : (Pi.single r.b 1 - Pi.single r.k 1 : Fin n → ℝ) ≠ 0 := by
      intro h
      have := congrFun h r.b
      simp [r.hkb.symm] at this
    have h := (scaledCov_posDef hC hD).dotProduct_mulVec_pos hne
    simp only [star_trivial, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
      Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply] at h
    rw [hV]
    linarith
  have hnear : ∀ᶠ t in 𝓝 (1 : ℝ), |t - 1| * |B| < (c - β) * V := by
    have hcont : ContinuousAt (fun t : ℝ => |t - 1| * |B|) 1 := by fun_prop
    exact hcont.eventually_lt continuousAt_const
      (by simpa using mul_pos (sub_pos.2 hβc) hVpos)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (r.shift_of_zero hC hD hβ hβc.le hsum hμ hi),
    mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin] with t ht hsmall htne w hopt
  by_contra hneg
  have hw0 : w r.i = 0 := le_antisymm (not_lt.1 hneg) (hopt.1.2 r.i).1
  obtain ⟨y, hy0, hy1, heq, h1, -, h3, h4⟩ := ht w hopt hw0
  rw [heq, r.grad_shift C D μ t y hμ.2.1, r.grad_shift C D μ t y hμ.1, hsymm] at h3 h4
  rw [heq, r.grad_shift C D μ t y hi, r.grad_shift C D μ t y hμ.2.1] at h1
  have g1 : (t - 1) * A ≤ y * G := by rw [hA, hG]; linarith
  have g3 : 0 < y → y * V ≤ (t - 1) * B := by
    intro hy
    have := h3 hy
    rw [hB, hV]
    linarith
  have hylt : y < c - β := by
    rcases hy1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h5 := g3 (by rw [h]; linarith)
      have h6 : (t - 1) * B ≤ |t - 1| * |B| := by
        rw [← abs_mul]
        exact le_abs_self _
      rw [h] at h5
      linarith
  have g4 : (t - 1) * B ≤ y * V := by
    have := h4 hylt
    rw [hB, hV]
    linarith
  -- either `(t - 1) B > 0`, and then `y V = (t - 1) B`, or `y = 0`
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.2 htne
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · rcases hcrit with ⟨-, a1, a2⟩ | ⟨a0, a1, a2⟩
    · have hy : y = 0 := by
        by_contra hne
        have hypos := lt_of_le_of_ne hy0 (Ne.symm hne)
        nlinarith [g3 hypos, mul_pos hypos hVpos]
      rw [hy] at g1
      nlinarith
    · have hb : 0 < (t - 1) * B := mul_pos_of_neg_of_neg hlt a2
      have hypos : 0 < y := by
        by_contra hne
        have : y = 0 := le_antisymm (not_lt.1 hne) hy0
        rw [this] at g4
        linarith
      have heq' : y * V = (t - 1) * B := le_antisymm (g3 hypos) g4
      have h7 : (t - 1) * A * V ≤ y * G * V := mul_le_mul_of_nonneg_right g1 hVpos.le
      have h8 : y * G * V = (t - 1) * B * G := by rw [← heq']; ring
      nlinarith
  · rcases hcrit with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
    · have hb : 0 < (t - 1) * B := mul_pos hgt a2
      have hypos : 0 < y := by
        by_contra hne
        have : y = 0 := le_antisymm (not_lt.1 hne) hy0
        rw [this] at g4
        linarith
      have heq' : y * V = (t - 1) * B := le_antisymm (g3 hypos) g4
      have h7 : (t - 1) * A * V ≤ y * G * V := mul_le_mul_of_nonneg_right g1 hVpos.le
      have h8 : y * G * V = (t - 1) * B * G := by rw [← heq']; ring
      nlinarith
    · have hy : y = 0 := by
        by_contra hne
        have hypos := lt_of_le_of_ne hy0 (Ne.symm hne)
        nlinarith [g3 hypos, mul_pos hypos hVpos]
      rw [hy] at g1
      nlinarith

end Roles

end PositionLimitsDestroyReentryGuaranteesProve

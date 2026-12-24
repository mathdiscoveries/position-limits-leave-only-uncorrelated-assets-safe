/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PositionLimitsDestroyReentryGuaranteesProve.Exchange
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# There is exactly one optimal portfolio

Existence follows from compactness of the polytope, uniqueness from positive definiteness. The file
also covers the position limits below `1 / (n - 1)`.
-/

@[expose] public section

namespace PositionLimitsDestroyReentryGuaranteesProve

open Matrix

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {c t : ℝ} {D μ v w : Fin n → ℝ}

/-- For positive definite `C` and positive `D` there is at most one optimal portfolio. -/
theorem IsOptimal.unique (hC : C.PosDef) (hD : ∀ j, 0 < D j) (hv : IsOptimal C c D μ t v)
    (hw : IsOptimal C c D μ t w) : v = w := by
  by_contra hne
  have hsymm := isSymm_of_posDef hC
  obtain ⟨ν, h1, h2⟩ := exists_multiplier_of_exchange hw.1
    fun _ _ hp hr => hw.exchange hsymm hp hr
  have hlin := dotProduct_sub_nonpos_of_multiplier hw.1 hv.1 ν h1 h2
  have hq : 0 < (v - w) ⬝ᵥ scaledCov C D *ᵥ (v - w) := by
    simpa using (scaledCov_posDef hC hD).dotProduct_mulVec_pos (sub_ne_zero.2 hne)
  have hexp := objective_add hsymm D μ t w (v - w)
  rw [add_sub_cancel] at hexp
  have := hv.2 w hw.1
  linarith

theorem isCompact_feasible (n : ℕ) (c : ℝ) : IsCompact {w : Fin n → ℝ | Feasible c w} := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) c) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsum : IsClosed {w : Fin n → ℝ | ∑ j, w j = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  refine (hbox.inter_left hsum).of_isClosed_subset ?_ fun w hw => ⟨hw.1, fun j _ => hw.2 j⟩
  have : {w : Fin n → ℝ | Feasible c w} =
      {w : Fin n → ℝ | ∑ j, w j = 1} ∩ Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) c := by
    ext w
    simp only [Feasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc]
  rw [this]
  exact hsum.inter hbox.isClosed

theorem objective_eq_sum (C : Matrix (Fin n) (Fin n) ℝ) (D μ : Fin n → ℝ) (t : ℝ)
    (w : Fin n → ℝ) : objective C D μ t w =
      t * ∑ j, μ j * w j - (1 / 2) * ∑ j, w j * ∑ l, D j * C j l * D l * w l := by
  simp only [objective, dotProduct, Matrix.mulVec, scaledCov_apply]

/-- The equal-weight portfolio of `n ≥ 1` assets is feasible when `1 / n ≤ c`. -/
theorem feasible_equal (hn : 0 < n) (hc : 1 / (n : ℝ) ≤ c) :
    Feasible c (fun _ : Fin n => 1 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨?_, fun _ => ⟨by positivity, hc⟩⟩
  simp [hn'.ne']

theorem one_div_le_of_one_div_sub_one_le (hn : 3 ≤ n) (hc : 1 / ((n : ℝ) - 1) ≤ c) :
    1 / (n : ℝ) ≤ c := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact (one_div_le_one_div_of_le (by linarith) (by linarith)).trans hc

/-- Some portfolio is optimal as soon as some portfolio is feasible. -/
theorem exists_isOptimal (C : Matrix (Fin n) (Fin n) ℝ) (D μ : Fin n → ℝ) (t : ℝ)
    (h : ∃ w : Fin n → ℝ, Feasible c w) : ∃ w, IsOptimal C c D μ t w := by
  have hcont : Continuous fun w : Fin n → ℝ => objective C D μ t w := by
    simp only [objective_eq_sum]
    fun_prop
  obtain ⟨w, hw, hmax⟩ := (isCompact_feasible n c).exists_isMaxOn h hcont.continuousOn
  exact ⟨w, hw, fun v hv => hmax hv⟩

/-- For `n ≥ 3`, `C` positive definite, `D` positive, any real `μ` and `1 / (n - 1) ≤ c`, there is
exactly one optimal portfolio at each real `t`. -/
theorem existsUnique_isOptimal (n : ℕ) (hn : 3 ≤ n) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef)
    (c : ℝ) (hc : 1 / ((n : ℝ) - 1) ≤ c) (D μ : Fin n → ℝ) (hD : ∀ j, 0 < D j) (t : ℝ) :
    ∃! w, IsOptimal C c D μ t w := by
  obtain ⟨w, hw⟩ := exists_isOptimal C D μ t
    ⟨_, feasible_equal (by omega) (one_div_le_of_one_div_sub_one_le hn hc)⟩
  exact ⟨w, hw, fun v hv => hv.unique hC hD hw⟩

/-! ## Limits below `1 / (n - 1)` -/

/-- If `c < 1 / n`, no portfolio of `n ≥ 1` assets is feasible. -/
theorem not_feasible_of_lt (hn : 0 < n) (hc : c < 1 / (n : ℝ)) (w : Fin n → ℝ) :
    ¬ Feasible c w := by
  intro h
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : ∑ j, w j ≤ ∑ _j : Fin n, c := Finset.sum_le_sum fun j _ => (h.2 j).2
  rw [h.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 := (lt_div_iff₀ hn').1 hc
  linarith

/-- If `n ≥ 2` and `c < 1 / (n - 1)`, every feasible portfolio holds every asset. -/
theorem Feasible.pos_of_lt (hn : 2 ≤ n) (hc : c < 1 / ((n : ℝ) - 1)) (hw : Feasible c w)
    (i : Fin n) : 0 < w i := by
  by_contra hi
  have hi0 : w i = 0 := le_antisymm (not_lt.1 hi) (hw.2 i).1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ∑ j ∈ Finset.univ.erase i, w j ≤ ∑ _j ∈ Finset.univ.erase i, c :=
    Finset.sum_le_sum fun j _ => (hw.2 j).2
  have h2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
  rw [hw.1, hi0, zero_add] at h2
  rw [h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at h1
  have h3 := (lt_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 1)).1 hc
  linarith

/-- If `n ≥ 2` and `c < 1 / (n - 1)`, no asset re-enters, whatever `C`, `D` and `μ` are. -/
theorem not_reEnters_of_lt (hn : 2 ≤ n) (hc : c < 1 / ((n : ℝ) - 1)) (i : Fin n) :
    ¬ ReEnters C c D μ i := by
  rintro ⟨_, _, _, _, w₂, _, -, -, -, -, h2, -, -, hz, -⟩
  exact (h2.1.pos_of_lt hn hc i).ne' hz

end PositionLimitsDestroyReentryGuaranteesProve

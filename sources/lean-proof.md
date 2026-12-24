# Notes on the Lean proof

The Lean proof follows `proof.md`. This file names the library theorem behind each step and says where the Lean argument
differs. Module names are relative to `PositionLimitsDestroyReentryGuaranteesProve`, and `Roles.` is the namespace of the
theorems about the chosen assets.

| Step in `proof.md` | Lean theorem | Module |
|---|---|---|
| Idea, `w0` is optimal at `t = 1` | `isOptimal_one_of_returns` | `Exchange` |
| Section 0, (X), both directions | `isOptimal_iff_exchange`, `exists_multiplier_of_exchange` | `Exchange` |
| Section 0, uniqueness of the maximizer | `IsOptimal.unique`, `existsUnique_isOptimal` | `Existence` |
| Section 0, (Y) | `continuous_objective`, `continuous_grad`, `eventually_of_isOptimal`, `continuousOn_optimal` | `Continuity` |
| Section 1, formula (1) | `isOptimal_iff_clip` | `Diagonal` |
| Section 1, nested supports and safety | `diagonal_support_antitone`, `not_reEnters_of_isDiag` | `Diagonal` |
| Section 2, correlations of absolute value below 1 | `abs_corr_lt_one` | `Scaling` |
| Section 2, choice of a pair and (2) | `exists_triple` | `Scaling` |
| Section 2, `q`, `beta` and the size of `F` | `exists_filler` | `Scaling` |
| Section 2, `w0` lies in `P_c` | `Roles.feasible_vertex` | `Vertex` |
| Section 2, choice of `mu`, distinct entries | `Roles.exists_frame` | `Reentry` |
| Section 2, `w(1) = w0` | `Roles.isOptimal_vertex` | `Vertex` |
| Claim A | `Roles.claimA` | `Vertex` |
| Criterion I | `Roles.criterion_one` | `Vertex` |
| Case I, choice of `h` | `Roles.gap_base`, `Roles.exists_signOne` | `Scaling` |
| Criterion II | `Roles.criterion_two` | `Vertex` |
| Case II, reduction to three assets | `Roles.gap_base` | `Scaling` |
| Identity (3), and `S` as `-det Q'` times the `i`-th entry of `Q'⁻¹ (1, 1, 1)ᵀ`, the sum of row `i` of `Q'⁻¹`, for `det Q' ≠ 0` | `gap_identity`, `S_eq_neg_det_mul` | `Scaling` |
| `S` and the weight of asset `i` in the portfolio of least variance | `minVariance_solution`, `S_eq_neg_mul_minVariance` | `MinVariance` |
| Consequence of the identity | `sign_consequence` | `Scaling` |
| Case II, choice of `h` | `Roles.exists_signTwo` | `Scaling` |
| Distinctness | `Roles.gap_second_difference`, `Roles.exists_gap_ne` | `Scaling` |
| Open set of scalings | `exists_open_scalings` | `Scaling` |
| Section 5 | `Roles.eventually_pos`, `exists_reEnters_rat`, `exists_reEnters_real`, `capped_safe_iff_diagonal` | `Reentry`, `Main` |
| Supplement (b), with a fixed interval around `1` | `Roles.eventually_zero`, `exists_open_uniform`, `nondiagonal_open_reentry` | `OpenSet` |
| Supplement (c) | `capped_safe_iff_diagonal_real` | `Main` |
| Remark 1 | `Feasible.pos_of_lt`, `not_reEnters_of_lt`, `not_feasible_of_lt` | `Existence` |
| Remark 2 | `not_reEnters_one_of_nonpos`, `negative_instance_safe_one`, `negative_instance_unsafe` | `Remarks` |
| Remark 3 | `negative_instance_by_hand` | `Remarks` |

## Differences

- **Nested supports.** The proof of `diagonal_support_antitone` compares assets `i` and `j` directly through the exchange
  criterion instead of comparing the numbers `theta`. Formula (1) is proved separately.
- **Continuity.** Instead of taking limits along sequences, `eventually_of_isOptimal` says that whatever holds for all data
  and portfolios near an optimal pair holds for the optimal portfolio of all nearby data.
- **One set-up for both cases.** Lean writes `|F| = m` and `beta = 1 - (m + 1) c` with `m + 2` the least integer that is at
  least `1/c`. Then `0 < beta ≤ c`. Case I is `beta = c` and Case II is `beta < c`. Claim A is proved once for both and
  also gives `w_f(t) = c` when `w_i(t) > 0`.
- **Criterion II** is stated without the division by `V > 0`: `G B < A V` replaces `G B / V < A`.
- **Limits.** Where the proof lets some `h_j` tend to `0`, Lean puts these `h_j` equal to `0`, where the strict inequalities
  still make sense. The conditions define an open set, so a small positive change keeps them (`Roles.exists_pos_mem`). In
  Case II with a positive correlation `h_k` stays a small positive number, because `S` vanishes at `h_k = 0`.
- **Distinctness.** Instead of quoting that a nonzero polynomial has a zero set with empty interior, Lean uses the second
  difference in `D_k`, which is `-2 c C_kk h^2` and so not zero.
- **Rational data.** Points with rational entries are dense, so the open set of scalings contains one. The vertex, `D C D`
  and then `mu` are computed in the rationals.
- **Remark 2.** The proof quotes a classification for `c = 1`. Lean proves the part that is needed: for positive definite
  `C` with no positive off-diagonal entry, positive `D` and any `mu`, no asset re-enters at `c = 1`.

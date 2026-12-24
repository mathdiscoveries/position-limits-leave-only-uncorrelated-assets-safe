# Formalization Status (`PositionLimitsDestroyReentryGuaranteesProve`)

**Remaining barriers: 0 of 7 compared theorems. External hypotheses: 0.**

All 7 compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json` are proved in Lean 4 from
Mathlib, without assuming any cited result (`0 sorry` outside `Challenge.lean`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only). They cover the written theorem, its supplements (a), (b) and (c)
and the two numerical instances in full.

`PositionLimitsDestroyReentryGuaranteesProve/Verify.lean` prints the axioms of the 7 compared theorems, of 93
supporting public theorems of the library, and of the 17 theorems of `Sanity.lean`.

| # | Compared theorem | Part | Status | Module |
|---|---|---|---|---|
| 1 | `existsUnique_isOptimal` | setting | proved | `Existence` |
| 2 | `capped_safe_iff_diagonal` | theorem | proved | `Main` |
| 3 | `capped_safe_iff_diagonal_real` | supplement (c) | proved | `Main` |
| 4 | `diagonal_support_antitone` | supplement (a) | proved | `Diagonal` |
| 5 | `nondiagonal_open_reentry` | supplement (b) | proved | `OpenSet` |
| 6 | `negative_correlation_instance` | instance 1 | proved | `Instances` |
| 7 | `positive_correlation_instance` | instance 2 | proved | `Instances` |

## Limits of the result

- The equivalence is for `n ≥ 3` assets and `1/(n-1) ≤ c < 1`, for symmetric positive definite `C`. Nothing is
  claimed about a characterization at `c = 1`.
- For `n ≥ 2` and `c < 1/(n-1)` no asset can re-enter, whatever `C`, `D` and `μ` are, because every feasible portfolio
  holds every asset (`not_reEnters_of_lt`, a supporting theorem that is not compared).

## Not formalized: finite computations

The program that accompanies the written proof checks examples in exact arithmetic. It is supplementary, and no
theorem depends on it. The two instances of the statement are proved in Lean.

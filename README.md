# Under any position limit 1/(n-1) <= c < 1, only diagonal covariances rule out portfolio re-entry (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

An investor divides a budget among `n` assets. At risk tolerance `t > 0` the chosen portfolio `w(t)` maximizes
`t μᵀw - (1/2) wᵀ(D C D)w`, where `μ` holds the expected returns and `D C D` is the covariance matrix. Here `C` is
symmetric positive definite and `D` is a diagonal matrix of positive scalings. The weights sum to `1`, and each lies
between `0` and a position limit `c`.

As `t` grows an asset may be dropped and later bought back. It *re-enters* if its weight is positive, then zero, then
positive again at some `0 < t₁ < t₂ < t₃`. For `n ≥ 3` and `1/(n-1) ≤ c < 1`, this package proves that no asset
re-enters for any positive `D` and any `μ` with pairwise distinct entries if and only if `C` is diagonal, that is, if
and only if the assets are pairwise uncorrelated. So one nonzero correlation, however small, allows re-entry for some
`D` and `μ`, also when `c` is close to `1`.

## Scope and Verified Claims

This package proves all **7 of 7** compared theorems declared in `Challenge.lean`, exported in `Solution.lean` and
listed in `comparator.json`. They cover the written theorem and its supplements in full.
`PositionLimitsDestroyReentryGuaranteesProve/Verify.lean` prints the axioms of 117 public theorems: the 7
compared, 93 supporting, and the 17 theorems of `PositionLimitsDestroyReentryGuaranteesProve/Sanity.lean`, which
test the definitions and hypotheses. There is no `sorry` outside `Challenge.lean`, no `native_decide`, no
assumption from another paper, and only the standard axioms `propext`, `Classical.choice` and `Quot.sound` are used.

1. `PositionLimitsDestroyReentryGuaranteesProve.existsUnique_isOptimal`, setting: For n >= 3, a real positive definite C, 1/(n-1) <= c, positive real D and any real mu, there is exactly one optimal portfolio at each real t.
2. `PositionLimitsDestroyReentryGuaranteesProve.capped_safe_iff_diagonal`, theorem: For n >= 3, a rational symmetric positive definite C and a rational c with 1/(n-1) <= c < 1, no asset re-enters for any positive rational D and any rational mu with pairwise distinct entries if and only if C is diagonal.
3. `PositionLimitsDestroyReentryGuaranteesProve.capped_safe_iff_diagonal_real`, supplement (c): For n >= 3, a real symmetric positive definite C and a real c with 1/(n-1) <= c < 1, no asset re-enters for any positive real D and any real mu with pairwise distinct entries if and only if C is diagonal.
4. `PositionLimitsDestroyReentryGuaranteesProve.diagonal_support_antitone`, supplement (a): For any n and any real c, a real positive definite diagonal C, positive real D and any real mu, whose entries may coincide, if 0 < s <= t then every asset held in an optimal portfolio at t is held in every optimal portfolio at s.
5. `PositionLimitsDestroyReentryGuaranteesProve.nondiagonal_open_reentry`, supplement (b): For n >= 3, a real symmetric positive definite C that is not diagonal and a real c with 1/(n-1) <= c < 1, there are an asset i and a nonempty open set U of real pairs (D, mu), all with positive D, such that for every pair in U asset i re-enters, and its weight is zero for all t in an interval [a, b] with 0 < t1 < a < b < t3 and positive at t1 and t3.
6. `PositionLimitsDestroyReentryGuaranteesProve.negative_correlation_instance`, instance 1: For n = 3, c = 3/4, C = [[1,0,0],[0,1,-1/2],[0,-1/2,1]], which is positive definite, D the identity and mu = (0, 5, -1), the optimal portfolios are (1/25, 17/25, 7/25) at t = 1/10, (0, 3/4, 1/4) at t = 1/8 and (1/80, 3/4, 19/80) at t = 3/20, so the first asset re-enters.
7. `PositionLimitsDestroyReentryGuaranteesProve.positive_correlation_instance`, instance 2: For n = 3, c = 3/4, C = [[1,1/2,0],[1/2,1,0],[0,0,1]], which is positive definite, D = diag(3, 1, 3) and mu = (9/8, 3/4, 9/4), the optimal portfolios are (1/160, 3/4, 39/160) at t = 9/10, (0, 3/4, 1/4) at t = 1 and (1/155, 903/1240, 329/1240) at t = 11/10, so the first asset re-enters.

**Limits of the result.** The equivalence needs `n ≥ 3` and `1/(n-1) ≤ c < 1`. Nothing is claimed about a
characterization at `c = 1`. The scaling `D` and the returns `μ` for which an asset re-enters depend on `C` and `c`.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: statements, proofs exported under the same names, and
  comparator configuration.
- `PositionLimitsDestroyReentryGuaranteesProve/Defs.lean`: the definitions, repeated in `Challenge.lean`.
- `PositionLimitsDestroyReentryGuaranteesProve/Exchange.lean`: when a portfolio is optimal, in terms of the gradient.
- `PositionLimitsDestroyReentryGuaranteesProve/Existence.lean`: existence and uniqueness, and limits below `1/(n-1)`.
- `PositionLimitsDestroyReentryGuaranteesProve/Continuity.lean`: continuity of the optimal portfolio in the data.
- `PositionLimitsDestroyReentryGuaranteesProve/Diagonal.lean`: diagonal `C`.
- `PositionLimitsDestroyReentryGuaranteesProve/Vertex.lean`: the degenerate vertex and the two criteria for leaving it.
- `PositionLimitsDestroyReentryGuaranteesProve/Scaling.lean`: choice of the assets and of the scaling.
- `PositionLimitsDestroyReentryGuaranteesProve/MinVariance.lean`: the sign of `S` in identity (3) and the portfolio of least
  variance of three assets.
- `PositionLimitsDestroyReentryGuaranteesProve/Reentry.lean`, `PositionLimitsDestroyReentryGuaranteesProve/OpenSet.lean`: re-entry for
  rational and real data, and on an open set.
- `PositionLimitsDestroyReentryGuaranteesProve/Instances.lean`: the two numerical instances.
- `PositionLimitsDestroyReentryGuaranteesProve/Main.lean`: the equivalence.
- `PositionLimitsDestroyReentryGuaranteesProve/Remarks.lean`: `c = 1` when no correlation is positive.
- `PositionLimitsDestroyReentryGuaranteesProve/Verify.lean`, `PositionLimitsDestroyReentryGuaranteesProve/Sanity.lean`: axiom listing
  and tests.
- `sources/`: written statement, written proof, notes on the Lean proof, map of statements to theorems, and prior work.
- `BARRIERS.md`: formalization status.

## Prior Work

- [Monotonicity in Quadratically Regularized Linear Programs](https://doi.org/10.1137/24M1685171). Read the primary PDF at Theorem 3.2 and Lemma 3.3. The affine path argument implies nested diagonal supports, while persistence of every face would also constrain upper bounds.
- [The efficient frontier for bounded assets](https://doi.org/10.1007/s001860000073). Publisher abstract. Budget with lower or upper bounds.
- [On the Parametric Linear Complementarity Problem](https://doi.org/10.1023/A:1022699624785). Publisher abstract. Isotonicity for an orthant complementarity problem.
- [Some Strongly Polynomially Solvable Convex Quadratic Programs with Bounded Variables](https://arxiv.org/abs/2112.03886). Abstract. Algorithms for special box programs.
- [Projection onto the capped simplex](https://arxiv.org/abs/1503.01002). Abstract. Euclidean projection onto the capped simplex.
- [A sufficient condition on monotonic increase of the number of nonzero entry in the optimizer of L1 norm penalized least-square problem](https://arxiv.org/abs/1104.3792). Abstract. Sufficient conditions for monotone LASSO support size.
- [The Critical Line Algorithm and the Constrained LASSO: One Curve, Two Literatures](https://arxiv.org/abs/2609.25704). Abstract. Portfolio and constrained LASSO paths under matched data.
- [The Efficient Frontier from a LASSO Solver](https://arxiv.org/abs/2609.37108). Abstract. Numerical checks of the path correspondence.
- [cvxcla: an operator-based critical line algorithm for the exact mean-variance frontier](https://arxiv.org/abs/2612.22982). Abstract. Critical-line computation for fixed data.
- [An Open-Source Implementation of the Critical-Line Algorithm for Portfolio Optimization](https://doi.org/10.3390/a6010169). Introduction. Budget constraint and two-sided bounds.
- [Portfolio Selection](https://doi.org/10.2307/2975974). Efficient portfolio discussion. Mean and variance as criteria.
- [The Efficient Frontier for Weakly Correlated Assets](https://doi.org/10.1007/s10614-011-9296-5). Publisher abstract. Permanent exits under weak correlations and no short sales.
- [Support monotonicity for quadratically regularized optimal transport](https://arxiv.org/abs/2611.30214). Abstract. Interior support inclusions for transport.
- [A Formally Verified Library of Mathematical Finance in Lean 4](https://arxiv.org/abs/2606.01356). Abstract. A separate library of mathematical finance results.

## Related Formalizations

- *[A Formally Verified Library of Mathematical Finance in Lean 4](https://arxiv.org/abs/2606.01356)*. Lean 4 library by Raphael Coelho. For Markowitz portfolios it derives critical points from the Lagrangian. The abstract and the passages on portfolios that were read do not treat position limits or re-entry. No code is shared.
- *[cvxlean-portfolio](https://github.com/tripp-smith/lean-convex-opt)*. Lean 4 package that models one long-only mean-variance portfolio of four assets and solves it numerically. According to its description it does not treat re-entry. No code is shared.

## Verification

```sh
lake build PositionLimitsDestroyReentryGuaranteesProve PositionLimitsDestroyReentryGuaranteesProve.Sanity Solution
lake env lean PositionLimitsDestroyReentryGuaranteesProve/Verify.lean
```

Companion archive page:
https://mathdiscoveries.org/results/position-limits-leave-only-uncorrelated-assets-safe

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

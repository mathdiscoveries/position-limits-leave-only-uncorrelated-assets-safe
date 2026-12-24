# Prior work

The question: fix `n >= 3`, a rational symmetric positive definite matrix `C` and a rational position limit
`1/(n-1) <= c < 1`. Is it true that no asset ever re-enters, for every positive rational diagonal scaling `D` and
every rational `mu` with pairwise distinct entries, exactly when `C` is diagonal?

The search used arXiv, DataCite, OEIS and free web search, last on 2026-12-23. The keyed Google Scholar and CORE
indexes were not available. It found no statement of this equivalence. Unindexed notes, print-only books and
paywalled sources were not searched.

## Nearest works

- **González-Sanz, Nutz and Riveros Valdevenito, "Monotonicity in Quadratically Regularized Linear Programs"**
  (arXiv:2408.07871, https://www.math.columbia.edu/~mnutz/docs/GNR24.pdf). Theorem 3.2: a polytope `P` is monotone
  (Definition 3.1) if and only if the projection of the origin onto `P` lies in its relative interior and, for each
  nonempty face `F` of `P`, the projection of the origin onto the affine hull of `F` lies in `F`. This tests whether
  every face, once reached, is kept, for all real costs from regularization `0` on. Failure can come from leaving an
  upper face, or from leaving a zero that was never preceded by a positive weight, so the theorem does not give the
  three times positive, zero, positive asked for here. The diagonal half of the present theorem is
  related to it but does not follow directly when `c < 1`, because an asset can leave its position limit also when `C` is
  diagonal, so not every face is kept.
- **Best and Hlouskova, "The efficient frontier for bounded assets" (2000)** (https://doi.org/10.1007/s001860000073). The diagonal half of the present
  theorem is close to it.
- **Danao, "On the Parametric Linear Complementarity Problem"** (https://doi.org/10.1023/A:1022699624785). It gives a
  condition for every complementary map of an orthant problem to be isotone in the parameter. There is no budget
  equality and no upper bound.
- **Pang and Han, "Some Strongly Polynomially Solvable Convex Quadratic Programs with Bounded Variables"** (arXiv:2112.03886). Box
  bounds without a budget equality, and a positive direction with a condition on every principal submatrix.
- **Wang and Lu, "Projection onto the capped simplex"** (arXiv:1503.01002). It projects one point onto the same polytope in the
  Euclidean norm, and says nothing about a path of points.
- **Duan, Soussen, Brie, Idier and Wang, "A sufficient condition on monotonic increase of the number of nonzero entry in the optimizer of L1 norm
  penalized least-square problem"** (arXiv:1104.3792). Diagonal dominance of an inverse Gram matrix makes the lasso
  support grow. The fixed long-only budget makes the one-norm constant here, so it does not apply.
- **Schmelzer and Hastie, "The Critical Line Algorithm and the Constrained LASSO: One Curve, Two Literatures"** (arXiv:2609.25704v3),
  **Schmelzer, "The Efficient Frontier from a LASSO Solver"** (arXiv:2609.37108v2), **Schmelzer, "cvxcla: an operator-based critical line
  algorithm for the exact mean-variance frontier"** (arXiv:2612.22982v2) and **Bailey and López de Prado, "An Open-Source Implementation of the
  Critical-Line Algorithm for Portfolio Optimization"** (https://www.davidhbailey.com/dhbpapers/critical-line.pdf).
  They compute the path of optimal portfolios for given data, the last one with lower and upper bounds on each
  weight. None says for which covariance matrices re-entry is impossible.
- **Markowitz, "Portfolio Selection" (1952)**. The source of the mean-variance model.

The case `c = 1`, in which the limit is redundant, has its own classification. It is outside the range of `c`
treated here.

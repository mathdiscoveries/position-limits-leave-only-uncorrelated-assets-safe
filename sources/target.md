# Exact statement

## Setting

Let n >= 3 be an integer, let C be a rational symmetric positive definite n x n matrix, and let c be a
rational number with

    1/(n-1) <= c < 1.

Let D be a diagonal matrix with positive rational diagonal entries D_1,...,D_n, and let mu in Q^n have
pairwise distinct entries. For real t > 0 let w(t) = w(t; D, mu) be the unique maximizer of

    t mu^T w - (1/2) w^T D C D w

over the polytope P_c = { w in R^n : 0 <= w_i <= c for all i, w_1 + ... + w_n = 1 }.

**Re-entry.** Asset i *re-enters* for (C, c, D, mu) if there are real numbers 0 < t1 < t2 < t3 with
w_i(t1) > 0, w_i(t2) = 0 and w_i(t3) > 0.

**Safety.** The pair (C, c) is *safe* if, for every D and every mu of the stated kind, no asset re-enters.

## Theorem

For every n >= 3, every rational symmetric positive definite n x n matrix C, and every rational c with
1/(n-1) <= c < 1:

> (C, c) is safe if and only if C is a diagonal matrix.

The equivalence is asserted for each c separately, including c = 1/(n-1) and every c < 1 however close to 1.

## Supplements

(a) *Diagonal case.* If C is diagonal, then for every D and every real vector mu (entries not necessarily
distinct) the set { i : w_i(t) > 0 } is non-increasing under inclusion as t > 0 increases.

(b) *Non-diagonal case.* If C is not diagonal, there are an asset i and a nonempty open set U of pairs
(D, mu), with D ranging over real positive diagonal matrices and mu over R^n, such that for every (D, mu) in U
asset i re-enters, and w_i vanishes on a nondegenerate interval of values t lying between two values of t at
which w_i > 0.

(c) The theorem and (a), (b) hold verbatim with "rational" replaced by "real" for C, c, D and mu.

## Two concrete instances (n = 3, c = 3/4)

1. C = [[1,0,0],[0,1,-1/2],[0,-1/2,1]], D = identity, mu = (0, 5, -1):
   w(1/10) = (1/25, 17/25, 7/25), w(1/8) = (0, 3/4, 1/4), w(3/20) = (1/80, 3/4, 19/80).
   Asset 1, which is uncorrelated with the other two, re-enters.
2. C = [[1,1/2,0],[1/2,1,0],[0,0,1]], D = diag(3,1,3), mu = (9/8, 3/4, 9/4):
   w(9/10) = (1/160, 3/4, 39/160), w(1) = (0, 3/4, 1/4), w(11/10) = (1/155, 903/1240, 329/1240).
   Asset 1 re-enters.

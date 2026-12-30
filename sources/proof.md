# Proof

Notation is that of `target.md`. Write Q = DCD (positive definite, Q_ij = D_i D_j C_ij), e_j for the unit
vectors, and g(t) = t mu - Q w(t) for the gradient of the objective at the optimum.

**Idea.** Let w0 be a point of the polytope, and choose a group of assets. Take mu = Q w0 on that group, and
for the other assets take mu_j >= (Q w0)_j if w0_j > 0 and mu_j <= (Q w0)_j if w0_j < c (so mu_j = (Q w0)_j if
0 < w0_j < c). By (X) below, w0 is then the optimizer at t = 1, and the multiplier nu of the budget and *all*
multipliers of the group can be chosen to be zero: g = mu - Q w0 is 0 on the group, and for the other assets
g_j >= 0 if w0_j > 0 and g_j <= 0 if w0_j < c, so nu = 0 is admissible. Without the conditions on the other assets
this can fail. Other choices of nu may be admissible too, for example if w0_j = c on the whole group. But if the
group contains an asset with w0_j > 0 and an asset with w0_j < c, then g = 0 at both forces nu >= 0 >= nu for the
optimality conditions g_j >= nu (w0_j > 0) and g_j <= nu (w0_j < c), so nu and all multipliers of the group must be
zero. Section 2 makes such a choice, with w0_k = c and w0_i = 0 for two assets k, i of the group.
At such a totally degenerate point the path can touch w_i = 0 at the single time t = 1 and be positive on
both sides. A few explicit inequalities in Q are sufficient for that, and these can be met by choosing D as soon as
C has a nonzero off-diagonal entry.

## 0. Preliminaries

**(X) Exchange criterion.** A point w in P_c is the maximizer at t if and only if, with g = t mu - Qw,

    g_p >= g_r   whenever w_p > 0 and w_r < c.

*Necessity:* e_r - e_p is a feasible direction at w, so g.(e_r - e_p) <= 0. *Sufficiency:* the criterion gives
a number nu with g_j >= nu when w_j > 0 and g_j <= nu when w_j < c. For z in P_c every term of
g.(z - w) = sum_j (g_j - nu)(z_j - w_j) is <= 0: if z_j > w_j then w_j < c, and if z_j < w_j then w_j > 0. By
concavity w is a maximizer; it is unique since Q is positive definite.

**(Y) Continuity.** The objective is jointly continuous in (w, t, D, mu), P_c is compact, and the maximizer is
unique; hence w is continuous in (t, D, mu) on t > 0, D > 0. In particular t -> w(t) and g are continuous.

## 1. Diagonal C is safe (and supplement (a))

Let C be diagonal and q_j = Q_jj > 0. At a given t take nu as in (X) and put theta = nu/t. Then
g_j = t mu_j - q_j w_j, and (X) says exactly

    w_j(t) = clip( t (mu_j - theta)/q_j , 0 , c )   for all j,                                   (1)

where clip(x,0,c) = min(max(x,0),c). Suppose t2 < t3, w_i(t2) = 0 and w_i(t3) > 0, with theta2, theta3 as in
(1). Then mu_i <= theta2 and mu_i > theta3, so theta3 < theta2. For every j the number
max(t(mu_j - theta), 0) does not decrease when t increases and theta decreases, so (1) gives
w_j(t3) >= w_j(t2) for all j. Both vectors have sum 1, so they are equal, contradicting
w_i(t3) > 0 = w_i(t2). So an asset that has weight 0 at some t has weight 0 at every larger t: supports are
nested, and no asset re-enters. Distinctness of the mu_j was not used. []

## 2. Set-up for non-diagonal C

From now on C is not diagonal. Let R_ij = C_ij / sqrt(C_ii C_jj) and h_j = D_j sqrt(C_jj), so that
Q_ij = h_i h_j R_ij, R_jj = 1, and |R_ij| < 1 for i != j. The map D -> h is a linear homeomorphism of the
positive orthant. All conditions imposed on D below are strict inequalities between continuous functions of
h (or the non-vanishing of a nonzero polynomial), so once they hold for some real h > 0 they hold for some
rational D > 0.

**Choice of a pair.** Exactly one of the following applies.

* (N) Some off-diagonal entry is negative. Choose b, k with R_bk = -sigma, sigma in (0,1), and let i be
  any third index.
* (Pos) All off-diagonal entries are >= 0 and one is > 0. Choose i, k with R_ik = r > 0 the *largest*
  off-diagonal entry of R, and let b be any third index. Then

      R_ik - R_ib R_bk > 0.                                                                       (2)

  Indeed if R_ib = 0 this is r > 0; if R_ib > 0 then R_ib R_bk < R_ib <= r because R_bk < 1.

In both cases i, k, b are distinct, and **asset i will re-enter**. Let

    q = floor(1/c).

*Case I:* 1/c = q is an integer. Then 2 <= q <= n-1, because 1/(n-1) <= c < 1.
*Case II:* 1/c is not an integer. Then q < 1/c < q+1 and 1/c < n-1, so 1 <= q <= n-2. Put
beta = 1 - qc; then 0 < beta < c.

Among the n-3 indices other than i, k, b choose a set F ("fillers") with |F| = q-2 in Case I and
|F| = q-1 in Case II (possible, since both numbers are between 0 and n-3), and let E be the set of the remaining
indices ("excluded"). Define w0 by

    w0_i = 0,  w0_k = c,  w0_f = c (f in F),  w0_e = 0 (e in E),  w0_b = c in Case I, beta in Case II.

The coordinates sum to qc = 1 in Case I and to qc + beta = 1 in Case II, so w0 is in P_c.

**Choice of mu, given D.** Let m = Q w0 and

    mu_j = m_j for j in {i,k,b},   mu_f = m_f + gamma_f (f in F),   mu_e = m_e - gamma_e (e in E),

with rational gamma > 0. By (X), w(1) = w0: here g(1) = mu - Qw0 is 0 on {i,k,b}, positive on F (where
w0 = c) and negative on E (where w0 = 0). As C and c are rational, mu is rational when D is,
and once mu_i, mu_k, mu_b are pairwise distinct the gammas can be chosen so that all entries of mu are pairwise distinct.

**Claim A.** For all t close enough to 1: if w_i(t) = 0, then w_e(t) = 0 for e in E and w_f(t) = c for f in F.

*Proof.* Use (Y). For e in E and t near 1, g_i(t) - g_e(t) is near gamma_e > 0 and w_i(t) < c; if w_e(t) > 0,
(X) would give g_e >= g_i, a contradiction. So w_e(t) = 0 (with or without w_i(t) = 0). In Case I, if also
w_i(t) = 0, the q coordinates in F and {b,k} are at most c = 1/q and sum to 1, so all equal c. In Case II,
w_b(t) is near beta > 0 and g_f(t) - g_b(t) is near gamma_f > 0; if w_f(t) < c, (X) would give g_b >= g_f, a
contradiction. []

It remains to choose D so that w_i(t) > 0 for all t != 1 near 1. Since w_i(1) = 0, asset i then re-enters
with t2 = 1.

## 3. Case I: 1/c = q is an integer

**Criterion I.** If mu_i - mu_b and mu_i - mu_k are nonzero with opposite signs, then w_i(t) > 0 for all
t != 1 near 1.

*Proof.* Let t != 1 be near 1 with w_i(t) = 0. By Claim A, w(t) = w0, so on {i,k,b} we have
g(t) = t mu - Qw0 = (t-1) mu. As w_b(t) = w_k(t) = c > 0 and w_i(t) = 0 < c, (X) gives
(t-1)(mu_i - mu_b) <= 0 and (t-1)(mu_i - mu_k) <= 0, which is impossible for opposite signs. []

The hypothesis also makes mu_i, mu_b, mu_k pairwise distinct. With w0 inserted,

    q(mu_i - mu_b) = Q_ib + Q_ik - Q_bb - Q_bk + sum_{f in F} (Q_if - Q_bf),
    q(mu_i - mu_k) = Q_ib + Q_ik - Q_bk - Q_kk + sum_{f in F} (Q_if - Q_kf).

The sums over F tend to 0 as h_f -> 0 (f in F) with h_i, h_k, h_b fixed.

* (N): let h_b = 1, h_k = y > 1/sigma. As h_i and all h_f tend to 0, the two quantities tend to
  -1 + sigma y > 0 and sigma y - y^2 = y(sigma - y) < 0 (as y > 1/sigma > 1 > sigma).
* (Pos): let h_k = 1, h_i = x with 0 < x < 1/r. As h_b and all h_f tend to 0, they tend to r x > 0 and
  r x - 1 < 0.

So for suitable small positive values of the remaining h's the signs are strict and opposite, on an open set of
h; pick a rational D there. Case I is done.

## 4. Case II: 1/c is not an integer

Let u = e_i - e_b, v = e_b - e_k, and

    A = mu.u = mu_i - mu_b,   B = mu.v = mu_b - mu_k,
    G = u^T Q v = Q_ib - Q_ik - Q_bb + Q_bk,   V = v^T Q v = Q_bb + Q_kk - 2Q_bk > 0.

**Criterion II.** If either

    (i)  G B/V < A < 0 and B > 0,     or     (ii)  0 < A < G B/V and B < 0,

then w_i(t) > 0 for all t != 1 near 1.

*Proof.* Let t != 1 be near 1 with w_i(t) = 0. By Claim A only the coordinates k and b can differ from
w0, so w(t) = w0 + y v, with y >= 0 because w_k(t) <= c. By (Y), y is small, so 0 < w_b(t) < c and w_k(t) > 0.
Since mu - Qw0 vanishes on {i,k,b}, we have (mu - Qw0).u = (mu - Qw0).v = 0, whence

    g(t).u = (t-1)A - yG,      g(t).v = (t-1)B - yV.

Apply (X). From w_b > 0 and w_i < c: g.u <= 0. From w_k > 0 and w_b < c: g.v <= 0. If y > 0 then also w_k < c
and w_b > 0, so g.v = 0. Hence y = max(0, (t-1)B/V). Now:

* (i), t < 1: y = 0 and g.u = (t-1)A > 0. Contradiction.
* (i), t > 1: y = (t-1)B/V and g.u = (t-1)(A - GB/V) > 0. Contradiction.
* (ii), t > 1: y = 0 and g.u = (t-1)A > 0. Contradiction.
* (ii), t < 1: y = (t-1)B/V and g.u = (t-1)(A - GB/V) > 0. Contradiction. []

**Reduction to three assets.** We have A = A° + sum_{f in F} c(Q_if - Q_bf) and
B = B° + sum_{f in F} c(Q_bf - Q_kf), where

    A° = c(Q_ik - Q_bk) + beta(Q_ib - Q_bb),    B° = c(Q_bk - Q_kk) + beta(Q_bb - Q_bk).

G and V do not involve F, and A -> A°, B -> B° as h_f -> 0 (f in F) with h_i, h_k, h_b fixed. As (i), (ii) are
strict, it suffices to find h_i, h_k, h_b > 0 satisfying (i) or (ii) with A°, B° in place of A, B.

**An identity.**

    A° V - G B° = (c + beta) S,
    S = (Q_bb Q_ik - Q_ib Q_bk) + (Q_ib Q_kk - Q_ik Q_bk) - (Q_bb Q_kk - Q_bk^2).                  (3)

*Proof.* On the three assets w0 = c e_k + beta e_b = (c+beta) e_b - c v. Hence
A° = (c+beta) e_b^T Q u - cG and B° = (c+beta) e_b^T Q v - cV, so
A°V - GB° = (c+beta)[ (e_b^T Q u) V - G (e_b^T Q v) ], and the bracket is

    (Q_ib - Q_bb)(Q_bb + Q_kk - 2Q_bk) - (Q_ib - Q_ik - Q_bb + Q_bk)(Q_bb - Q_bk).

The coefficient of Q_ib is Q_kk - Q_bk, that of Q_ik is Q_bb - Q_bk, and the remaining terms are
-Q_bb^2 - Q_bb Q_kk + 2Q_bb Q_bk + (Q_bb - Q_bk)^2 = -Q_bb Q_kk + Q_bk^2. This is S. []

(S is -det(Q') times the i-th entry of Q'^{-1}(1,1,1)^T, where Q' is the 3 x 3 block of Q on {i,k,b}. Let u be
the portfolio of the three assets with the least variance among all real weights with sum 1, short positions allowed
and no position limit. As Q' is positive definite, u is unique and equals x/d with x = Q'^{-1}(1,1,1)^T and
d = x_i + x_k + x_b = x^T Q' x > 0: for z != 0 with sum 0 we have z^T Q' u = 0 and z^T Q' z > 0. So
S = -det(Q') d u_i with det(Q') d > 0. The sign of S is the opposite of the sign of asset i's weight u_i, and S = 0
exactly when u_i = 0. This does not depend on c.)

**Consequence.** With A°, B° in place of A, B:

* if G < 0, A° < 0 and S > 0, then (i) holds;
* if G < 0, A° > 0 and S < 0, then (ii) holds.

In the first case GB° < A°V < 0, so B° > 0 and GB°/V < A° < 0. In the second GB° > A°V > 0, so B° < 0 and
0 < A° < GB°/V.

**(N).** R_bk = -sigma < 0. Put h_b = 1, h_k = y with y > beta/(c sigma), and let h_i -> 0. The limits are

    G -> -1 - sigma y < 0,   A° -> c sigma y - beta > 0,   S -> -y^2 (1 - sigma^2) < 0.

So for small h_i > 0 the second consequence applies.

**(Pos).** Put h_b = 1, h_i = x with 0 < x < 1, and h_k = eps -> 0. Write p = R_ib in [0,1), s = R_bk in [0,1). Then

    G -> xp - 1 < 0,   A° -> beta(xp - 1) < 0,
    S = eps x (r - ps) + eps^2 ( xp - xrs - 1 + s^2 ).

By (2), r - ps > 0, so S > 0 for all small eps > 0, and the first consequence applies.

**Distinctness.** (i) or (ii) gives A != 0 and B != 0, so mu_i != mu_b and mu_b != mu_k. Next,
mu_i - mu_k = w0^T Q (e_i - e_k) is a polynomial in D_1,...,D_n in which D_k^2 has coefficient -c C_kk != 0. It
is therefore a nonzero polynomial, and its zero set has empty interior. So the open set of D found above contains
a rational D with mu_i != mu_k as well. This finishes Case II.

## 5. Conclusion

If C is not diagonal, Sections 2-4 give a rational D > 0 and a rational mu with pairwise distinct entries for
which w_i(1) = 0 and w_i(t) > 0 for all t != 1 near 1. So asset i re-enters and (C,c) is not safe. With
Section 1, (C,c) is safe if and only if C is diagonal, for every n >= 3 and every c with 1/(n-1) <= c < 1. **QED**

## 6. Supplements (b) and (c)

**(b).** Take (D, mu) and i from Section 5 and t1 < 1 < t3 with w_i(t1), w_i(t3) > 0. For eta > 0 let
mu^eta = mu - eta e_i. By (Y), for small eta the weight of asset i is still positive at t1 and t3, and this
persists for all (D', mu') near (D, mu^eta). At t = 1 the optimizer for (D, mu^eta) is still w0, by (X), since only
g_i has changed, from 0 to -eta, and w0_i = 0.

We show that w_i = 0 for all (t', D', mu') near (1, D, mu^eta). Otherwise there is a sequence of such triples
converging to (1, D, mu^eta) with w_i > 0, and by (Y) their optimizers converge to w0. In Case II, w_b < c
eventually, so (X) gives g_i >= g_b; but g_b - g_i -> eta > 0, a contradiction. In Case I, w_i > 0 forces
the q coordinates in F and {b,k} to have sum < 1 = qc, so one of them, say j (the same j after passing to a
subsequence), is < c; (X) gives g_i >= g_j, but g_j - g_i tends to eta or to gamma_j + eta, both positive, a
contradiction. So for (D', mu') in a neighbourhood U of (D, mu^eta), w_i vanishes for all t in a fixed interval
around 1 and is positive at t1 and t3. []

**(c).** Now let C, c, D and mu be real. Section 0, Section 1 and the proofs of Claim A and of Criteria I and II
do not use rationality, so the diagonal direction and (a) hold as they stand. In the construction for non-diagonal C
rationality was used twice: to pick a rational D in a nonempty open set, and to conclude from rational C, c, D and
gamma that mu is rational. The second conclusion can fail for irrational C or c, because mu_j = (Q w0)_j is
prescribed for j in {i,k,b}: for the matrix C of instance 1, D = I and c = sqrt(1/2), condition (ii) holds and
mu = (0, 3c/2 - 1/2, 1 - 3c/2). For real data neither use is needed. The choice of i, k, b, F, E and w0, the
strict inequalities in Sections 3 and 4 and their limits hold for real C and c, so the hypothesis of Criterion I or
of Criterion II holds for all D in a nonempty open set of real positive diagonal matrices. In Case I this makes mu_i,
mu_k, mu_b pairwise distinct. In Case II it gives mu_i != mu_b and mu_b != mu_k, and mu_i - mu_k is a nonzero
polynomial in D_1,...,D_n, now with real coefficients, so some real D in the open set also has mu_i != mu_k. Fix
such a D, put mu = Q w0 on {i,k,b} and mu_f = m_f + gamma_f, mu_e = m_e - gamma_e on F and E, with real gamma > 0
chosen one after the other so that all entries of mu are pairwise distinct; each choice has to avoid only finitely
many values. Then w(1) = w0 by (X), and Claim A with Criterion I or II gives w_i(1) = 0 and w_i(t) > 0 for all
t != 1 near 1. So asset i re-enters for a real D > 0 and a real mu with pairwise distinct entries, which proves the
theorem for real data. The proof of (b) starts from this pair (D, mu) and uses only (X), (Y) and strict
inequalities, so it applies unchanged. []

## 7. Remarks

1. *Range of c.* If 1/n <= c < 1/(n-1), then w_i = 0 would force the total to be at most (n-1)c < 1, so all
   weights are positive and every C is safe. For c < 1/n there is no feasible portfolio. Thus 1/(n-1) is exactly
   where the diagonal criterion starts.
2. *Behaviour at c = 1.* The proof uses w0_b = beta = 1 - qc > 0 in Case II, which fails at c = 1. No statement
   about c = 1 is proved here. The covariance matrix of instance 1 in `target.md` has nonpositive off-diagonal
   entries, so by the classification quoted in the problem for c = 1 it is safe without a limit, whereas by the
   theorem it is unsafe for every c in [1/2, 1).
3. *Instance 1 by hand.* D = I, c = 3/4, w0 = (0, 3/4, 1/4) with i = 1, k = 2, b = 3:
   Qw0 = (0, 5/8, -1/8), so mu = 8 Qw0 = (0, 5, -1) reaches w0 at t = 1/8. Here G = -3/2, V = 3, S = -3/4 and,
   for mu = Qw0, A = 1/8, B = -3/4, GB/V = 3/8, so (ii) holds.

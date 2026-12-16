# V84 — joint support-group order statistics and weighted Hall reduction

Status: partial mathematical progress, NOT a global cutoff 998. Builds on V67 joint parallel-group budget, V77–V83 weighted minimality and V82–V83 receiver sampling. Confirmed V83C audit [49910978977](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49910978977) succeeded with 192 declarations. New V84 CI is separate. No priority claim or submission.

## 1. Common rank-q budget

Fix r>=998 and R=r-1. Let G be a normalized weighted minimal core, h<r, private cliques C_i of size n_i=r-b_i, b_i>=1, and B=sum b_i=D-1<=R. Every nonprivate vertex has at least two pivot supports. The weighted excess E=sum (support cardinality minus 1) is <=r. Use the actual original foreign colours restricted to any induced subset, all with independence <=r.

Fix a label set T of size q>=2 and any subset Z of k nonprivate vertices whose support is EXACTLY T. Write B_T=sum_(i in T)b_i, e for the actual number of G-edges between distinct private cliques indexed by T, and m for the unordered missing pairs in Z. Write x_(v,i) for the missed count of v in C_i, M=sum_(v in Z,i in T)x_(v,i), and
    K=sum_(i<j in T)[R+(b_i-1)(b_j-1)].
By the pair quota, e<=K. Notice e is one common count for the whole group.

On X=(union_(i in T)C_i) union Z, the original exact integer Turan lower bound on each foreign colour's edge count is at least
    r*binom(q,2)-(q-1)*(B_T-k).
Indeed the size is qr-B_T+k, between (q-1)r and (q+1)r. Below qr this is the exact balanced-clique expression; above qr the slope is q rather than q-1, so the displayed expression is a lower bound. Multiply by R for the disjoint foreign colours. The number of G-missing edges between private cliques is
    r*r*binom(q,2)-r*(q-1)*B_T+sum_(i<j)b_i*b_j-e.
Add M+m and compare. Rearrangement gives
    (q-1)*R*k-M <= K-e+m.                             (84.1)
For q=2 this is the earlier V67 quota; for higher q this uses the exact multi-colour Turan bound rather than just the linear rank-one quota.

For any v in Z, its missed set in X excluding itself has independence at most q-1: otherwise add v and the pivots outside T to obtain an independent set of h+1. For q=2 that missed set is a clique of size <=R. For q>=3, the continuous Turan comparison on a set of order N and independence <=q-1, with r-1 foreign colours of independence <=r, gives
    N*(r-q+1)<=(q-1)*r*R.
Thus put L=R for q=2 and L=floor((q-1)*r*R/(r-q+1)) for q>=3. Let ell=L-(q-1)*R>=0. Every v misses at most L vertices in X including its private missed lists and nonneighbours in Z. Therefore
    Delta=L*k-M-2*m>=0.
Substitute in (84.1):
    e+m+Delta<=K+ell*k=:H.                            (84.2)
The complement on Z is K_(q+1)-free, because support capacity is q. Its edge count m is bounded by the exact balanced Turan number M_q(k)=ex(k,K_(q+1)). Therefore
    m<=min(M_q(k),H-e).
For q=2 these are the original joint budget and Mantel bound, with ell=0. The whole derivation is independent of ownership and works for any selected subset Z of the identical-support group.

## 2. Bound the kth largest minimum-miss cost

Suppose k vertices of an exact support group all have minimum supported missed count >=z>0. Apply section 1 to those k vertices. For each v, choose one independent uniform representative from each of its missed lists in the q private cliques. If no pair is adjacent in G, these q representatives and v, plus untouched pivots, exceed the independent-set cap. Hence the union bound gives
    1<=sum_(i<j in T)e_G(M_(v,i),M_(v,j))/(x_(v,i)*x_(v,j)).
In particular some pair has x_(v,i)*x_(v,j)<=e, since the total of the numerators is at most e (the same actual private cross-edge budget). Thus e>=z*z. Since x,y>=z and (x-z)*(y-z)>=0, that pair satisfies
    z*(x+y)<=z*z+e.
Each of the q-2 remaining missed lists has size <=R. Summing over the k vertices yields
    z*M<=k*((q-2)*R*z+z*z+e).
Multiplying (84.1) by z and eliminating M gives
    z*k*(R-z)<=z*K+z*m+(k-z)*e.
Together with (84.2):
    z*k*(R-z)<=z*K+z*min(M_q(k),H-e)+(k-z)*e.         (84.3)
This is a necessary condition on every such subset of size k. For q=2 it reduces to the displayed V84 inequality with H=K and M_2(k)=floor(k*k/4).

The right side is a continuous piecewise-affine function of e on [z*z,K]. Its sole possible kink is H-M_q(k). Its maximum is attained at one of
    z*z, K, min(K,max(z*z,H-M_q(k))).
Checking these three integer values suffices. For each k, take the largest integer z not excluded by (84.3) and the earlier V82 per-vertex bound X_T. This bounds the kth largest minimum-miss cost within the whole group. If no positive z is possible, use 0. Enforce monotonicity of the bounds by replacing each with the minimum of it and its predecessors, which is safe for order statistics. No binary-search monotonicity hypothesis is needed; the checker scans all candidates z in decreasing order.

An analytic consequence, useful even without numerical enumeration: if k>=2z, then
    z*k*(R-z)<=z*K+z*(K+ell*k-e)+(k-z)*e
               <=k*K+z*ell*k,
so
    z*(R-ell-z)<=K.                                  (84.4)
For q=2, if z*(R-z)>K, strictly fewer than 2z members of any identical-support group can have minimum miss >=z. This is a whole-family restriction, not a heuristic about typical costs.

## 3. Use the order statistics in the receiver certificate

For each support group T of size n, write X_(T,k) for the new nonincreasing upper bounds. For any k selected vertices of this group, their sum of assigned minimum-miss costs is <=sum_(l<=k) X_(T,l). The complement within the group is K_(q+1)-free, so the number of forced G-edges among k selected grows by floor((k-1)/q) when increasing to k. The earlier V82 owner-cap proof therefore remains valid with group marginals
    X_(T,k)-floor((k-1)/q)
instead of the constant X_T-floor((k-1)/q). They are nonincreasing within each group. Sorting all candidate marginal values in row i yields a safe upper bound on the total misses minus forced within-group G-edges for every possible owner count. This gives a new upper bound U_i by the same hereditary quota test.

For an incoming class i->j, merge the order-statistic lists of all exact groups T containing both labels. If q' eligible vertices are owned at i, then their summed assigned misses is at most the sum of the first q' values in the merged sorted list. The total routed missing pairs touching these eligible owners is bounded by this sum plus
    q'*(U_i-q')+binom(q',2).
If every such eligible group is an exact double, replace binom(q',2) by floor(q'*q'/4). This counts every missing pair at most once. Maximize over all integer q' between 0 and min(U_i,a_ij). The per-endpoint denominator beta_ij=U_i+max X_T remains valid, even if an individual vertex attains its old maximum cost. Use the new group cap divided by beta_ij and the V83 shared occupancy Z_j+o_j<=a_j in the exact prefix envelope. A passing certificate excludes every realization of the tested support multiset, regardless of actual costs or owner orientation.

## 4. Weighted block capacity and Hall allocation

For any label subset J define X_J to consist of every vertex whose nonempty support is entirely contained in J. It contains the private cliques on J and all nonprivate vertices with support subset J. Every independent set of X_J has size <=|J| by V65 support exchange; the pivots in J are an independent set of size |J|. Weighted support excess on X_J is at most E<=r, since retaining J-pivots does not change supports of these vertices.

If J is nonempty and proper and |X_J|>=r*|J|+1, trim X_J to exactly that many vertices retaining all J-pivots. Independence is still |J|, weighted excess is <=r, and all original colour bounds, hereditary quotas and no-r-clique condition are inherited by the induced subset. This would give a smaller weighted core, contradicting minimum rank. Thus every proper J satisfies
    D_J<=B_J
where D_J counts nonprivate vertices supported entirely within J and B_J=sum_(i in J)b_i. The empty J also satisfies this (all supports nonempty). Equality on some proper block is not excluded by this argument.

Because D=B+1, Hall's slot theorem gives an assignment of EVERY nonprivate vertex to a supported label with at most b_i slots at each label except ANY prescribed label i0, which gets b_(i0)+1 slots. Indeed for a proper J the original capacity already suffices; for the full set the one extra slot balances the count. The injection into D total slots is bijective, so each row is saturated to the specified count. This does not imply a cheap assignment: the minimum-miss orientation used in V82–V84 need not coincide with a saturated orientation. Confusing the two would invalidate the proof.

The Lean weightedBlockTrim constructs the actual induced-size subset and weighted mass bound; prescribedSurplus proves the abstract Hall conclusion with the proper subset capacity as premise. No assumption of exact support-two is used. It is an integration of the earlier V58/V66 approach with the weighted class, not a claim of a new universal selector.

## 5. Diagnostics and the terminal obstruction

At r=998, h=40, D=E=998, b=(250,200,100,three 13s,34 12s), use the exact V82 heavy support multigraph. In the top three pair groups the cardinalities and old per-vertex maximum, new last order statistic, and sum of all order-statistic upper bounds are:
    {0,1}: 121,223,53,12969
    {0,2}:  93,158,26,4822
    {1,2}:  81,141,21,3448.
The V83 owner caps 341,274,124 fall to 317,245,112. The owner-sensitive certificate still fails for labels 0 and 1, but their numbers of failing tested owner counts decrease from 224,167 to 122,93. Worst exact scaled margins are -1087756/13 and -2477006/27. The third label passes.

An exploratory linear relaxation couples orientation counts n_ij+n_ji=m_ij, routed-pair capacities, the owner caps, and reserve identity S_i=M_i+R*(b_i-o_i). It uses the weaker V83 linear payment lower bound S_i>=(R-1+b_i-P_i-2a_i)*sum_j(c_ji/beta_ji). The numerical LP was feasible. This is a diagnostic only, not a certified graph realization or an exact infeasibility result. It indicates that the relaxed shared capacity and new quantile costs alone have not established the universal contradiction. No claim is made that the profile survives every earlier graph-level theorem.

Remaining mathematical issue: prove a universal graph implication for support profiles failing the joint group receiver certificate, including high ranks, medium budgets and higher support sizes. The exact identities couple costs within a group but do not yet couple all cross-group edges and all actual owner choices tightly enough. The V83 roadmap's V84 and V85 acceptance gates are still open. No unconditional cutoff 998, fully integrated original-statement Lean theorem, independent Comparator certificate or record announcement.

## 6. Verification

The new V84 checker group_quantiles.py uses exact integers and fractions and checks the old dispersed profile, the concentrated residual, and an example with triple supports. JointGroup.lean verifies scalar consequences of the explicit graph quota, the order-statistic inequality, the large-group condition and finite kink maximum. WeightedHall.lean verifies the weighted subset construction and abstract Hall allocation. The graph-to-quota/Turan and union-bound derivations are written, not fully integrated Lean graph theorems. The new CI must pass before claiming all 203 declarations are verified. The V83 success remains the previously confirmed full audit.

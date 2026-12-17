# V98 — individual route denominators and global shortfall

**Status: partial mathematical progress, NOT a global cutoff 998.** V97 [run 50098486675](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/50098486675) at 055dc1287b69585c7990613637c135267ec9adce passed 319 declarations and the exact mixed-payment replay. V98 supplies a new sufficient certificate for exact-double support multisets, and eliminates the particular modified V85 rank-40 diagnostic that previously survived the receiver tests through V97. It does NOT prove that every multiset with these deficits is excluded, nor that all weighted cores have exact-double supports. No novelty or priority claim.

## 1. Setting

Use the actual weighted minimal core class of V77–V97: r>=998, R=r-1, h independent pivots, hr+1 vertices, private G-cliques C_i of size r-b_i, b_i>=1, no r-clique, all actual original colour independence bounds <=r. Every independent set supported within a label set J has size <=|J| by padding with untouched pivots. The hereditary missing-pair quota is m(X)>=R(|X|-r). There are D=1+sum b_i nonprivate vertices. For sections 2–6 only, assume every nonprivate vertex has exactly two supports (E=D). Let n_ij count the exact double group with labels {i,j}, a_i=sum_j n_ij, and assign each nonprivate vertex to a supported row minimizing its private missed count, ties arbitrarily. Owner sets are disjoint. Let o_i count owners, A_i=C_i union its owners, and m_i=m(A_i). Define S_i=m_i-R(o_i-b_i)>=0. Then
    sum_i S_i=sum_i m_i-R.
Every missing pair in A_i touches an owner; it is routed once to an alternate label below.

## 2. Route by the exact alternate union

Let K_jk=R+(b_j-1)(b_k-1), the private cross G-edge upper bound. Let P_j=ceil(sqrt(R+(b_j-1)^2)). The square-product identity of V94 gives P_j P_k>=K_jk.

For a missing pair in A_i, each endpoint has support i plus at most one alternate label. If the alternate union consists only of j, every vertex of C_j has a G-neighbour in the pair: otherwise an independent triple on only i,j contradicts support capacity. Route this pair to j with threshold p=0, called strong. This includes all private-to-owner missing pairs and missing pairs between owners in the same exact group.

Otherwise the alternate union is {j,k}, and both endpoints are owners in distinct exact groups. Their common missed lists in C_j,C_k have sizes x,y. All pairs between those lists are G-edges, since a nonadjacent transversal together with the original pair would be four independent vertices supported on three labels. Thus xy<=K_jk. Choose the preferred alternate by increasing lexicographic order (b_j,j), so a smaller-deficit receiver is preferred. If its common missed count is at most P_preferred, route there with that threshold. Otherwise route to the other alternate, with threshold
    p=min(P_other, floor(K_jk/(P_preferred+1))).
The product bound and integrality prove this threshold, including empty lists. These two-alternate pairs are called weak. For every routed pair, strong or weak, its endpoints' combined G-contact into the receiver C_j is at least r-b_j-p.

The threshold p of a weak pair routed to j depends on the other alternate k. In particular a pair routed to a heavy receiver instead of a light one can have much smaller p than P_j. There is no assumption that the actual common missed counts are known in the numerical checker.

## 3. Individual denominators and conditional owner caps

Let X_(ij,k) be the nonincreasing upper bounds on the kth largest minimum private miss in the full exact group {i,j}, from V84. The actual kth largest among any selected q owners of this group is also at most X_(ij,k). For any row i, the V84 upper bound on total missing pairs for o selected owners is the sum of the o largest marginals
    X_(ij,k)-floor((k-1)/2)
over its incident groups plus binom(o,2). The correction counts forced within-group G-edges: the complement of an exact-double group is triangle-free, so among q selected owners at least binom(q,2)-floor(q^2/4) pairs are G-edges. The quota m_i>=R(o-b_i) yields the usual cap U_i, taking the maximum feasible integer o, without assuming monotonicity.

Fix receiver j and test each possible actual count o=o_j in [0,U_j]. For sender i and actual number q of eligible owners of {i,j} at i, we have
    max(0,n_ij-o)<=q<=min(n_ij,a_j-o).
Indeed the other n_ij-q vertices of this exact group must be owned at j. Moreover every eligible owner supports j and is not owned at j, so all senders' actual eligible owners are disjoint and their total count is a_j-o. If q=0 there are no pairs routed from i to j.

For each q>=1 compute a conditional cap U_i(q) on the sender count: for the exact group {i,j} take the sum of its first q corrected marginals; for n other owners take the n largest corrected marginals over the remaining groups. Add binom(q+n,2). Test the quota R(q+n-b_i)<=this upper bound, and take the largest q+n that passes (or zero if none). This is a valid cap on the actual owner count at i when q is fixed. It is not a claim that the passing counts can be realized.

Consider all positive q in the displayed allowable range with U_i(q)>=q. If none, the sender contributes no pairs. Let U*=max_q U_i(q), qmax=max q. Within the actual q eligible owners, order v_1,...,v_q by decreasing actual minimum miss (tie arbitrarily). Define its individual denominator
    beta_k=U*+X_(ij,k)>0.
This is nonincreasing in k. For a routed pair having only one eligible endpoint v_k, give it weight 1/beta_k and charge it to v_k. If both endpoints are eligible, choose the smaller position index k, equivalently a larger denominator (ties resolved by index); give the pair weight 1/beta_k and charge it there. This uses a single weight for each pair.

For every endpoint x in the sender, let p_x be the sum of weights of all pairs incident to it that are routed to receiver j. Then 0<=p_x<=1:
* If x=v_k is eligible, each incident pair has weight <=1/beta_k. Its missing-pair incidence in its sender is at most its assigned private miss +o_i-1<=X_(ij,k)+U*. Thus its total probability is <=1.
* If x is a private endpoint or an ineligible owner, every such incident pair has an eligible owner as the other endpoint. There are at most q<=o_i<=U* such partners and each weight is <=1/U*.

Sender rows are disjoint, and none contains vertices of A_j. Summing p_x gives twice the total incoming pair mass Z. Charging the weight of each pair to an eligible endpoint whose total charge is at most p_x<=1 proves
    Z<=a_j-o.
This is the actual shared occupancy bound even with distinct denominators.

## 4. Per-position effective-cost capacities

Each pair of weight w with charged endpoint v_k and contact threshold p has effective cost (beta_k+p)*w. For each position k<=qmax, let
    W_k=max_{allowed q>=k}(U_i(q)-q),
    H_k=X_(ij,k)+qmax-k,
    N_k=min(beta_k,W_k+H_k).
These are nonnegative integers. They bound the numbers of weak, strong and all charged pairs respectively at v_k. Indeed:
* A weak pair has its other owner in a group {i,l} with l different from i,j. There are at most U_i(q)-q such owners in total, and at most n_il in a specified group. Thus weak counts have total cap W_k and each category l has cap n_il.
* A strong pair touches either a private vertex missed by v_k (at most X_(ij,k) possibilities), or another eligible owner of larger position index (at most q-k). Both have threshold zero. This uses the charge-to-larger-denominator rule.
* All charged pairs have total weight <=1, hence total count <=beta_k. The two count bounds also imply <=W_k+H_k.

For a given charged mass at this position, an upper bound on effective cost is obtained by filling weak categories in descending order of p, with caps n_il/beta_k and total weak cap W_k/beta_k, followed by strong mass at slope beta_k. Stop the combined capacity at N_k/beta_k. This is the linear fractional-knapsack upper envelope: the highest-slope categories are filled first. Even if the actual strong capacity is smaller than the remaining segment capacity, enlarging it is safe. Since p>=0, the resulting slopes are nonincreasing. Truncating the weak segments in descending order at their total cap does not underestimate the maximum for ANY smaller charged mass. In particular this is a pointwise upper envelope, not merely a bound on the cost at full capacity.

Include the segments of all k<=qmax even if actual q is smaller, and all senders i!=j. The actual cost at every total mass Z is bounded by the greedy allocation to the merged segments sorted by slope, truncated at shared occupancy a_j-o. Each capacity n/beta_k may be independently rounded UP to ceil(10000*n/beta_k)/10000; this enlarges the relaxation and preserves the bound. There are no floating-point comparisons. The checker uses integer units of 1/10000 in both mass and effective cost. The rounded caps need not themselves be realizable.

## 5. Sample once and use the global deficit

Independently include exterior x with probability p_x from section 3. By linearity, expected size is 2Z, and expected contacts into C_j are at least
    (r-b_j)*Z-sum_(incoming pairs) p*w,
where in this last sum p denotes that pair's routing threshold (not an endpoint probability). Weighted Turan (V86) bounds expected G-missing pairs inside the sample by 2*(1-1/h)*Z^2. The inherited quota on A_j union the sample therefore implies
    S_j >= (R-1+b_j-2o)*Z - 2*(1-1/h)*Z^2 - sum p*w.
Incoming pair count M_j equals sum beta_k*w. Subtracting gives
    S_j-M_j >= (R-1+b_j-2o)*Z - 2*(1-1/h)*Z^2 - sum (beta_k+p)*w.
The effective-cost envelope from section 4 bounds the last sum above. The first two terms form a concave quadratic. On each segment of the merged greedy linear envelope, its difference from the effective cost is concave, so its minimum is attained at an endpoint. Zero mass has margin zero. Thus check every nonzero prefix, including a partial final prefix if truncated by a_j-o. This certifies a lower bound for all real masses, all actual eligible counts and all actual assigned costs in the graph.

For every j let L_j>=0 be minus the minimum of zero and these checked margins over every possible o in [0,U_j]. Then for the actual graph S_j>=M_j-L_j. The old certificate demanded L_j=0 for every receiver; **that is stronger than needed**. Every missing pair was routed exactly once, so sum M_j=sum m_j. Summing the inequalities and using sum S_j=sum m_j-R gives
    R<=sum_j L_j.
Consequently any certified strict bound sum L_j<R excludes the entire support multiset, even if some individual receivers cannot pay every incoming pair. There is no duplicated reserve, no independent use of the same sample, and no assumption on orientation realizing the relaxed maxima. The individual denominators, conditional caps, strong/weak routes and the global R allowance all contribute to this result.

## 6. Exact elimination of the modified V85 diagnostic

Use precisely prior.residual() in v86/weighted_receiver.py, the modified V85 support multigraph: r=998, h=40, D=E=998, b=(250,200,100,three 13s,34 12s), every light label sends its last outgoing double to label 0. First three incidences 377,303,229; owner caps 317,245,112. The largest three group counts are n_01=121,n_02=93,n_12=81. This is the previously surviving diagnostic, not a purported graph realization.

The independent local exact integer-grid replay of individual_cover.py's algorithm gave:
    checked nonzero prefixes: 3,331,619
    j=0: 51 failing owner counts, L_0=13806412239/20000000
    j=1: 16 failing owner counts, L_1=187057829679/2000000000
    all other 38 receivers: L_j=0.
Hence
    sum L_j=1567699053579/2000000000=783.8495267895
       < R=997,
    margin=426300946421/2000000000=213.1504732105.
This is an exact sufficient contradiction for every actual graph realizing THIS support multiset in the written class. It is not a floating-point tolerance result; all prefix costs and quadratic comparisons are integers after outward rounding, and the final bound is a rational. The checker reproduces the precise counts and margins. The V86/V97 diagnostic is no longer an example of a multiset surviving the integrated certificates. This does not imply a universal certificate for all multiset profiles, even for the same deficits or rank.

## 7. Additional joint block inequality (not needed for the diagnostic)

There is also a direct way to combine the costs of two heavy owner rows without separate sampling. For labels i,j, let d_i=o_i-b_i, d_j=o_j-b_j (signed), c the actual cross G-edge count between A_i,A_j. The exact integer Turan tangent on their union, with slope two, gives
    S_i+S_j >= c-r-d_i-d_j-d_i*d_j.
For an exact double supported on i,j, let x be its assigned minimum miss, y its alternate miss, n the alternate private clique size, and e=e_G(C_i,C_j). Then x<=y<=n and xy<=e (the missed rectangle is a G-complete bipartite graph). Since (n-x)(n-y)>=0,
    x <= e/n+(n-y).
Sum over the full group of n_ij vertices, all owned within these two rows. Their contacts n-y to their alternate private cliques are distinct cross G-edges, disjoint from the e private cross edges. Therefore
    c >= sum_v x_v + e*(1-sum_v 1/n_v).
If n_ij<=min(|C_i|,|C_j|), the coefficient is nonnegative, and e>=max_v x_v^2. This gives a joint bound on the two-row surplus in terms of actual assigned costs, not two independent receiver estimates. It is valid also when higher supports occur elsewhere provided the assignment still minimizes private misses. It is not used in section 6's exact exclusion, and no proof yet makes it a universal contradiction.

## 8. Formalization and remaining gate

IndividualRouting.lean checks six scalar components, including the alternate-product implication, endpoint bound, global shortfall contradiction, joint cross-credit/tangent identities, and exact final diagnostic margin. The finite routing, graph sampling, conditional quantile caps and greedy interval argument above are written mathematics, not all connected in Lean to the original colouring. V98 expected combined audit count is 325. Observe its success before claiming it.

The theorem of V97 excludes ranks 1..17; rank 18 and all other residual ranks/budgets still require complete coverage. V98 is restricted to exact doubles, except the separate joint two-row inequality, and does not provide an exhaustive enumeration of support multisets. In particular arbitrary higher supports, other heavy profiles, and global coverage for every r>=998 remain open. No unconditional terminal original-statement Lean theorem exists; independent Comparator and any announcement of cutoff 998 remain blocked. No record submission is made.

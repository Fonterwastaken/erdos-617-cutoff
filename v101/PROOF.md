# V101 — two-endpoint occupancy and mixed concave hull close rank 19

**Status: partial mathematical progress, NOT a proof of cutoff 998.** V100 run [50125924899](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/50125924899) at 093e92a17562ed6ab13a58b50acf001a974c15e7 passed 340 declarations and its exact rank-19 partial coverage. V101 closes rank 19 in the written weighted minimal-core class, uniformly for r>=998. The new graph argument is written below, with exact rational arithmetic certificates and scalar Lean interfaces. It is not an end-to-end Lean proof. No novelty or priority claim.

## 1. Setting and previous reductions

Retain the actual weighted minimal core of V77–V100. The selected-colour graph has alpha=h, hr+1 vertices, no r-clique, and private cliques C_i of size r-b_i, b_i>=1. All actual foreign-colour independence caps <=r and hereditary missing-pair quotas hold. There are D nonprivate vertices W, sum b_i=D-1, weighted support excess E=sum_(v in W)(|supp(v)|-1)<=r, and F=E-D. Every independent set supported entirely within J has size <=|J| by padding with untouched pivots. Assign each nonprivate vertex to a supported row minimizing its private missed count. A_i is the enlarged row, o_i its owner count, m_i its number of missing pairs. Put S_i=m_i-(r-1)(o_i-b_i)>=0, so sum_i S_i=sum_i m_i-(r-1).

All subsequent calculations refer to this actual graph and assignment, not a purported graph realization of numerical profiles. Let R=r-1, e=1/R<=epsilon=1/997, and k=1-1/h.

At h=19, V100 proves D/r<.351, D/R>.212, and the degree budget
    J19=C0'+(r-r/1500-D/4)F-D^2/2<=0,
    C0'=rD+D+2r-306r+1-76.
Consequently, for each band D/R in [l,c], V100.global_cover supplies a safe upper bound F/R<f and r<=rmax(l). Its exact positive quadratic tail and monotonicity argument is retained unchanged; these are not estimates from r=998 alone. Since .351*998/997<.3514, the remaining budgets all lie in [.212,.3514].

## 2. One pair weight and two simultaneous incidence bounds

Every missing pair in an enlarged row A_i has at least one owner as an endpoint. As in V100, for each vertex x in A_i let m_x be its assigned private missed count if it is an owner, and zero otherwise. Use a single pair weight
    w_xy = 1/(o_i+max(m_x,m_y))
for each missing pair xy, independently of the alternate receiver to which it is routed. The denominator is positive because an owner is present. Every vertex x in A_i has at most o_i+m_x missing-pair incidences in that row. Every incident pair denominator is at least this bound. Hence the sum of all incident pair weights at x is <=1 (if the bound is zero, there are no pairs).

Route each missing pair once to an alternate receiver, as specified in section 3 below. For receiver j let p_xj be the sum of weights of pairs incident to exterior x routed to j. Thus sum_j p_xj<=1 for every vertex, and 0<=p_xj<=1. Let Z1_j count incoming weighted mass of private-owner pairs (one owner endpoint) and Z2_j that of owner-owner pairs (two owner endpoints), and Z_j=Z1_j+Z2_j. Because all owner endpoints are outside A_j, exact double-counting of their incidences gives
    Z1_j+2Z2_j = sum_(x nonprivate outside A_j) p_xj <= D-o_j.       (101.1)
Summing across receivers yields the stronger global bound
    sum_j (Z1_j+2Z2_j)<=D.
This uses actual endpoints, not just eligible endpoints that support j. It therefore holds also for owner-owner pairs where one endpoint does not support j.

For each pair define q_xy=(|supp(x)|-2)_++(|supp(y)|-2)_+, and Q_j=sum_(incoming pairs) q_xy*w_xy. Summing by endpoints gives
    sum_j Q_j<=F.                                                   (101.2)
The two bounds use the SAME weights. All sums are nonnegative. Normalize
    z=Z_j/R, o=o_j/R, b=b_j/R, Q=Q_j/R,
    x=Z2_j/Z_j when Z_j>0.
Then 0<=x<=1, Q<=f, and (101.1) implies o+(1+x)z<=c. At z=0 the incoming cost is zero, so S_j>=0 suffices.

## 3. Distinct private-owner and owner-owner thresholds

Use the verified V99/V100 nondecreasing support-size thresholds X_s for minimum assigned miss and P_m for common missed lists among m alternate labels. They are justified by the exact rounded finite-transversal recurrence or the union bound. Write X_2=Xd=c/2+2epsilon, P_1=0. For every receiver j choose delta>=0 with epsilon<=2b*delta+delta^2, so the ordinary two-alternate product routing of V99 uses threshold b+delta.

A private-owner ordinary pair contains one exact double owner supported by i,j and a private vertex in C_i. Its only alternate is j; the common missed list in C_j is empty by the independent-set support capacity. Moreover the shifted product bound gives its actual assigned miss <=R*Xd_j, where
    Xd_j=sqrt(b(c-b))+2epsilon
or any rational upper bound on this expression not exceeding Xd. This receiver-specific improvement is VALID for this pair type with the V100 denominator, because the private endpoint has m_x=0. For ordinary owner-owner pairs the corresponding universal assigned-miss bound is Xd, and the routing threshold is at most b+delta, including the same-alternate case with zero threshold. Do not apply Xd_j to a noneligible owner endpoint.

For a private-owner exceptional pair with owner support size s>=3, its alternate union has s-1 labels, q=s-2, its denominator divided by R is at most the normalized sender owner count plus X_s, and its routing threshold is at most P_(s-1). For owner-owner exceptional pairs with support sizes s>=t>=2, s>=3, q=s+t-4, its alternate union has at most min(h-1,s+t-2) labels. Its denominator divided by R is at most the normalized sender count plus X_s, and its threshold at most P_min(h-1,s+t-2). The routing follows from V93/V99: if all common missed lists are too large, an independent transversal together with the original pair violates support capacity. These rules select exactly one receiver per pair.

## 4. Owner caps and refined actual-colour moment

Set
    L=1-Xd-c/2>0,
    H=max_(s>=3)(X_s-Xd)/(s-2)>=0.
The row quota and weighted owner miss bound of V99 give L*o<=b+H*f. Every sender's normalized owner count is at most
    C_j=min(c-o,(c-b+H*f)/L).
This follows both from disjoint owner sets and from the sender quota, since its deficit plus b is at most c.

As in V100, independently sample exterior x with probability p_xj for receiver j. Weighted Turan and the hereditary quota give
    S_j/R^2 >= (1-e+b-2o)z-2kz^2-sum_pairs p*w/R,
where p denotes the normalized routing threshold. The normalized incoming pair count is sum_pairs (beta_xy/R)*w/R, with beta_xy=1/w. It follows that the signed local shortfall is at most
    (C_j+epsilon+2o+2kz-1)z + sum_pairs g*w/R,
where the following are safe upper bounds g on assigned private-miss term plus threshold minus b:
    ordinary private-owner: Xd_j-b;
    ordinary owner-owner:   Xd+delta;
    exceptional private-owner: X_s+P_(s-1)-b;
    exceptional owner-owner: X_s+P_min(h-1,s+t-2)-b.
All contributions are signed, not positive parts.

The V86 actual-colour missing-incidence moment on this same sample is
    M^2<=b(M+4kz^2),
    M>=(1-e+b)z-sum_pairs p*w/R.
We improve its lower coefficient by retaining the private-owner share. For a deficit box [bl,bh] take a common safe delta and define
    rho=max(0, max_exceptional ((p - ordinary_baseline)/q)),
where ordinary_baseline=0 for private-owner and bl+delta for owner-owner, and p is the corresponding certified exceptional threshold. Then every pair threshold is bounded by its ordinary baseline at the actual b (zero or b+delta) plus rho*q. Consequently
    sum_pairs p*w/R <= (b+delta)*x*z+rho*f,
    M>=(1-epsilon+b(1-x)-delta*x)z-rho*f.
On a fraction box [xl,xh] contained in [0,1] and deficit box [bl,bh], the uniform bound is
    M>=aa*z-pen,
    aa=1-epsilon+bl*(1-xh)-delta*xh, pen=rho*f.            (101.3)
This also improves the older V100 worst-case bound on the exceptional contact cost.

Suppose a proposed positive cutoff Z0 satisfies
    a=aa-pen/Z0>0, den=a^2-4k*bh>0, Z0*den>bh*a.
For z>=Z0, (101.3) yields M>=a*z>0. Divide the moment inequality by M to obtain
    a*z <= M <= b*(1+4k*z^2/M) <= b*(1+4k*z/a).
Thus (a^2-4kb)z<=ba, contradicting the tested inequalities since b<=bh and z>=Z0. So all actual z<Z0. This verifies a strict cutoff, regardless of how its candidate value was selected. Otherwise use the trivial z<=c/(1+xl) from (101.1). The checker uses only exact comparisons.

## 5. Mixed hull with a global excess price

Choose a nonnegative rational lambda. For each pair subtract lambda*q from its gain. For fixed deficit box, upper-bound all gains by replacing -b with -bl. Use Xd_j bounded uniformly by min(c/2, outward-rounded sqrt(max_{b in box} b(c-b)))+2epsilon. Choose delta=min(1/30,outward-rounded sqrt(epsilon+bl^2)-bl); its square condition is checked. These choices give two finite sets of points (q,g-lambda*q), one for private-owner and the other for owner-owner. Include q=0 ordinary points. Let their increasing concave piecewise-linear majorants be H1,H2, extended horizontally after the first maximum. The checker verifies nonnegative nonincreasing slopes and majorization of EVERY point.

The following elementary convex-hull argument is useful. For each actual type-specific distribution of pair weights, its mean gain is bounded by H_i of its mean excess. If that mean excess exceeds the last hull vertex, reduce it to the last vertex; this reduces excess and does not reduce the bound on gain. Thus each type-specific gain bound can be represented by a convex combination of the finite hull vertices, with mean excess at most its actual mean excess. A type of zero mass can be assigned any hull vertex, since its coefficient is zero.

For a fraction box [xl,xh], form the mixed points
    ((1-x0)*q1+x0*q2, (1-x0)*g1+x0*g2)
over every vertex of H1, every vertex of H2, and x0 in {xl,xh}. Every combination at the actual x in [xl,xh] is a convex combination of those at its two endpoints. The independent convex combinations of the two type hulls expand by products of their coefficients; their total coefficient is one. Hence the actual mean adjusted gain has an upper bound represented by a convex combination of the mixed points, whose mean excess is no greater than the actual Q/z. Take their increasing concave majorant H_mix, again checking every point and every slope. Jensen's inequality, or an affine supporting line at the mean, then gives
    sum_pairs (g-lambda*q)*w/R <= z*H_mix(f/z).
This is a joint bound on the same weights and incorporates the actual mass-dependent mean-excess constraint. It does NOT allow one maximally expensive type to occupy arbitrary mass while consuming no excess.

Set O=(bh+Hf)/L, T=(c-bl+Hf)/L. From (101.1),
    o <= omax(z)=min(c-(1+xl)z,O).
The expression C_j+2o<=min(c-o,T)+2o=min(c+o,T+2o) is nondecreasing in o. The normalized local signed shortfall minus lambda*Q is therefore at most z times
    score(z)=min(c-omax(z),T)+epsilon+2omax(z)+2kz-1+H_mix(f/z).
On 0<z<=zc this is piecewise an affine function of z plus B/z with B>=0, because the hull slopes are nonnegative. Each piece is convex, so its maximum is at an endpoint. Equivalently, for positive l<=z<=u use
    1/z <= (u+l-z)/(lu),
since z(u+l-z)-lu=(z-l)(u-z)>=0. The breakpoints are (c-O)/(1+xl), T/(1+xl), and f/q for positive hull-vertex abscissae q, clipped to the checked domain. The first interval near zero has constant hull term because f>0; define score(0) by that limit. Therefore testing all listed endpoints proves score<=0 throughout every box, not merely at discretized sample points. This test remains valid with signed gains, since concavity and monotonicity of the majorant are checked.

If all boxes pass, every receiver has normalized signed shortfall <=lambda*Q. Summation using (101.2) and the original identity sum(M_j-S_j)=R, where M_j is its incoming pair count, yields
    1/R <= lambda*F/R <= lambda*f.
Thus a certified upper r bound rmax with (rmax-1)*lambda*f<1 contradicts the existence of the core. The local mixed-hull proof and the globally shared excess price use one reserve per receiver, not several independent samples.

## 6. Complete exact rank-19 coverage

Use the same rank-19 J19 budget and threshold computations from V100. For each band the checker sets lambda by rounding down .999/((rmax-1)*f) on the grid 1/1000000. It proves all score maxima strictly negative and checks the global scaled bound. No floating-point solver or tolerance is used.

The following nine closed bands passed the independent local exact replay, including explicit checks of both category hulls and every mixed hull:

| D/R interval | f | upper r | b boxes | fraction boxes per b box | (rmax-1)*lambda*f |
|---|---:|---:|---:|---:|---:|
| .212–.250 | .1219 | 1603 | 60 | 10 | .998876637 |
| .250–.280 | .0919 | 1389 | 60 | 10 | .9989004332 |
| .280–.300 | .0689 | 1262 | 60 | 10 | .9989795842 |
| .300–.320 | .0539 | 1192 | 60 | 10 | .9989368389 |
| .320–.335 | .0391 | 1130 | 60 | 10 | .998976457 |
| .335–.342 | .0282 | 1089 | 60 | 10 | 1951158/1953125 |
| .342–.347 | .0232 | 1072 | 60 | 10 | .998981676 |
| .347–.350 | .0196 | 1059 | 120 | 20 | .99899534 |
| .350–.3514 | .0175 | 1052 | 120 | 20 | .9989886375 |

The exact fractions, strict worst-score margins, and every numerical comparison are reproduced by two_endpoint_cover.py. The margins for the nine bands are recorded as exact rational assertions, not claims about distances from graph realizations. All 9,000 combined closed boxes pass (seven times 600 plus twice 2400). The bands meet without gaps. V100 already excludes D/R<=.212, and D/r<.351 implies D/R<=.3514 for r>=998. Thus no rank-19 actual weighted minimal core exists. This proof includes arbitrary support sizes up to h, not just exact doubles.

## 7. Verification and terminal gap

The new seven Lean declarations are scalar interfaces for two-owner occupancy, the refined moment, reciprocal convexity, global excess charge, overlap and exact margins. The combined expected audit count is 347; do not claim it succeeded until the new workflow completes. The exact numerical certificate was independently replayed locally, not yet integrated into an original-statement Lean theorem. The finite graph routing, sampling, hull soundness and original-colouring reduction remain written dependencies.

Together with V99, all ranks 1..19 are excluded in the written weighted core class. V91 still gives the upper rank cap floor((5r-5)/7), so at r=998 ranks 20..712 are not completely covered. The new graph lemmas apply at arbitrary rank, but the tested numerical bands only prove rank 19. V98 still excludes the specified V85 concentrated support multiset, not all concentrated cores. No universal exclusion, unconditional cutoff 998, terminal Lean theorem, independent Comparator, or announcement is justified. No submission is made.

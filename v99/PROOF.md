# V99 — support-weighted mixed payments close rank 18

**Status: a partial mathematical result, not a proof of cutoff 998.** V98 run 50106123726 at 25bdde61e14d72b87a8dcfe9e6de2319ef7e53ec passed the combined audit of 325 declarations and the exact diagnostic replay. V99 closes rank 18 in the written weighted minimal-core class, uniformly for r>=998. The new graph argument below is not an end-to-end Lean theorem. The exact numerical certificate was independently replayed locally in rational arithmetic; the new combined CI must pass before counting the eight additional scalar declarations.

## 1. Setting

Use the same actual weighted minimum-rank, minimum-sum-pivot-degree core as V77–V98, with selected-colour graph G, r>=998, h=alpha(G), R=r-1, hr+1 vertices, no r-clique, private cliques C_i of sizes r-b_i, b_i>=1, nonprivate vertices W, D=|W|, sum b_i=D-1, E=sum_v(|supp(v)|-1)<=r, and F=E-D. All actual original foreign-colour independence caps <=r and hereditary missing-pair quotas are retained. Write e=1/R<=epsilon=1/997. Every independent set supported within J has size <=|J| by padding with untouched pivots.

Assign every nonprivate vertex to a supported row minimizing its missed private count. Let o_j denote the actual owner count and A_j the private clique plus its owners. With m_j the missing pairs in A_j, define S_j=m_j-R(o_j-b_j)>=0; thus sum S_j=sum m_j-R. Every missing pair in A_j touches an owner. As in V97, a pair is ordinary if both endpoints have support size at most two, and exceptional otherwise. Private vertices have support size one. This argument does not bound maximum nonprivate support size below h.

## 2. Size-sensitive thresholds and routing

Suppose D/R<=c and F/R<=f, with 0<=f<=c. For any collection of m private missed lists, the normalized sum of cross-edge quotas is at most
    binom(m,2)*epsilon + (1-1/m)*c^2/2.
This is the V95 union bound using the nonnegative deficits and their total <=c. Hence a common threshold whose square is at least this expression is safe for independent transversals. Alternatively use the exact finite-ratio recurrence from V93, with rho_m=max(c^2/4,(m-1)*epsilon+(c-(h+1)*epsilon)^2/4). The verifier chooses the smaller certified threshold (rounded up on a rational grid), and makes the list of thresholds nondecreasing. All selected thresholds are checked either by their squared union bound or by positive rounded ratios. No monotonicity of the search procedure is needed for soundness, since the final chosen threshold itself is checked.

Let X_s be the normalized bound on the minimum assigned miss of a support-size-s vertex, with X_1=0, X_2=Xd=c/2+2epsilon from V65's shifted product, and X_s for s>=3 at least X_2 and the certified s-list threshold. Let P_m be the nondecreasing common missed-list threshold for m alternate labels, with P_1=0. For an exceptional pair with support sizes s>=t (the owner label is common), its alternate union contains at most min(h-1,s+t-2) labels. As in V93, an independent transversal of all the common missed lists, together with the original pair, would violate support capacity. Thus route once to some alternate j with common missed count <=R P_min(h-1,s+t-2), giving combined contacts >=r-b_j-R P_min(h-1,s+t-2) into C_j.

For ordinary pairs use a receiver-specific bound. In normalized notation b=b_j/R, define Xd_j>=sqrt(b(c-b))+2epsilon, at most Xd, since b(c-b)<=c^2/4. The shifted product inequality implies the assigned miss of any exact double supporting j is <=R Xd_j: the other deficit divided by R is at most c-b, and if both missed counts exceed R sqrt(b(c-b))+2, their decremented product exceeds R^2 b(c-b)+1. This covers zero/one missed counts separately. Choose delta_j>=0 such that epsilon<=2b delta_j+delta_j^2. Then (b+delta_j)^2>=e+(b-e)^2 since b>=e. For any two labels, the square-product identity of V94 guarantees that the product of their chosen thresholds b+delta is at least the normalized private cross-edge quota e+(b_i/R-e)(b_j/R-e). As in V94, if both common missed lists exceed their respective thresholds, a nonadjacent representative pair gives an independent-set contradiction. If only one alternate occurs, its common missed list is empty by the same capacity argument. Route each ordinary missing pair once to such an alternate j with threshold b+delta_j. Every routed pair has at least one endpoint which is an owner supporting its receiver. These choices can be made using the thresholds of the individual b intervals for all labels simultaneously.

## 3. Shared sender cap, weighted sampling, and excess cost

Write o=o_j/R, b=b_j/R, and
    L=1-Xd-c/2>0,
    H=max_(s>=3)(X_s-Xd)/(s-2)>=0.
For any row, each owner of support size s contributes at most R[X_d+H(s-2)] private misses, and all owner-owner missing pairs number at most binom(o_j,2). Since the sum of the excess s-2 over owners is <=F, the quota gives L o<=b+Hf. The same holds for all senders i, with normalized deficit b_i/R. Since the sender and receiver owner sets are disjoint, and the sum of their deficits is <=c, every sender's normalized owner count is at most
    C_j=min(c-o,(c-b+Hf)/L).
This is a common upper bound for the other rows, not a bound on the combined number of endpoints.

For every pair routed to j choose its single weight as the reciprocal of the following positive denominator:
    ordinary: R(C_j+Xd_j);
    exceptional (sizes s>=t, s>=3): R(C_j+X_s).
For every exterior endpoint x let p_x be the sum of weights of its incident pairs routed to j. Then p_x<=1. A private endpoint is paired only with eligible owners in its sender, at most R C_j. An exact-double owner supporting j has at most R Xd_j private misses and R C_j other owner partners; every denominator on its pairs is >=R(C_j+Xd_j). An exact-double owner not supporting j only has eligible owner partners, at most R C_j. A higher-support owner of size t has only exceptional pairs, whose denominators are >=R(C_j+X_t), using monotonicity of X_s; it has at most R X_t private misses and R C_j owner partners. Sender rows are disjoint. Thus the same probabilities handle all pair types, without multiple use of the receiver's reserve.

Let Z be the sum of all incoming pair weights and z=Z/R. Charge each pair to an eligible owner supporting j; its charged weight is <=p_x<=1. Hence z+o<=a_j/R<=D/R<=c, where a_j counts supported nonprivate vertices. Define pair excess q=(s-2)_++(t-2)_+. For an ordinary pair q=0. Summing q times the weight of the pair equals the sum over its exterior endpoints of their own excess times p_x. This is at most F, since p_x<=1 and each nonprivate vertex has exactly one owner. Consequently the normalized weighted sum of q is <=f. In particular the normalized exceptional mass u<=f, since every exceptional pair has q>=1.

Sample exterior vertices independently with probabilities p_x. The expected size is 2Rz. The routing gives the combined lower contact bound into C_j, and V86 weighted Turan bounds the expected number of missing pairs within the sample by 2kR^2 z^2, k=1-1/h. The hereditary quota on A_j union the sample therefore implies, writing p for the normalized threshold of a routed pair and w for its weight,
    S_j/R^2 >= (1-e+b-2o)z-2kz^2-sum_pairs p*w/R.
The normalized incoming cost equals sum_pairs (C_j+X)*w/R, with X=Xd_j for ordinary pairs and X_s for exceptional pairs. Subtract the reserve. Set A=Xd_j+delta_j. The positive normalized local shortfall is bounded by the positive part of
    (C_j+epsilon+2o+2kz+A-1)*z + sum_exceptional g(q)*w/R,
where for each positive q use the largest nonnegative gain over support sizes s>=t with this q:
    g(q)=max(0, X_s+P_min(h-1,s+t-2)-b-A).
For q=0 take gain zero. This uses all missing pairs in a single sample and all costs of their assigned routes. If some exceptional coefficient is negative, dropping it only weakens the bound.

## 4. Concave majorant, actual-colour mass cap, and exact interval checks

The numerical checker uses closed deficit intervals [bl,bh] partitioning [0,c]. For each interval it sets Xd_j to min(c/2, outward-rounded sqrt(max_{b in interval} b(c-b)))+2epsilon, and delta_j to min(1/30, outward-rounded sqrt(epsilon+bl^2)-bl). These are safe for the entire interval, and satisfy the square inequalities above. In exceptional gain substitute bl for b, retaining the chosen A=Xd_j+delta_j. Use O=(bh+Hf)/L and T=(c-bl+Hf)/L; then
    o<=min(c-z,O)=o_max(z)
and C_j+2o<=min(c-o,T)+2o<=min(c-o_max,T)+2o_max.
The final monotonicity follows by writing the expression as min(c+o,T+2o), both arguments nondecreasing.

Let gbar be the increasing concave piecewise-linear majorant of the finite points (q,g(q)), extended horizontally after the first maximum. The checker explicitly verifies nonnegative, nonincreasing slopes and that every point lies below the majorant. For z>0 the incoming weights divided by their total define a probability distribution over q. Its mean is <=f/z; Jensen's inequality for the concave majorant (equivalently, summing the affine upper support line at the mean) proves
    sum_exceptional g(q)*w/R <= z*gbar(f/z).
At z=0 the bound is zero. This is tighter than taking a separate maximum of g and g/q, which would allow incompatible costs.

We further bound z by the actual-colour moment from V86. With M the weighted number of missing foreign-colour incidences into C_j divided by R^2, that moment is
    M^2<=b(M+4kz^2).
From the actual routing contact bounds,
    M >= (1-e-delta_j)z - max(0,P_(h-1)-b-delta_j)u
      >= (1-epsilon-delta_j)z - pen,
    pen=max(0,P_(h-1)-bl-delta_j)*f.
If a candidate Z0>0 gives a=1-epsilon-delta_j-pen/Z0>0, then all z>=Z0 have M>=a z. The cancellation used in V86 implies (a^2-4kb)z<=b a. If a^2-4k bh>0 and Z0(a^2-4k bh)>bh a, this is impossible for all z>=Z0, since b<=bh and z>=Z0. Thus the verified cutoff Z0 is a safe upper bound on z. When no such cutoff is found, use c. The rational search merely proposes a cutoff; it is checked by these strict inequalities.

The normalized shortfall upper envelope on [0,zc] is
    U(z)=(min(c-o_max(z),T)+epsilon+2o_max(z)+2kz+A-1)*z
           + z*gbar(f/z).
It is piecewise quadratic. All breakpoints occur among 0,zc,c-O,T and f/q for positive majorant vertices q (clipped to the domain). On each closed subinterval the exact quadratic is reconstructed from its endpoint and midpoint values; check endpoints and the stationary point when its leading coefficient is negative and that point is interior. This is exact because both min functions are affine on each segment and the perspective z*gbar(f/z) is linear there. No approximate interpolation or assumed convexity of the complete envelope is used.

For each b interval the resulting nonnegative bound L_box is valid for any actual receiver in it. The checker finds nonnegative rationals slope and intercept such that L_box<=slope*bl+intercept on EVERY interval. Therefore summing actual receiver shortfalls over h labels gives
    sum_j (M_j-S_j)_+ /R^2 <= slope*c+h*intercept,
where M_j denotes incoming pair count here, not missing-colour mass. In every actual core sum_j (M_j-S_j)=R, since each missing pair is routed exactly once and sum S_j=sum m_j-R. Consequently any normalized upper bound strictly below 1/R is impossible. In contrast to the earlier V97 criterion, positive individual shortfalls can be allowed. The actual-colour moment and the owner bounds always refer to the SAME sample, and do not spend a second reserve.

## 5. Exact rank-18 coverage

V95/V96 and V97 imply that every rank-18 core satisfies
    998<=r<=1624, D/r<.306, D/R>.217.
The V95 budget gives J(r,D,F)<=0, where
    J=rD+D+2r-272r+1-72+(r-D/4)F-D^2/2.
For each normalized budget band [l,c], the checker takes f with J(r,lR,fR)>0 for every r>=998, verified by the positive quadratic leading coefficient, positive derivative at 998 and positive value there. Monotonicity in D,F (V95) then implies F/R<f. The graph regime D/r<=.32 and h=18 is already established.

There are nineteen consecutive closed bands from .217 to .305:
    .217,.240,.260,.267,.272,.277,.282,.284,.286,.288,.290,
    .292,.294,.296,.298,.300,.302,.304,.3045,.305.
For each use 300 equal closed b intervals, except the final two use 600. Every band passes the exact certificate in support_cover.py. The largest global normalized upper bound across bands is
    24771233272831/45922817000000000 < 11/20000.
Since R<=1623, multiplying the upper bound by R gives <1. Hence all these bands contradict the global shortfall identity. This is a sufficient certificate for every graph in the stated class and bands, including arbitrary higher supports, not an enumeration of support multigraphs.

The final range D/R>.305 is split into two exhaustive cases.

* F=0: D/R<=.3064 follows from D/r<.306 and r>=998. Re-run the same payment certificate on [.305,.3064] with f=0 (600 b intervals). All local shortfall bounds vanish, so this branch is impossible.
* F>=1: From the degree budget with D0=.305R and F0=0, the positive quadratic tail excludes r>=1045. Its coefficients are A=20679/80000, B=-10796279/40000, C=-5708121/80000, with positive derivative and value at 1045. Thus r<=1044, and F/r>=1/1044. Also D/r>.305*(997/998)>.3046. Apply the unchanged exact V96 packed-cover checker to [ .3046,.306 ] with h=18,f0=1/1044. Exact local replay: 17,975 accepted nonempty boxes, 3 empty boxes, maximal depth 23, largest accepted upper bound -579905000443/42591362088960000000<0. Hence this branch is also impossible.

All intervals overlap at their endpoints. This proves that no rank-18 weighted minimal core exists for any integer r>=998, without a maximum-support assumption. V97's exclusions through rank 17 remain in force.

## 6. Status and remaining gate

The exact V99 certificate is reproducible with Python Fraction arithmetic. The new Lean module checks eight scalar implications (sender cap, monotonicity, affine charge, moment cutoff, upper-band tail, scaling and global margin); it does not yet formally connect all graph deductions, the interval checker, or the original colouring statement. Check the combined CI before claiming 333 declarations. The previous confirmed count is 325.

This closes one whole additional rank and introduces a general support-weighted payment method. At r=998 the not-completely-excluded ranks are now 19..712. The existing V98 exclusion remains specific to the modified V85 support multigraph; there is no universal theorem eliminating all concentrated configurations. Neither a uniform cutoff 998 nor the full Erdős–Gyárfás conjecture follows. No terminal original-statement Lean theorem, independent Comparator, or announcement is justified. No submission is made.

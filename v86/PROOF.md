# V86 research — weighted Turan sampling and actual-colour mass bounds

Status: partial mathematical progress, NOT a global cutoff 998 or completion of the roadmap's terminal Lean gate. Builds on V73 actual-colour moments, V75/V77 anchors, V82–V85 receiver payment and weighted minimality. No priority claim, Comparator or submission.

V85 corrected CI [49919552063](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49919552063) at 8af032658fa1b1d8877bb6d6228ae4c490f367f9 succeeded with 209 declarations, including the actual arbitrary-support anchor alternative. Earlier CI runs failed on the direction of an equality between a pivot and a vertex; the correction was to use the symmetric equality. This was a real failed audit before the correction, not a passed proof.

## 1. Weighted extremal inequality (self-contained written proof)

For a finite simple graph H with clique number at most q>=1 and arbitrary nonnegative real weights p_x, write W=sum_x p_x. Then
    2*sum_(xy in E(H)) p_x*p_y <= (1-1/q)*W^2.              (86.1)
If W=0 this is immediate. Otherwise suppose two nonadjacent vertices u,v both have positive weight. Since they are not adjacent, the contribution involving these vertices is p_u*A+p_v*B, where A,B are the weighted degrees into the remaining vertices; there is no product p_u*p_v. Move all the weight of the endpoint with smaller coefficient to the endpoint with larger coefficient. The total weight is unchanged, the edge-weight objective does not decrease, and the number of positive-weight vertices decreases. Repeat finitely until the positive-weight support is a clique of size s<=q. On this clique the doubled objective is W^2-sum p_x^2 <= W^2-W^2/s <= (1-1/q)*W^2 by Cauchy-Schwarz. This proves (86.1) for the original weights. This is the elementary Motzkin-Straus weighted Turan inequality.

Apply it to the missing-edge graph (the complement of G) on any vertex subset of the weighted core, whose clique number is <=h because alpha(G)<=h. The argument does not assume that the sampling probabilities are equal or that every vertex has exactly two supports.

## 2. Rank-sensitive simultaneous receiver reserve

Use the V82 assignment, routing and sender-specific denominators beta_ij with V84 quantile group caps and V83 occupancy. Let c_ij be the routed missing pairs from sender i to receiver j, z_ij=c_ij/beta_ij, Z=sum_i z_ij. Independently sample each endpoint x in row i with probability
    p_x=xi*(number of its missing-pair incidences routed to j)/beta_ij,
for 0<=xi<=1. These probabilities are in [0,1] by the sender incidence bound. The sum of probabilities is 2*xi*Z. The expected number of G-missing unordered pairs in the sample is exactly the sum of p_x*p_y over the missing pairs, by independence of inclusion events for distinct vertices. By (86.1) it is at most
    2*(1-1/h)*xi^2*Z^2,
rather than the old upper bound 2*xi^2*Z^2.

All other terms of the V82 reserve calculation are unchanged. Each routed pair gives combined endpoint contact into C_j at least r-b_j-P_j, and the expected sampled contact is at least xi*(r-b_j-P_j)*Z. Write o_j for actual receiver ownership, R=r-1 and T=R-1+b_j-P_j-2*o_j. Thus the same quota argument yields
    S_j>=xi*T*Z-c*xi^2*Z^2, c=2*(1-1/h).                   (86.2)
The receiver reserve S_j is nonnegative by the original quota. Since h>=3 in the normalized class, c>0. If T>=0, maximizing in xi gives
    S_j>=F_c(T,Z)=(T^2-max(0,T-2*c*Z)^2)/(4*c).
Equivalently, set w=min(Z,T/(2*c)); the expression is T*w-c*w^2. This reserve is concave in Z>=0: it is the concave quadratic TZ-cZ^2 up to T/(2c), then constant. It also equals (2/c)*V82.reserve(T/2,cZ/2). Hence the V82 fractional-knapsack prefix certificate remains sound, with this improved reserve. The improvement is strict for positive nonsaturated sample mass relative to the old coefficient 2. When h is large it may be small.

## 3. Weighted actual foreign-colour moment and independent mass cap

Take any private clique C_j of size r-b_j and weights p_x in [0,1] on exterior vertices W. Let M_x be the foreign colours not present on edges from x into C_j. Put
    W0=sum_x p_x,
    M=sum_x p_x*|M_x|,
    M_k=sum_(x:k in M_x) p_x.
Then M=sum_k M_k and |M_x|>=b_j-1+deg_G(x,C_j). For each foreign colour k, on the subset W_k={x:k in M_x}, alpha_k<=b_j: a larger independent set in that colour together with C_j would omit k on r+1 vertices. Apply (86.1) to the complement of the k-colour graph on W_k. The actual weighted k-edge mass therefore obeys
    2*sum_(xy of colour k in W_k) p_x*p_y
      >= M_k^2/b_j - sum_(x in W_k) p_x^2.
Sum over the R actual foreign colours. Their edges are disjoint, and all are G-missing edges. Cauchy-Schwarz gives sum_k M_k^2>=M^2/R. Also sum_x p_x^2*|M_x|<=M because 0<=p_x<=1. Applying (86.1) to the actual G-missing graph on W yields
    M^2/(b_j*R)-M <= (1-1/h)*W0^2.                         (86.3)
This is a weighted version of the V73 moment, applicable directly to endpoint sampling probabilities. It uses actual original foreign colours, not merely the hereditary total nonedge quota.

Now take xi=1 in the sampling construction of section 2. Then W0=2Z and, by the combined pair-contact lower bound,
    M >= (2*(b_j-1)+r-b_j-P_j)*Z = A*Z,
    A=R+b_j-1-P_j.
For A>=0, the function m^2/(H+m) is nondecreasing for m>=0 and H>=0; the cross-multiplied difference for M>=a>=0 is
    M^2*(H+a)-a^2*(H+M)=(M-a)*(a*M+H*(M+a))>=0.
With H=4*(1-1/h)*Z^2, (86.3) implies
    A^2*Z^2<=b_j*R*(A*Z+4*(1-1/h)*Z^2).
For Z>0 divide by Z:
    [A^2-4*b_j*R*(1-1/h)]*Z<=b_j*R*A.                     (86.4)
If the square-bracket coefficient is positive and A>0, obtain the independent upper bound
    Z<=b_j*R*A/[A^2-4*b_j*R*(1-1/h)].
This also holds for Z=0. It can be combined with V83's actual occupancy Z+o_j<=a_j by taking the minimum of the two caps, not by adding two reserves. The checker uses exact fractions. It makes no claim when the coefficient is nonpositive.

## 4. A stronger necessary cost constraint on the tail of exact-double ownership

This is a separate argument, using V77's aggregate anchor quota (not the weighted sampling). Fix i, an anchor A=C_i union Z with |Z|=b_i, all members of Z nonprivate, and let m be its G-missing-pair count. Let v be an exact double on {i,j}, outside Z, with some y in C_j nonadjacent to v. Then {v,y} is a tight independent replacement disjoint from A, since distinct private rows are disjoint and Z is nonprivate. Every x in C_i has a G-neighbour in this pair: if not, add x to the pair and pad with untouched pivots, exceeding alpha(G)=h. Hence the number c_A of G-contacts from the pair to A is at least r-b_i. The quota on A union {v,y} gives
    2R <= m+2r-c_A+1,
so
    m>=r-b_i-3.                                          (86.5)
This implication holds even when other vertices have arbitrary higher supports.

Use the minimum-miss assignment of exact doubles. If a row has o>=b_i+1 such assigned vertices, with largest minimum-miss cost positive, exclude a vertex v attaining that largest cost and choose the b_i smallest-cost owners as Z. Its alternate missed count is positive because its minimum supported miss is positive. Consequently their actual anchor cost must satisfy (86.5); in particular
    sum of the b_i smallest assigned misses + binomial(b_i,2)
      >= r-b_i-3.
If all o costs are zero, then a set of b_i+1 owners plus C_i has at most binomial(b_i+1,2) missing pairs, so this is impossible whenever that binomial is <R. Thus for exact-double ownership in rows with binomial(b_i+1,2)<R, if b_i*X+binomial(b_i,2)<r-b_i-3 and every such owner costs <=X, the row can have at most b_i owners. This is stronger than the old individual overfill criterion in some small rows. It is not a universal bound on all higher-support owners. The privateDomination finite theorem checks the actual graph-contact lower bound, and pairAnchorCost/cheapTail check the explicit scalar quota consequences. The graph-to-quota conversion and the selection of cheapest owners are written.

## 5. Exact diagnostics and remaining obstruction

The new checker weighted_receiver.py keeps V84's group quantiles and sender caps and uses both (86.2) and (86.4). The local independent exact Fraction replay confirms:
- the earlier V81 cyclic support multigraph: 19,931 prefix tests, all passing; the actual-colour cap is smaller than the raw incidence count at 37 receivers;
- the V82 triple-support diagnostic: 1,165 prefix tests, all passing, the new cap improves all 30 receivers;
- the modified V85 residual with 384 internal light doubles and the same 40 deficits (250,200,100,three 13s,34 12s): 22,817 prefix tests, the actual-colour cap improves 38 of the 40 raw receiver incidence bounds. The two heavy receivers are still not certified. Their failing owner counts fall from 122 and 93 to 120 and 91. Worst exact scaled margins are -1641452/13 and -2383856/27. The third receiver passes with worst margin 261774912/3125.

The surviving diagnostic is a support multigraph, not a graph realization, and no claim is made that it satisfies every earlier graph theorem. The new mass cap is weak on the two largest deficits (the denominator of (86.4) becomes small). This exposes a fundamental limitation of paying each receiver by a single private-clique moment: the major heavy rows can absorb the local bounds even when most light rows have strong constraints. Neither the weighted moment nor the stronger tail inequality proves that all actual cores are excluded.

## 6. Gate and reproducibility

The earlier 209-declaration V85 audit is confirmed. The new module WeightedReceiver.lean adds nine declarations checking the scalar weighted moment, capped reserve, finite private domination and tail consequences. The written Motzkin-Straus proof, graph-to-sampling reduction, foreign-colour weighted sum and original terminal contradiction are NOT all integrated in Lean. Check the V86 CI before counting 218 declarations as passed. The Python arithmetic is an exact sufficient-certificate replay, not an exhaustive graph-feasibility solver.

The acceptance gate remains one unconditional theorem eliminating every actual weighted core for every r>=998, or another valid direct proof of the original statement. No proof of this gate exists in V86. The independent Comparator and any record announcement are therefore premature. Do not equate adding scalar lemmas, testing additional profiles, or naming a branch V86 with completing the roadmap's terminal proof.

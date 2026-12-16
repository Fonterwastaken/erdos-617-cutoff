# V88 — global foreign-colour stability and full low-rank exclusion

Status: partial mathematical progress, NOT a global cutoff 998 or a completed publication gate. V87 CI [49926421543](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49926421543) at b8e48319214df778b9f679f77c4b6bf5cccffe7c passed 225 declarations and exact rank-bound replay. The new V88 scope is written graph mathematics plus exact rational arithmetic; not yet an unconditional original-statement Lean proof.

## 1. Two simultaneous extremal constraints

Use the weighted minimal-core class V77–V87: a selected colour G on n=hr+1 vertices, alpha(G)=h, 3<=h<r, r>=998, all actual original colour independence bounds <=r, no G-clique of size r, weighted support excess E<=r. Let F_k denote any foreign-colour graph restricted to these same vertices. Because edges of distinct actual colours are disjoint, a clique in F_k is an independent set in G. Thus
    alpha(F_k)<=r, omega(F_k)<=h.
The V77 global degree budget only used the first constraint in the ordinary Turan lower bound. The second excludes equality, and yields a quantitative gap.

## 2. Self-contained elementary edge gap

For any finite simple F with |V|=hr+1, alpha(F)<=r, omega(F)<=h, choose a minimum-degree vertex in the current residual graph, take its closed neighbourhood as one block, and repeat until no vertices remain. The chosen vertices are independent, so there are m<=r blocks, of sizes s_1,...,s_m with sum hr+1. Let cross count edges between distinct blocks, and c_i count edges from block i to later blocks. When block i is removed the residual minimum degree is s_i-1, so if e_i is its internal edge count,
    2e_i+c_i>=s_i(s_i-1).
Consequently e_i+c_i>=binom(s_i,2)+c_i/2, and
    e(F)>=sum_i binom(s_i,2)+cross/2.
At least one block has size >=h+1, since m<=r and n>hr. The last block is a clique (the minimum degree in its residual is its order minus one), so its size s satisfies 1<=s<=h; it occurs strictly after the oversized block. At the oversized-block stage every remaining vertex has degree >=h in that residual. Each vertex of the last block therefore has at least h-s+1 neighbours in other blocks of that residual. These s(h-s+1) distinct interblock edges all count toward cross.

The exact tangent identity for an integer size a is
    binom(a,2)=h*a-binom(h+1,2)+(a-h)*(a-h-1)/2.
The last term is nonnegative, and the term for the last block s equals (h-s)*(h-s+1)/2. Sum, use m<=r, and keep the last-block penalty:
    sum_i binom(s_i,2)>=r*binom(h,2)+h+(h-s)*(h-s+1)/2.
Together,
    e(F)>=r*binom(h,2)+h+h*(h-s+1)/2
        >=r*binom(h,2)+h+ceil(h/2).
The last ceiling is justified by integrality of e(F). This proof needs no external stability theorem. Lean greedyLastGap and integerPenalty verify scalar steps from the finite greedy partition inequalities; the full finite graph partition algorithm remains written.

## 3. Stronger classical Brouwer gap

Use the known non-r-partite Turan theorem of A.E. Brouwer (1981). For n>=2r+1 and a K_(r+1)-free graph H that is not r-partite, e(H)<=t_r(n)-floor(n/r)+1. For a precise reference see Theorem 1.1 in https://www.sciencedirect.com/science/article/abs/pii/S0012365X2500490X and the Kang–Pikhurko result https://erdosproblems.ai/wiki/library/extremal_graph_theory/kang_pikhurko_2005_maximum_k_r_1_free_graphs_which_are_not_r_partite .

Apply it to H=complement(F_k). Its clique cap is alpha(F_k)<=r. Its independence cap is omega(F_k)<=h. If H were r-partite, its r independent parts would contain at most rh vertices in total, contradiction. Also n=hr+1>=2r+1. The complement of T_r(n) has r-1 cliques of size h and one size h+1, hence its edge count is r*binom(h,2)+h. Taking complements of Brouwer's inequality gives
    e(F_k)>=r*binom(h,2)+h+(h-1).
This is an APPLICATION of an established classical theorem, not a novelty claim about Brouwer's theorem. The Lean module proves the actual foreign clique rank and noForeignPartition (even a cover by r cliques is impossible); it does NOT contain a full kernel proof of Brouwer's theorem.

Sum the gap over all R=r-1 actual foreign colours. The V77 total degree upper bound
    U_old=h*r*(r-1)+r*h*(h-1)+2*h
improves to
    U_brouwer=U_old-2*(r-1)*(h-1)
             =h*r*(r-1)+r*(h-1)*(h-2)+4*h-2.
The elementary version reduces U_old by 2R*ceil(h/2), at least R*h. At r=998,h=22 the Brouwer reduction is 41874 (elementary 21934); at h=40 it is 77766 (elementary 39880). These are actual graph bounds, not heuristic adjustments.

## 4. Propagate the gap through V78, with arbitrary supports

All V78 degree lower bounds and incidence exchange arguments remain the same; only their global upper bound decreases. Thus its necessary scalar weightedExchangeBudget holds with C0 replaced by
    C0'=C0+2R*(h-1)
       =r*D+D+2r-r*(h-1)*(h-2)+1-4h
for Brouwer, and C0+Rh for the elementary version. Keep every other premise, in particular D<=E<=r and 3<=h<=H. With d=D/r and epsilon=1/998, for H>=13,
    C0'/r^2>=d+(d+2-(H-1)*(H-2))*epsilon-(4H-1)*epsilon^2.
This follows by monotonicity of the polynomial in integer h>=3 and the fact d+2-(H-1)*(H-2)<0. The elementary version is
    C0'/r^2>=d+(d+2-H*(H-2))*epsilon-(1+3H)*epsilon^2.
The high-support penalty bound C/r<=H/(999-H), f<=1-d, and the remainder of V78's scalar envelope are unchanged. In particular NO two-support assumption is introduced. Use the same exact rational interval upper bounds and concave quadratic maximization as V78; the only change in the checker is the lower bound on C0'/r^2.

The local exact runs completed on these boxes (H, closed interval for D/r, nonempty accepted leaves, empty leaves):
    Brouwer:
    13 [149/1000,9/50] 76,1
    14 [9/50,41/200] 88,1
    15 [41/200,49/200] 232,4
    16 [49/200,7/25] 188,2
    17 [7/25,8/25] 386,2
    18 [8/25,9/25] 812,7
    19 [19/50,21/50] 442,4
    20 [21/50,47/100] 1415,8
    21 [47/100,51/100] 3267,15
    22 [27/50,14/25] 3894,20
    22 [14/25,3/5] 2874,31
    22 [3/5,1] 160028,2086
    23 [33/50,7/10] 59496,294
    Elementary:
    21 [51/100,14/25] 2532,23
    22 [3/5,4/5] 53390,387
Every accepted rational upper bound was strictly negative. stability_cover.py checks exact counts, depth and largest accepted rational upper bounds. The two elementary intervals are independent of Brouwer; all other listed improved intervals use the classical theorem. No floating-point optimizer output is used as proof. These are sound interval exclusions conditional on the written V78 graph-to-budget derivation and the stated extremal theorem, not a complete Lean integration.

## 5. Close the entire weighted rank <=13 branch

Use the V82B independent transversal recurrence and the V83 shared occupancy inequality, not V82's independent worst-case sender and receiver estimates. Suppose h<=13 and D/R<=c=3/20. For any label subset the normalized sum of cross quotas incident to one label is at most
    (h-1)/R+(B/R)^2/4 <=13/997+c^2/4.
This is because sum_{j!=i}(b_i-1)(b_j-1) <= B^2/4. The V82 transversal proof therefore bounds both a minimum assigned miss and the chosen common alternate missed list by X*R, using the same uniform X=136617/500000. Indeed X^2>=c^2+52/997. This remains true for ANY support cardinality (all support unions are subsets of the h labels). For a singleton alternate list the common miss is empty, as before.

Every owner count is <=D<=cR, so sender incidence denominator beta_ij<=R*(c+X). Also the actual shared receiver capacity is Z_j+o_j<=a_j<=cR. The V83 xi=1 sampling gives
    S_j >= (R-1+b_j-P_j-2o_j)*Z_j-2Z_j^2
        >= (R-1-XR-2cR)*Z_j.
Since 3c+2X+1/997<1 (exact margin 630351/249250000), this dominates every incoming cost sum_i beta_ij*z_ij. Summing contradicts sum S_j=sum m_j-R. Thus no such core has D/R<=.15.

For the other branch D/R>.15, since r>=998, D/r>.15*(1-1/r)>=.15*997/998>.149. The H13–H18 adjacent new intervals cover [.149,.36]; original V79 H18 covers [.36,1]. Therefore EVERY weighted minimal core of rank 3<=h<=13 is excluded for all r>=998. The earlier rank 1 and 2 exclusions remain. This is a whole-rank exclusion in the arbitrary-support weighted class, not a claim that no earlier exact-double theorem covered these small ranks.

## 6. Current combined coverage and explicit surviving scalar diagnostic

Combining V79 and V88 (and the low-rank argument):
    ranks 3..13: all budgets excluded;
    h=14: D/r>=.18 excluded;
    h=15: D/r>=.205 excluded;
    h=16: D/r>=.245 excluded;
    h=17: D/r>=.28 excluded;
    h=18: D/r>=.32 excluded;
    h=19: D/r>=.38 excluded;
    h=20: D/r>=.42 excluded;
    h=21: D/r>=.47 excluded (elementary interval .51-.56 joins old .55-1);
    h=22: D/r>=.54 excluded;
    h=23: .66<=D/r<=.70 excluded.
All these statements are within the weighted minimal class. Other existing conditions still constrain uncovered ranges; the table is not an exhaustive feasible set.

For the modified V85 rank-40 diagnostic, the additional Brouwer shift is 77766. The previous global reserve 820830 becomes 743064>0. The maximum V78 left-minus-right was -2523309664; after adding 4D*77766 it is -2212867792<0. Hence these new global scalar conditions do NOT exclude it. V87's anchor excess is not determined by the multigraph. This does not claim existence of an actual graph, satisfaction of every previous graph theorem, or impossibility of the strategy.

## 7. Release gate

The public ledger https://teorth.github.io/optimizationproblems/constants/101a.html checked on 16 Dec 2026 still lists Sneiderman's 1760* (15 Dec, author-side verification). The asterisk denotes pending independent review; this is not an independently certified benchmark by our project. A valid 998 theorem would improve that numerical claim, not resolve all small r in the original conjecture.

No universal exclusion of h>=14 and all budgets, no unconditional original-statement Lean proof, no independent Comparator, no record submission. V88 has 9 added Lean declarations and an exact replay; check its workflow result before counting 234 audited declarations. Brouwer and V78/V83 graph deductions plus the interval soundness remain written, not fully integrated in the kernel. A next research target is the joint structure of actual foreign colours close to extremal and their many disjoint h-cliques; do not assume such a structure without proof or claim a fixed iteration count to completion.

# V85A — actual-colour anchors and global cheap-subfamily Hall cuts

Status: partial mathematical progress, NOT a global cutoff 998. No priority claim, Comparator or submission. Builds on V75's actual-colour moment/tangent, V77 weighted minimality, and V84 group quantiles/Hall. Corrected V84 run [49913389093](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49913389093) succeeded at 5b0915d96fe11ac48257fcf00fdeb5ea39c8d8ea with 203 declarations, including prescribedSurplus.

## 1. Weighted anchor reduction

Let G be the actual induced selected-colour graph of minimum weighted-core rank h with order hr+1, maximum independent pivots p_i, no r-clique, all original foreign-colour independence caps <=r and total support excess E<=r. For an r-vertex anchor A containing at most one original pivot, retain all but that pivot in G minus A. If A contains none, the original pivots are already an exterior independent h-set. If it contains only p_i and no exterior independent h-set exists, the exterior has independence exactly h-1, since the other h-1 pivots survive. Every exterior vertex has a nonempty support among retained pivots: otherwise it would extend that independent set. Its support is the old support intersected with the retained labels, so the weighted excess is <=E. The exterior has exactly (h-1)r+1 vertices and inherits all original colour bounds and no r-clique. Contradiction to minimality (for h=1 the residual has a vertex but rank zero).

Thus every such anchor has an exterior independent h-set. This establishes the applicability of V75's actual-colour argument in the arbitrary-support weighted class; it is not merely an extrapolation from two supports. AnchorHall.lean constructs the exterior or the smaller weighted frame.

For completeness let m count G-nonedges in A, H=h(h-1), d=r-h>0. For every foreign colour k, let s_k=r-alpha_k(A) and let W_k be the vertices in an exterior independent h-set T which have no k-edge into A. Write n_k=|W_k|. Then sum s_k<=m, since removing one endpoint of each k-edge leaves a k-independent subset of A. Also alpha_k(W_k)<=s_k by extending a maximum k-independent subset of A, with W_k empty if s_k=0. T dominates A in G, so M=sum n_k>=r-h, as each x in T omits at least deg_G(x,A)-1 foreign colours on its edges to A. Exact integer Turan on each W_k gives, for integer a>=1,
    2e_k(W_k)>=2a*n_k-s_k*a*(a+1).
The counted edges are disjoint between colours, so their doubled sum is at most H. Hence
    m*a*(a+1)>=2a*d-H.
Continuous Turan and Cauchy additionally give m*(H+d)>=d*d, as in V75. The per-vertex contact cap m+1 follows from the original quota on A union {x}, so domination implies h*(m+1)>=r. Thus use
    Q(r,h)=max(1,ceil(r/h)-1,ceil(d*d/(H+d)),
              max_(1<=a<=r) ceil((2a*d-H)/(a*(a+1)))).
Every r-anchor containing at most one original pivot has m>=Q. The actual-colour Turan sums remain written mathematics; the weighted exterior construction is a separate finite Lean theorem.

## 2. Arbitrary-support cheap-subfamily obstruction

Write b_i=r-|C_i|>=1, B=sum b_i=D-1. Let c_i be either b_i-1 or b_i. Define the corresponding integer threshold
    theta_i=floor((Q-1-binomial(b_i,2))/b_i)       if c_i=b_i-1,
    theta_i=floor((R-1-binomial(b_i+1,2))/(b_i+1)) if c_i=b_i,
where R=r-1. A negative threshold means no vertex can qualify at that label.

Any subfamily of nonprivate vertices each having a supported endpoint with missed count at most theta_i can be assigned to such an endpoint, by finite choice. If c_i=b_i-1 and b_i assigned vertices exist, choose b_i of them and add C_i: this is an r-anchor with only its original pivot and at most b_i*theta_i+binomial(b_i,2)<=Q-1 missing pairs, impossible. If c_i=b_i and b_i+1 are assigned, the r+1 quota gives the analogous contradiction with R. Thus every such assignment automatically respects the capacities c_i. No assumption of exact support-two or minimum-miss orientation is needed for this implication.

For actual support groups T use the V84 upper bounds X_(T,k) on descending ordered minimum-miss costs. If X_(T,k)<=min_(i in T)theta_i, the actual vertex at this order position has a minimum-cost supported endpoint whose threshold is met. Order positions are used only to count a guaranteed cheap subfamily in each exact group; identities and ties need not be known. Define N_J as the number of these guaranteed cheap positions with T subset J. Every such cheap vertex must have an owner in J. Consequently the following is a necessary condition for ALL J:
    N_J<=sum_(i in J)c_i.
This is a global Hall cut, not a sufficient assertion of cheap assignment for all D. It uses actual original-colour information through Q, absent from the V82-V84 receiver-only test. A violating cut excludes every actual graph realizing the tested support multiset.

For a fixed choice of c_i, a minimum cut separates all such inequalities: source to each guaranteed cheap vertex with capacity 1, each vertex to all supported labels with capacity N+1, each label i to sink with capacity c_i. Here N is total guaranteed cheap count. A source-side vertex forces its support labels source-side at every optimal cut, since the trivial cut has capacity N. If J is the source-side label set, the optimum source-side vertices are exactly all cheap vertices supported within J. The cut capacity is N-N_J+sum c_i. Thus N minus max flow is the maximum violation. The exact integer checker reports J and verifies the violation by direct cardinality count, without trusting a floating optimizer. It tests three fixed choices of c_i (all strict, all ordinary, mixed); it does not claim to optimize across all 2^h choices. No failure of a sufficient exclusion test implies graph realizability.

## 3. Uniform weighted boundary restriction

Let J be a set of l light labels with 1<=b_i<=k. Suppose every nonprivate vertex supported entirely on J with at most q supports (q>=2) has minimum-miss bound X satisfying
    k*X+binomial(k,2)<Q.
For q=2,k>=2, V65's shifted product gives X=k. For larger q, the V82 independent-transversal bound or V84 order statistics give safe bounds; e.g. X=floor(sqrt(binomial(q,2)*(R+(k-1)^2))) suffices. The exact threshold test can be done label-by-label as above.

Assign all qualifying internal vertices to minimum-miss endpoints. Each row receives <=b_i-1. The number of internal vertices of support size >=q+1 is at most floor(F/(q-1)), since each costs at least q-1 units of F=E-D. Therefore
    D_J+l<=B_J+floor(F/(q-1)).
If J is proper, weighted minimality gives D_(complement J)<=B_(complement J) by V84. Thus the number of nonprivate vertices with supports crossing J obeys
    cross(J)+floor(F/(q-1))>=l+1.
For J all labels, the first inequality and D=B+1 force F>=(q-1)*(h+1). This is a uniform arbitrary-support constraint, not a claim that the cheap hypothesis holds for all J. With q=2 it generalizes the earlier exact-double light-subset bound to the weighted core, while preserving the explicit exceptional high-support budget. The scalar tangent and counting consequences are in AnchorHall.lean.

## 4. Previous V84 residual eliminated

At r=998,h=40,D=E=998 and b=(250,200,100,three 13s,34 12s), take the exact V82 heavy support multigraph. Let J consist of the 37 light labels. Here B_J=447, D_J=418. All internal vertices are exact doubles and the shifted-product minimum miss is <=13. The two-tangent (a=2) gives Q>=ceil((4*958-1560)/6)=379. The largest possible anchor cost for 13 such vertices in one row is 13*13+binomial(13,2)=247<379. Thus D_J<=447-37=410, contradicting 418. This is an exact graph exclusion for this particular support multigraph; the simple proof needs no flow solver or assumed orientation. The V75 underlying two-support light-bound itself was known earlier, so this is not a novelty claim about that bound; the weighted extension and heterogeneous quantile cut integrate it with V84. This explains that a profile which passed V78/V81 and failed receiver payment was already excluded by the missing actual-colour condition.

## 5. Explicit remaining diagnostic

To test whether the integration supplies universal coverage, modify the preceding support multigraph: every light label sends its last outgoing unit to label 0 (the largest deficit), leaving its first two cyclic successor units unchanged. Every proper nonempty subset still loses at least two outgoing units, hence strict Hall capacity D_J<=B_J-1. The resulting internal light count is 384, <=410. Each light label sends at most b_i-1 internal light vertices. The three heavy labels have negative thresholds for both capacity choices, so no guaranteed cheap group contains a heavy label. Consequently every cheap Hall cut passes, not just the all-light cut.

Exact scalar data: top-three sum 550, P=190884, Q(square sum of deficits)=117903, global degree reserve 820830, maximum V78 left-minus-right -2523309664, sum of positive V81 pair corrections zero. The V84 receiver envelope still fails at labels 0 and 1, with exact scaled margins -1693452/13 and -2444606/27. The third label passes. These are arithmetic properties of a support multigraph; no graph realization, actual missed costs, foreign-colour assignment, or satisfaction of every previous graph theorem is asserted. They show that the particular combined V78/V81/V84/V85 sufficient exclusions do not automatically cover all support-count profiles.

## 6. Terminal gate

The global cheap cut and weighted boundary restriction provide additional necessary graph conditions. They do NOT prove existence of a cheap saturated assignment for every actual core, or rule out every noncheap alternative. V85B/C (universal graph exclusion and exhaustive coverage) remain open. The original unconditional cutoff 998 in Lean and independent Comparator therefore remain absent. Do not claim a breakthrough on the basis of the auxiliary declaration count. Check the V85 workflow for the actual verification status of the six new declarations and the exact diagnostic script.
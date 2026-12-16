# V74 — joint colour capacity, matching waste, and multi-anchor consistency

Status: new necessary constraints for induced subsets of a hypothetical balanced colouring. Not an exclusion of all minimal cores at 998. Builds on V73 and the V57/V67 parallel-group budget. No priority claim. All independence numbers below refer to the actual edge colour classes, not an arbitrary quota-only graph.

## 1. Two-anchor exact capacity

Let A,B be disjoint cliques in the selected colour G, of sizes n_A=r-b_A and n_B=r-b_B, with b_A,b_B>=1. Let R=r-1. For a foreign colour k let e_k be its cross-edge count between A,B and nu_k its maximum bipartite matching size. By Konig's theorem,
    alpha_k(A union B)=n_A+n_B-nu_k,
so s_k=r-n_A-n_B+nu_k is a nonnegative integer. Define
    K=R+(b_A-1)(b_B-1),
    E=e_G(A,B),
    waste=sum_(k foreign)(e_k-nu_k)>=0.
All cross edges partition by actual colour, and therefore the exact identity is
    S=sum_k s_k=K-E-waste.
In particular the total remaining independent-set capacity of the foreign colours is controlled by the cross-edge budget and the actual matching deficiency, not merely by their total edge count.

For W disjoint from A union B put
    W_k={x in W: x has no k-edge into A union B},
    n_k=|W_k|, M=sum n_k.
A maximum independent k-set in A union B extends by any independent k-set in W_k, hence alpha_k(W_k)<=s_k. If s_k=0 then W_k is empty. The trivial vertex-cover bound gives e_k(W_k)>=n_k-s_k; the exact Turan tangents give
    e_k(W_k)>=a*n_k-s_k*a*(a+1)/2 for all integers a>=0.
The counted edges are disjoint between colours, so
    m(W)>=M-S
    2*m(W)>=2*a*M-S*a*(a+1).
The continuous Turan estimate and weighted Cauchy-Schwarz, on colours with positive s_k, additionally imply
    M^2<=S*(2*m(W)+M).
This also holds for S=0 because M=0. In particular S can be replaced by the larger K-E, but retaining waste is strictly stronger. These inequalities use actual common absence, not the sum of separate missing-colour counts.

## 2. Strengthening V57 for every actual parallel group

In the two-supported frame take A=C_i, B=C_j, W=Z_ij (or any subset of the ij-doubles). For v in W let x_v,y_v be its non-neighbour counts in the private cliques and d_v the number of its non-neighbours in W (excluding itself). As in V57, all these non-neighbours together form a G-clique: an independent pair among them plus v would replace two pivots. In a no-r-clique core this gives
    delta_v=R-x_v-y_v-d_v>=0,
    Delta=sum delta_v, m=m(W).
Let P_v,Q_v be the sets of distinct foreign labels actually seen by v into A,B. There are exactly x_v+y_v foreign edges into those cliques. Put
    repeat_v=x_v+y_v-|P_v union Q_v|>=0,
    eta=sum repeat_v.
Then the exact number of foreign colours omitted by v into A union B is
    R-|P_v union Q_v| = delta_v+d_v+repeat_v.
Summing gives M=Delta+2*m+eta. Apply m>=M-S from section 1 and substitute S=K-E-waste. The resulting strengthening of the V57/V67 budget is
    E+m+Delta+waste+eta <= K.                       (V74)
No assumed ownership orientation, group size or pair slack is needed. The two new terms cannot be negative. They can be zero, so the inequality alone does not establish a universal violation.

### Rank-deficit transfer to the full block

Write X=A union B union W and L=K-E-m-Delta. For each foreign colour let t_k=r-alpha_k(X)>=0. The independent set extension from section 1 proves
    t_k<=s_k-alpha_k(W_k)<=s_k-n_k+e_k(W_k).
Consequently
    sum_k t_k <= S-M+m = L-waste-eta.
Thus near saturation of the old parallel budget forces simultaneous full independence rank in almost all foreign colours inside X. In particular at least R-(L-waste-eta) foreign colours have alpha_k(X)=r (when the bound is nonnegative). Every vertex outside X must see every such colour into X, since otherwise it extends an independent r-set. If L=0, all foreign colours have full rank in X, every foreign cross-colour graph on A,B is a matching, and every double sees distinct foreign labels across both private cliques.

More generally, for an exterior set Y use t_k as the individual independence capacities of the vertices missing k into X. The same weighted Turan argument gives, for M_X(Y) their summed common absence,
    M_X(Y)^2 <= (L-waste-eta)*(2*m(Y)+M_X(Y)).
This is a way to propagate a local parallel-group budget into the exterior of the block. The ordinary V68 exterior-contact inequality does not include this individual-colour information.

## 3. Deficit-one anchors: Hall compatibility and many-anchor edge reuse

If A,B both have size R and x outside them misses k into both, then every T subset A obeys
    |T| <= |N_k(T) intersect B|.
Indeed T together with B minus those neighbours and x is independent in colour k, hence has size <=r. Hall's theorem gives nu_k=R. The formal module proves the displayed Hall inequality itself, in a more general form allowing arbitrary independent exterior W and arbitrary anchor sizes.

For a disjoint family C_i of deficit-one G-cliques, let H_k be the graph on their indices, with an edge precisely when the k-cross graph has a perfect matching. Take W outside all these cliques. By V73, a pair x,y in W both missing k into C_i forces paint(x,y)=k. The set I_xy of anchors witnessing that same pair must be a clique of H_k (one exterior vertex already forces the pairwise Hall condition). Consequently
    sum_i sum_k n_ik*(n_ik-1)
      <= sum_(ordered x!=y in W, paint(x,y)!=G) omega(H_paint(x,y)).
Here n_ik counts vertices of W missing k into C_i. More precisely one may use the maximum weight of an anchor subset J for which alpha_k(union_(i in J) C_i)<=R, since that is required by the common outside vertex. Arbitrary nonnegative anchor weights are allowed in the multiplicity count. This controls reuse of one missing edge across multiple anchor bills; it does not assert that reuse is always forbidden.

## 4. Three-anchor matching consistency

Suppose x misses k into three disjoint deficit-one anchors A,B,C. All three cross-colour graphs have perfect matchings. Choose perfect matchings f_AB, f_AC and f_BC. Write e_AB,e_AC,e_BC for their actual cross k-edge counts. For any a in A whose k-degrees into B,C are both one, put b=f_AB(a), c=f_AC(a). Then bc must have colour k: otherwise (A minus {a}) union {x,b,c} is a k-independent (r+1)-set. Thus if f_BC(b)!=c, the forced edge bc is an extra edge beyond the selected B,C matching. Distinct a give distinct b and c. The number of positions with k-degree >1 into B is at most e_AB-R, and analogously for C. Hence
    |{a: f_BC(f_AB(a)) != f_AC(a)}|
      <= (e_AB-R)+(e_AC-R)+(e_BC-R).
In particular when all three cross graphs have exactly R k-edges, the three perfect matchings must compose consistently. This is an extra constraint beyond pairwise Hall saturation. Lean checks the actual forced edge on the three vertices (triangleForce), not the full global matching composition count.

## 5. Exact strictness diagnostic at 998

The companion hall_diagnostic.mjs constructs two R=997 cliques with cross colour (b-a mod R), and changes exactly three cells: (1,1) becomes G; (1,0) and (3,1) become colour 0. The exterior x sees G at one vertex of each anchor and all foreign colours except 0 exactly once in each anchor.

For colour 0 the cross graph has R+1=998 edges and no isolated vertices. The two left vertices {0,1} have only neighbour {0}, so there is no perfect matching; the diagonal except (1,1) is a matching of size 996. All other colours have full matching or lose one diagonal-shift edge, and every foreign colour is absent at at most one outside vertex of each anchor separately (including x). Thus every V73 deficit-one pair constraint for these two anchors separately holds, even if all outside subsets are considered. Yet x misses 0 into both, violating V74 Hall compatibility. This is a local coloured diagnostic, not a full-core witness or a hypothetical valid balanced colouring.

The underlying G graph (two R-cliques, one cross G-edge, and x with one G-neighbour in each) also obeys the old missing-pair quota on every subset. For a subset having a,b vertices in the cliques, write u=R-a,v=R-b. Without x its quota margin is at least R+uv-min(a,b)>=0. With x, the extra nonedges are at least a+b-2 and the quota increases by R, so the margin is at least uv+max(a,b)-2, nonnegative when max(a,b)>=2; otherwise the subset has size <=3 and the quota is trivial. There is no r-clique.

## 6. Status and remaining gate

The first V74 CI run 49884333979 audited 101 declarations. The final corrected run [49885352409](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49885352409) at c698b0584814830115f66f69ee90773c437d9e1b audited 107 declarations, including all twelve V74 declarations, without sorryAx. The initial extensions failed because a finite-sum distributivity lemma was not imported and `repeat` is reserved Lean syntax. Both were fixed by finite induction and renaming. The final axiom reports contain only propext, Classical.choice and Quot.sound (or subsets thereof). Konig's theorem, weighted Turan, the full rank-deficit transfer and matching composition count are written arguments; the Lean module does not claim an end-to-end formalization of all of them.

The new constraints apply to any actually coloured minimal core, but no proof forces a violation in every such core. In particular waste and repeat can vanish, and a common missing-colour witness to several anchors is not guaranteed by the existing deficit accounting. The universal core exclusion and unconditional cutoff 998 remain open in this work. No Comparator run on a terminal proof or submission to Tao is justified.

## 7. Additional written consequence: exterior coverage of matching components

For the rank-two block X of section 2, the old reserve L is exactly its hereditary quota surplus:
    m(X)=R*(|X|-r)+L.
This follows by adding n_A*n_B-E, the private-to-double nonedges R*|W|-Delta-2*m, and m itself. If r<=|X|<=2r, each foreign colour has at least |X|-r edges on X, since deleting one endpoint per edge gives an independent set. Equality requires the edges to form a matching: two edges sharing an endpoint could be covered at cost one instead of two. At most L foreign colours have more than |X|-r edges. Thus at least max(0,R-L) colours have a matching on X with r components (including s=2*r-|X| isolated vertices), and independence exactly r.

For any such colour k and any exterior k-independent set T, its k-neighbours in X must contain every vertex of at least |T| matching components. Otherwise an independent set in the remaining components of X, together with T, has size >r. In particular every exterior vertex sees either a k-isolated vertex in X or both endpoints of one matching edge; one edge to a non-isolated vertex does not suffice. For any exterior k-independent T, |N_k(T) intersect X| >= max(|T|, 2*|T|-s). This structural coverage condition is stronger than merely requiring that a vertex sees the colour somewhere in X. It gives a direct interface with V68's external contacts on near-saturated blocks. This deduction is written, not included in the audited Lean declarations. It does not show that an appropriate near-saturated block must exist in every minimal core.

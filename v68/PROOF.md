# V68 — near-balanced rank-two stability and an independent audit

Status: a new local structural result, not a proof of cutoff 998. Builds on V65–V67, the original hereditary nonedge quota and the no-full-r-clique hypothesis. No novelty or priority claim. V67's six kernel statements passed; their conclusions were conditional on the displayed graph hypotheses.

## 1. Rank-two stability without an assignment

Let G[X] have independence <=2, |X|=2r-s, r>=6, s>=0, and no r-clique. Suppose its nonedge count obeys the hereditary quota e(H)>=(r-1)(|X|-r), where H is the simple complement of G[X]. This is the original quota, not an extra assumed density threshold. Put R=r-1.

H is triangle-free. For every vertex v, its H-neighborhood is independent in H, hence a clique of G, so d_H(v)<=R. Define delta_v=R-d_H(v)>=0. Handshaking gives

    sum_v delta_v = R(2r-s)-2e(H) <= R*s.

In particular, if |X|>2r the quota and degree cap contradict one another immediately (write |X|=2r+q with q>0).

For each unordered edge uv of H define fee(uv)=delta_u+delta_v. Counting incidences gives exactly

    sum_(uv in E(H)) fee(uv) = sum_v delta_v*d_H(v) <= R^2*s.

If s^2<r, then s<r and e(H)>=R(r-s)>0. If every edge had fee>=s+1, the preceding inequalities would imply

    (s+1)R(r-s) <= R^2*s,

which is false because the left-minus-right difference is R(r-s^2)>0. Thus there is an actual missing pair uv with delta_u+delta_v<=s. Its H-neighborhoods A=N_H(u), B=N_H(v) are disjoint (triangle-free) and are cliques of G. Each has size at least R-s, and

    |X minus (A union B)| = 2-s+delta_u+delta_v <= 2.

This proves the announced two-clique cover. More generally, when 0<=s<r, averaging gives a pair with fee<=floor(R*s/(r-s)), yielding at most 2-s+floor(R*s/(r-s)) exceptional vertices. At r=998, the two-exception conclusion holds for every integer s from 0 through 31.

The Lean module formalizes the clique/disjointness and actual cover conclusion for an original two-support block, and separately the finite fee averaging implication with exact arithmetic. The graph incidence identities above are written proofs, not new kernel results in this module.

## 2. Rank-two zero surplus and a five-cycle restriction at slack one

For completeness the s=0 case is impossible. The quota forces H to be R-regular. A triangle-free nonbipartite graph has a shortest odd cycle C of length l>=5. Each vertex has at most two neighbors on C: for an exterior vertex with at least three, its cyclic neighbor gaps are all at least two by triangle-freeness, their sum is odd, and some odd gap is at most l-4, giving a shorter odd cycle through that vertex. Vertices of C have exactly two cycle neighbors since a chord produces a shorter odd cycle. Hence sum_(v in C)d_H(v)<=2|X|. But lR>=5R>4r=2|X| for r>=6, contradiction. Thus H is bipartite, with each part a clique of G and size <=R, which also contradicts |X|=2r. This reproves the rank-two balanced exclusion in the original quota setting without V56's general local scalar certificates.

If s=1, bipartiteness is still impossible. The same shortest-odd-cycle argument shows
    sum_(v in C)delta_v >= lR-2(2r-1).
Since sum delta<=R, we have (l-1)R<=4r-2, so l=5 for r>=6. More precisely sum_(v in C)delta_v>=r-3, so total slack outside C is at most 2. Also
    sum_(x in X)(2-|N_H(x) intersect C|) = 2|X|-sum_(v in C)d_H(v)<=2.
In particular, all but at most two vertices outside C have complement degree exactly R, and all but at most two vertices in X have two neighbors on the same induced five-cycle. These are simultaneous constraints (not necessarily the same two exceptional vertices). This structural consequence is written, not Lean-checked.

For a full pair-support block X=C_i union C_j union Z_ij the slack s=b_i+b_j-|Z_ij|. V58 ensures s>=0 in a minimal positive core of rank>2; the above proves s>=1, and classifies near-saturated pairs up to two exceptions whenever s^2<r. It does not imply that a near-saturated pair exists in every core or that these local covers agree on overlapping pairs. A new compatibility theorem would be needed to turn all such covers into a global contradiction.

## 3. Why this does not establish cutoff 998

The public ledger lists Sneiderman's reported 1760 bound, not 998. His release cutoff-1760 at 31bd462 adapts Tilley's 1900 proof, uses a three-deficit bound followed by a rank schedule, and reports a clean kernel replay. The 40 blocks and 279 rows are at scale 1/1760 (some seed covers at 1/1750), so they cannot be invoked unchanged for 998. We have not proved new exact covers at 1/998 or a substitute complete terminal graph theorem.

V68 advances the local structure of actual graphs and is compatible with V67's cut inequalities. It is not a universal payment theorem. The original coloring-to-frame reduction and general rank proofs still require an integrated formal proof. No Comparator replay for 998 and no new record submission are justified.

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

## 4. Align the new cliques to the original pivots

This is a further consequence of the actual cover, rather than a new assignment assumption. Let A,B be its two disjoint cliques and let t=|X minus (A union B)|<=2. For each of the two original disjoint private cliques C_i put p_i=|C_i intersect A|, q_i=|C_i intersect B|, c_i=|C_i minus (A union B)|, m_i=min(p_i,q_i), n_i=|C_i|. Let Delta_i be the sum of complement-degree slack over C_i intersect (A union B). For a vertex in C_i intersect A, every vertex in A and every vertex of C_i is a nonneighbor in H, so its H-degree is <=|B|-q_i+t. Hence its slack is >=q_i-t, since |B|<=R. The analogous bound on the other side is p_i-t. Summing yields
    Delta_i >= 2*p_i*q_i-t*(p_i+q_i) >= (p_i+q_i)*(m_i-t).
Also Delta_i>=0. If n_min=min(n_i,n_j)>t, it follows that
    (m_i-t)_+ + (m_j-t)_+ <= R*s/(n_min-t).
Here the degree slack sums are over disjoint subsets of X and their total is <=R*s. Thus
    m_i+m_j+c_i+c_j <= 3t+R*s/(n_min-t).
If the majority parts of both private cliques lay in the same one of A,B (ties can be decided arbitrarily), their combined sizes would fit in a clique of size <=R. Consequently
    n_i+n_j <= R+3t+R*s/(n_min-t).
If the strict opposite inequality holds, the original private cliques have opposite majority sides. Orient the nonexception doubles by those sides. Every such double misses at most m_i+c_i private vertices in its assigned original clique, and any two doubles assigned to the same side are adjacent. At most t double vertices are exceptions. The statement does not assert exact capacity or good costs for the exceptions.

In a minimal bounded-double core of rank h>=18, B<=R and all deficits >=1, we have n_i+n_j>=R+h. For r>=998, s<=5 and n_min>=r/2, the displayed alignment criterion holds since
    3t+R*s/(n_min-t) <= 6+5*(r-1)/(r/2-2) < 17 < h.
Thus the two original private cliques align oppositely and all but at most two doubles of this near-tight pair can be assigned with at most 14 private misses and no missing pairs among the nonexception doubles in each assigned group. Indeed m_i+c_i<=2t+R*s/(n_min-t)<15. This applies to mixed/heavy pairs as well as light pairs, subject to the stated private-size and slack hypotheses. The original concentration/rank theorem is not needed if one assumes the explicit rank h>=18.

This is not yet a universal cheap orientation: pair slack can exceed five, a private clique can be smaller than r/2, and locally aligned orientations may collectively overfill rows. Those cases and the global coloring-to-frame proof still require closure.

## 5. Joint cut expansion for every missing pair of a rank-two block

Take a full support block X=X_{i,j} of a smallest-rank frame. Write |X|=2r-s and use the complement H and slack delta above. For every H-edge uv, the pair {u,v} is support-tight by V65 (two independent vertices have at least two support labels and both lie in {i,j}). It dominates X, again by V65. V66 therefore forces at least s+1 distinct outside neighbors of {u,v}. For an exterior vertex w let S_w=N_G(w) intersect X, let a_u be the number of exterior neighbors of u, and let A_ext=sum_(u in X) a_u. Counting all H-edges touched by each S_w gives exactly
    (s+1)e(H) <= sum_(w outside X) (sum_(u in S_w)d_H(u)-e(H[S_w]))
               = R*A_ext - sum_(u in X) delta_u*a_u - sum_(w outside X)e(H[S_w]).
Using the original quota yields the new coupled inequality
    R*A_ext >= R(s+1)(r-s) + sum_u delta_u*a_u + sum_w e(H[S_w]).
Unlike summing external degree lower bounds, this deducts repeated contacts on both endpoints of a missing pair. It strengthens V67 section 3 from missing pairs of doubles alone to all missing pairs in the full block. It can be paired with the near-balanced clique cover to track the overlap of exterior contacts into its two sides.

This is a finite double-counting proof. No upper bound on the right-side penalty or on all crossing degrees has yet been obtained that forces a contradiction for every possible minimal core. The inequality is not a cutoff certificate.

## 6. Kernel verification

The corrected V68 CI run [49852540720](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49852540720) at commit efc5afadbb749b66da3e493536c21b2adb20ccb0 completed successfully. It checked the combined module with warnings as errors, audited 69 printed declarations, and rejected sorryAx. All seven V68 declarations passed; the actual graph cover is conditional on the selected pair, and the witness lemma is conditional on the counted edge cardinality and fee sum. The two graph-counting identities and sections 2, 4 and 5 are written mathematical arguments, not yet integrated kernel statements. The first run failed on a missing sum-order lemma, a deprecated tactic and an integer-cast mismatch; these were corrected. The global cutoff remains unproved.

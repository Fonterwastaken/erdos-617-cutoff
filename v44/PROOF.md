# V44 — Hall-compressed selectors, critical-hypergraph deletion, and a multi-colour incidence constraint

**Status:** written combinatorial arguments plus exact scalar certificates; no proof of the global cutoff 999. Graph proofs are not kernel-certified. We use the two-support frame and subset quota of Tilley (2026), DOI 10.5281/zenodo.25251931, the V41 Hall-deletion argument and V42 local rank obstruction. For critical hypergraphs we use Bollobas's set-pairs inequality (proved below in the needed form) and Tuza's 1985 order bound (DOI 10.1016/0095-8956(85)90043-7; formula also stated in Alan Lew, PhD thesis, p. 11, https://www.math.cmu.edu/~alanlew/files/theses/phd%20thesis.pdf). No priority claim is made.

## 1. Hall compression: at most two light representatives

Take the residual two-support frame at r>=999 with h pivots, independence <=h, private cliques C_j of size r-b_j, and D<=r doubles, D=1+sum b_j. Let I be a heavy label set of size K<=16 and all remaining labels be light. Assign each double to a supported row of minimum missed count. For all light b_j<=9, V43's capacity lemma gives o_j<=b_j assigned doubles. Let B_j=C_j union its owned doubles, t_j=b_j-o_j, and m_j be its internal missing-pair count. Let Y be the complement of the enlarged light rows. Every point in Y has at least one heavy support; light-light doubles were assigned to light. Exactly
  |Y|=Kr+1+sum_j t_j.

Delete at most t_j points of Y on behalf of each light row j, giving Y' of size >=Kr+1. If an independent S of size K+1 exists in Y', its heavy support family is Hall-deficient. Choose an inclusion-minimal deficient subfamily T. Write s=K+1. Then |T|<=s, and the heavy support union I(T) has size |T|-1 (otherwise remove one member). Each set in the family has size one or two. As proved in V41, there are at most two singleton members: in the connected multigraph of two-element sets, the union of a path between two singleton labels with the two singletons is deficient, so a third singleton contradicts minimality. Every vertex of T with a light support has singleton heavy support. Thus at most two distinct light labels are represented.

It suffices to find representatives from these at most two light private cliques missing all of T and mutually nonadjacent. Keep all untouched heavy and unrepresented light pivots. A private representative misses every pivot except its own, and T misses every untouched pivot. The resulting independent set has size h+1, contradiction. If each represented light row has a missed list of size at least ell>0 and the number of crossing edges between any two such lists is <ell^2, this extension exists. The pair quota gives E(C_i,C_j)<=(b_i-1)(b_j-1)+r-1. In particular with all light b<=b0<=9, ell=r/d (d=31 for b0<=7, d=30 otherwise) satisfies ell²>r-1+(b0-1)² for every r>=999, by the base value and positive derivative.

## 2. A unified deletion lemma for a light row

Fix one row B of size r-t, with m missing pairs, containing the private clique C of size r-b, b>=t. Write z=r-1. The subset quota on B union W, W outside B with cardinality w, gives
  E(B,W) <= m+zt+(1-t)w+binom(w,2).
No assertion of disjointness among the neighbour sets of W is needed.

(a) If t=0, for any T of size <=s we have at least
  r-b-m-s(s+1)/2
missed points in C, using the preceding bound with W=T. This improves the old separate bound for each vertex.

(b) If t=1, delete a maximum-degree vertex v of Y into B. For any T of size n<=s in the remainder, write A=E(B,T). Since deg(v,B)>=A/n, apply the quota to W=T union {v} to obtain
  A <= n/(n+1)*(m+z+binom(n+1,2))
    <= s/(s+1)*(m+z+binom(s+1,2)).
Thus the missed list in C has size at least r-b minus the last expression. If Y is empty, the claimed surplus is already impossible.

(c) If the number of demands of j (vertices of Y supported at j) is <=t, delete all demands. Then j is never represented; no list bound is needed.

(d) For general t>=2, let H be the hypergraph on Y whose nonempty edges are those independent minimal Hall-deficient sets T of size <=s that represent j and have missed list in C of size <ell. We prove that H has a transversal of size at most t under the scalar condition below.

If not, choose a minimal edge subfamily H0 with transversal number >t. Its transversal number is exactly t+1: after deleting any edge a t-transversal exists, and one additional point hits that edge. For each edge T_i choose a witness A_i of size <=t disjoint from T_i and hitting every other edge. Pad T_i and A_i to sizes s and t with private dummy points. The resulting pairs remain disjoint within each pair and cross-intersect across pairs. In a uniform random ordering of their union, events "all points of T_i precede all points of A_i" are disjoint: two such events would force opposite ordering of a point in T_i intersect A_j and a point in T_j intersect A_i. Each event has probability 1/binom(s+t,t). Consequently M=binom(s+t,t) bounds the number p of edges.

Write W=union T_i. Its size w<=s*p. For any one witness A_i, at least p-1 incidences lie in its at most t points, so w<=(s-1)*p+t+1. Finally, padding each hyperedge to size s by private dummy vertices preserves the critical transversal number (replace any dummy in a transversal with a genuine point of its edge). Tuza's bound for an s-uniform (t+1)-critical hypergraph gives w<binom(s+t,s-1)+binom(s+t-1,s-1). Thus
  Wmax=min(s*M,(s-1)*M+t+1,binom(s+t,s-1)+binom(s+t-1,s-1)-1).

For each c in C, its neighbours in W hit all bad sets except those whose missed list contains c. Adding one point from each missed edge gives a transversal. Hence deg(c,W)+#missed_edges(c)>=t+1. Summing over c yields
  E(C,W) >= (t+1)*(r-b)-sum_i |missedList(T_i)|
          > (t+1)*(r-b)-M*ell.
Since E(C,W)<=E(B,W), convexity in w of the quota upper bound contradicts this if
  (t+1)*(r-b)-M*ell > m+zt+max(0,(1-t)*Wmax+binom(Wmax,2)).
A transversal of size <=t therefore exists. Delete it. Every remaining independent minimal deficient T representing this row has list size >=ell.

This argument deals with arbitrary configurations of bad sets, rather than only deleting high-degree vertices. Its budget is exactly t, not O(t*s).

## 3. Exact conditional selectors

For light b<=9, V43 proves o<=b and min missed count of a double assigned to that row at most 1+sqrt((b-1)*(r-2)+1). At b=1 it is at most 2. For b>=2 choose a rational c_b with c_b²*999²>=(b-1)*997+1 and 2*c_b²*999>=b-1; then sqrt((b-1)*(r-2)+1)<=c_b*r uniformly for r>=999. Bound m by o*(1+c_b*r)+binom(o,2), or 2o+binom(o,2) for b=1.

All conditions in (a),(b),(d), after fixing s,b,t,M,Wmax,d and the root majorant, are strict affine inequalities in r. Verify at r=999 and that the slope is nonnegative. The crossing bound is quadratic; verify at r=999 and that the derivative is positive. The attached exact Python and Lean scalar checks establish the following complete families:
- K<=9, b<=1, all t.
- K<=3, b<=2, all t.
- K<=2, b<=3, all t.
- K<=7, b<=2, t<=1 or demands<=t.
- K<=5, b<=3, t<=1 or demands<=t.
- K<=3, b<=4, t<=2 or demands<=t.
- K<=2, b<=4, t<=3 or demands<=t.
- K<=16, b<=8, t=0 or demands<=t.
- K<=12, b<=9, t=0 or demands<=t.

In each case remove the union of the local deletion sets (the union size is at most the sum of budgets), apply section 1 to prove alpha(Y')<=K, and restrict to Kr+1 original vertices. V42's local rank-16 theorem contradicts this. The graph result is conditional on V42's written graph proof. The code only verifies numerical premises, not the graph proof. This does not establish that an arbitrary counterexample satisfies any of the nine selector families.

## 4. A genuinely multi-colour necessary condition

Return to an original balanced colouring on r²+1 vertices. For r>=999, choose a full monochromatic r-clique P of colour c0 by Tilley's Proposition 3 / Lemma 2. For every other colour j, the original support count into P is one or two (pivots count themselves), because every outside vertex must see all r-1 colours other than c0 into P. At most one other colour can be repeated at a given vertex. Let D_j be the number of doubles, b_{ji} the private deficits, f_j the number of full private rows. Then
  sum_j D_j <= r(r-1)+1,
  sum_i b_{ji}=D_j-1.
Unlike the preceding residual selector, no bound D_j<=r is needed here.

For every j there is a deficit at least 26. Otherwise assign each double to minimum missed support; if one support is full, the full-clique exchange argument gives a complete attachment to the other (which cannot be full). If both positive deficits are <=25, the shifted integer bound (x_i-1)(x_k-1)<=(b_i-1)(b_k-1)+1 shows min miss <=25 (both >=26 would give 625>577). If a row received b+1 doubles, the r+1 points consisting of it and those doubles would have at most (b+1)*25+binom(b+1,2)<=975<r-1 nonedges. Thus each row receives at most b doubles, contradicting D_j=1+sum b_{ji}. In particular D_j>=27, and because all r-f_j other deficits are positive, max b<=D_j-r+f_j. So
  f_j>=r+26-D_j,
  sum_j f_j>=26(r-1)-1.

Call j good if f_j>=3. For any non-good j, D_j>=r+24. With g good colours,
  (r-3)g >= 24(r-1)-1 >24(r-3),
so g>=25. Summing f_j over good colours gives at least 24(r-1)+49 full private cliques, since each non-good colour contributes at most two.

By V41's Hall deletion theorem (which does not require D_j<=r), deleting all f_j full private cliques of any good colour reduces its independence bound to r-f_j. Every full monochromatic clique in another colour must therefore intersect every one of these deleted cliques: otherwise at most f_j-1 of its r vertices disappear (two different-coloured cliques share at most one point), leaving an independent set of at least r-f_j+1 in the reduced graph. This proves an all-colour intersection constraint, not just a one-colour subset quota.

At r=999 there are at least 25 good colours and at least 24,001 full private cliques in them. Every such clique meets every full clique of any different colour. This is a new necessary structure for a hypothetical counterexample; it is not shown to be impossible.

## 5. Remaining global gap

The following support-count configuration is a diagnostic only, not a graph realization or a counterexample to the conjecture. At r=999 take h=21 residual pivots with deficits 350, twelve 32's and eight 33's, total 998. Make a cyclic multigraph of doubles: from each pivot i to the next put b_i parallel undirected edges, and add one extra edge between the first two pivots. D=999. Any proper nonempty label subset loses at least one outgoing block of >=32 edges, so its internal double count is strictly less than its total deficit. No small tight region can be contracted; the sole positive-surplus region has rank 21, beyond V42. Every row has deficit >9, so none of the new light selector conditions applies if K<=16. Its three largest deficits sum to 416, even above the published seed fraction at 999. Adding 978 isolated full original rows gives r labels and is compatible with the elementary full-row count. This does not assert compatibility with the actual graph constraints or the multi-colour incidence theorem. It pinpoints why the count and scalar checks alone cannot close the global proof.

No global uniform theorem at 999 has been written or verified. Do not send a new record claim to Tao.

## 6. Componentwise selector — no bound on total number of heavy labels

The bound K on the number of heavy labels in sections 1–3 can be replaced by a bound K0 on the maximum component size of the heavy support multigraph, whose edges are the doubles with both supports heavy. This extension is exact.

After the light assignment every vertex of Y has nonempty heavy support, which lies in exactly one heavy component. Partition Y and Y' into the corresponding sets Y_A and Y'_A, where A ranges over the components. Use the same light-row deletions as before, but in the bad-set hypergraph use all independent minimal Hall-deficient families with at most K0+1 points. The proof of section 2 does not depend on the total number of heavy labels or on which component a bad family belongs to.

If |Y'_A|>r|A| for some A of size <=K0<=16, then alpha(G[Y'_A])<=|A|. Otherwise an independent set of |A|+1 points admits a minimal deficient family T of size <=K0+1 within A; at most two light labels are represented; the chosen missed-list and crossing bounds allow the same extension to h+1 independent points in the original graph. All original heavy pivots outside I(T) can be retained even if some were removed from Y' during budgeted deletion: they are nonadjacent to T and to every private light representative. Apply V42 to the original induced set of r|A|+1 points to obtain a contradiction.

If every heavy component has size <=K0, the surplus identity |Y'|>=r*|I|+1 ensures that some component is positive. Thus each of the nine scalar families suffices with maximum heavy component size instead of total heavy rank. More generally the reduction rules out any positive component with size <=K0 satisfying the same light extension conditions.

This extension does not eliminate the cyclic obstruction in section 5: it has a single heavy component of size 21, all of whose deficits exceed the selector's light thresholds. Proving that every original colouring has a suitable bounded component or deriving a new geometric constraint that destroys the remaining large components is still necessary. The global cutoff remains open.

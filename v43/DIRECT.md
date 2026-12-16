# V43B — a direct selector for up to five heavy labels in a unit-deficit light frame

**Scope:** written graph proof; uses the rank-local obstruction from V42 (itself a written graph proof with exact scalar certificates, not yet fully formalized). The scalar/size calculations below are checked separately in Lean. No global cutoff claim.

## Direct extension with a vertex deletion budget

Take a two-support frame with r>=999, h pivots and alpha<=h, positive deficits and D<=r. Choose a set I of K heavy labels with 1<=K<=5, and suppose every light label j not in I has deficit b_j=1. Assign each double to a supported row of minimum missed count. A light row receives o_j<=1 doubles (section 2 of PROOF.md); if saturated its enlarged row B_j=C_j union O_j has r vertices and at most two nonedges. Let Y be the complement of the enlarged light rows. Every vertex of Y has at most one light support (light-light doubles were assigned to light), and
  |Y|=Kr+1+U,
where U is the number of unsaturated light rows (o_j=0).

For any saturated light j, an exterior vertex v has at most three G-neighbours in B_j: the r+1 set B_j union {v} has at least r-1 nonedges, but B_j has at most two. Thus it has at most three neighbours in C_j as well.

For each unsaturated light j, choose one vertex v_j in Y of maximum degree into C_j, with ties arbitrary. Delete all chosen vertices from Y, giving Y', with |Y'|>=Kr+1. This is a genuine deletion from the original graph; no marks or edge augmentation. We show alpha(G[Y'])<=K.

Otherwise take an independent S of s=K+1<=6 vertices in Y'. At most s light rows are represented (have a pivot in the support of a vertex of S). For each unrepresented light row keep its original pivot. For each represented j seek a representative in C_j nonadjacent to all of S.

A saturated row has at least r-1-3s such candidates. For an unsaturated row write d=max_{v in Y} deg(v,C_j)=deg(v_j,C_j). Since v_j is not in S, the subset quota on C_j union S union {v_j} gives
  sum_{v in S} deg(v,C_j)+d <= r-1+binom(s+1,2).
Indeed there are (s+1)(r-1) cross pairs and at most binom(s+1,2) other nonedges, whereas the quota is s(r-1). Also sum_{v in S} deg(v,C_j)<=s*d. Taking the minimum of these two bounds, and maximizing over d, yields
  sum_{v in S} deg(v,C_j)<=s/(s+1)*(r-1+binom(s+1,2)).
Thus the number of candidates in an unsaturated row is at least (r-1)/(s+1)-s²/2. Both types have at least
  L=(r-1)/7-18
candidates (for the saturated row r-1-18>=L).

For any two represented light rows j,k the total crossing edges are <=r-1, by the pair quota in PROOF.md with b_j=b_k=1. Choosing independently a uniform candidate from each row, the probability of some crossing edge is at most binom(s,2)*(r-1)/L² <=15*(r-1)/L²<1. The final strict inequality holds at r=999 by exact arithmetic; for z=r-1>=998, the derivative of (z/7-18)²-15z equals 2z/49-36/7-15>0. Hence simultaneous nonadjacent representatives exist. They miss all unrepresented pivots because private vertices have only their own original support. Unrepresented pivots miss S by definition. Together with S, these representatives give h+1 independent vertices in the original graph, contradiction.

So alpha(G[Y'])<=K and |Y'|>=Kr+1. Restrict to exactly Kr+1 vertices and apply V42's local obstruction for K<=5 (for K=1 or 2 only the elementary clique/pair arguments are needed). This eliminates all such frames.

## More general conditional form

For arbitrary small K and light deficits b_j, suppose minimum-miss assignment uses o_j<=b_j, put t_j=b_j-o_j and |Y|=Kr+1+sum t_j. For each light row select at most t_j vertices of Y to delete. If after deletion every independent S of K+1 vertices in the remainder has missed lists in all its represented light private cliques whose sizes L_j are positive and satisfy
  sum_{i<j represented} E(C_i,C_j)/(L_i L_j)<1,
the same simultaneous transversal argument gives an original induced obstruction of rank K. This gives a precise graph-dependent target for extending the selector beyond unit deficits.

The preceding proof for b=1 uses only one deletion per unsaturated row, without bounding the number of its demands or assuming a small heavy sender. It therefore bypasses the artificial enlargement used in Tilley section 5.2 for this class. For six or more heavy rows, or non-unit light deficits, this particular uniform numerical certificate is not established.

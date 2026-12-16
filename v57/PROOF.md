# V57 — genuine support-block augmentation without cheap row ownership

**Status: no global cutoff 998.** We replace the row-wise cheap-allocation obligation of V56 by a different, explicit finite optimization problem. This is a new conditional selector interface; it does not prove that the interface succeeds on every frame. It uses the two-support frame and hereditary quota of Tilley (DOI 10.5281/zenodo.25251931), V47 local positive rank 17, V56 balanced rigidity at rank 16 and V56's formal Hall compression. The local graph arguments are still written proofs, not fully kernel-certified. No priority claim.

## 1. Stronger quota for parallel double groups; correction to V56 diagnostic

Let C_i,C_j be distinct private cliques of sizes r-b_i,r-b_j. Let E_ij count their cross edges and let Z be any set of w doubles supported exactly on i,j. Write x_v,y_v for their missing counts into the two private cliques and m_Z for the missing pairs within Z. The original nonedge quota on C_i union C_j union Z gives exactly
  (r-1)w - sum_{v in Z}(x_v+y_v)
      <= K_ij-E_ij+m_Z,
  K_ij=(b_i-1)(b_j-1)+r-1.
This follows by expanding the nonedge count: the cross nonedges between the private cliques are (r-b_i)(r-b_j)-E_ij, and the remaining nonedges are the two miss lists per double and m_Z.

The missing-pair graph on Z is triangle-free, since three mutually independent doubles with supports i,j replace two pivots. Mantel yields m_Z<=floor(w²/4). Also E_ij>=max_v x_v*y_v by the pivot exchange for a single double. Hence a group of w doubles all satisfying x_v+y_v<=sigma and x_v*y_v>=p obeys
  (r-1-sigma)w <= K_ij-p+floor(w²/4).
This holds for EVERY subcollection Z, not only the complete parallel group. In the strict light Hall frame w<=b_i+b_j-1, so if r-1-sigma-(b_i+b_j-1)/4>0, the resulting linear bound is
  w <= (K_ij-p)/(r-1-sigma-(b_i+b_j-1)/4).

**Correction:** the V56 numerical example with 47 parallel doubles, b_i=b_j=46, and costs (20,100) satisfies the old restricted list of numerical conditions but violates this stronger necessary condition. At r=998, K_ij=3022, E_ij>=2000 and 47*(997-120)=41219>3022-2000+floor(47²/4)=1574. In fact at most ONE such double is possible in that support group: 2*(997-120)>3022-2000+1, and the strict Hall upper bound w<=91 makes the quadratic left-minus-right increasing for w in [2,91]. We do not present the old example as a possible graph realization. The new inequality does not automatically bound the total number of forced allocations from many distinct support pairs.

A useful threshold form: suppose c>=2 and every chosen double has both misses >=c. The shifted product bound (x-1)(y-1)<=P=(b_i-1)(b_j-1)+1 implies x+y<=c+1+P/(c-1) (put the smaller miss between c and 1+sqrt(P), and use that t+P/t decreases for t<=sqrt(P)). Also xy>=c². Therefore the same group-size bound applies with sigma=c+1+P/(c-1), p=c² whenever the denominator is positive. If (c-1)²>P then there are no such doubles. This is an exact way to count ambiguous doubles, rather than charging the worst miss to every double.

## 2. Bypass the row assignment entirely

In a residual two-support frame, let H be the set of heavy labels with K=|H|<=17 and L its complement. Write X_J for all original vertices with every support in J, for any label set J contained in L. Let B_J=sum b_i and D_J count doubles with both supports in J. Then
  |X_J|=r|J|-B_J+D_J.
Put t=B_L-D_L, nonnegative by V56. Define Y as all original vertices with at least one heavy support. No ownership assignment is used. Then |Y|=Kr+1+t.

Take any Z subset Y of size <=t. If the original local theorem V47 is applicable, Y\Z contains an independent set S of K+1 vertices. Its heavy support family is deficient; choose a minimal deficient subfamily T and let U be its union of heavy supports. Then |T|=|U|+1, and its represented light labels F have size <=2 by the now-formal V56 Hall compression. If F is empty, the untouched pivots give a contradiction immediately.

For any nonempty J subset L containing F, define the genuine available pool
  Q(T,J)={v in X_J : v has no neighbour in T}.
It is disjoint from T because each vertex of T has a heavy support. Its vertices have only supports in J. If Q contains an independent set R of size at least |J|, then T union R union all pivots outside U union J is independent and has at least h+1 points. This is a direct graph extension, not an augmented graph. It does NOT require R to be one vertex per row: any independent set of the correct cardinality suffices.

In particular it suffices to find J with 1<=|J|<=18 and
  |Q(T,J)| > (|J|-1)r.
For |J|=1 this is nonemptiness. For |J|>=2 V47 applied to a subset of Q of size (|J|-1)r+1 gives the required independent R. If the residue contains no full r-clique, V56 balanced rigidity strengthens this to
  |Q(T,J)| >= (|J|-1)r   for 2<=|J|<=17:
equality and no independent |J|-set would partition Q into full r-cliques, impossible. These statements use the original graph and its local theorem, not a modified graph.

## 3. Exact optimization interface

For a fixed T, let n_i count private vertices of C_i adjacent to at least one vertex of T. Give light label i the weight w_i=b_i+n_i. Let z_ij count surviving doubles supported on i,j, i.e. those missing all of T. For any J subset L the exact identity is
  |Q(T,J)|=r|J|-W_T(J),
  W_T(J)=sum_{i in J}w_i-sum_{i<j in J}z_ij.
The sufficient augmentation test becomes W_T(J)<r for 1<=|J|<=18; with no full clique it also accepts W_T(J)=r for 2<=|J|<=17.

Unlike V53/V56, no saturated row or minimum-miss capacity assignment is needed. The test can exploit other light labels and surviving light-light doubles, even if both private candidate lists are small. For a bad independent T every such J must fail the test. This is a new family of exact necessary inequalities on the actual graph.

Minimize W_T(J) subject to F subset J, first without the cardinality constraint. This is a minimum s-t cut: a node for each light label with arc to sink of capacity w_i; a node for each positive z_ij with arc from source of capacity z_ij and arcs to both endpoints of capacity INF; a source arc of capacity INF for each mandatory label. INF exceeds the sum of all finite capacities. Optional bans use label-to-sink INF arcs. In a finite optimum every internal edge-node is selected, because that decreases cut cost without violating constraints. The cut value equals total z plus W_T(J). This is the standard maximum-closure reduction, proved here by its cut identity.

For the bounded problem |J|<=k (k=17 or18), the attached exact branch-and-bound computes the unrestricted minimum in a search node. If its selected J is too large, branch by banning one of its nonmandatory labels: any feasible bounded J must exclude at least one of those labels. Prune when the unrestricted optimum cannot improve the incumbent. This terminates because each child adds a ban; the unrestricted optima are rigorous lower bounds. It is an exact algorithm, not claimed polynomial-time for the cardinality-constrained problem. Tested against enumeration on seeded synthetic integer-weight multigraphs.

By V56 strict Hall, every nonempty light subset J has W_T(J)>=B_J-D_J>=1. Therefore no minimum needs any component of the original light-light support graph disjoint from F: deleting such a portion reduces W_T and does not increase cardinality. Since |F|<=2, it suffices to search the union of at most two original light components. This gives a potentially substantial reduction of the search space.

## 4. What the universal theorem would still need

Let the obstruction hypergraph on Y have as edges independent minimal heavy-Hall-deficient families T for which the block optimization fails for every eligible J. The new condition uses true original adjacency, surviving doubles and the exact local rank bound. Any such T in an actual counterexample is obstructed, by section 2. If the hypergraph has a transversal of at most t=B_L-D_L vertices, deleting it leaves at least Kr+1 original vertices; any independent (K+1)-set gives a minimal T which is not an obstruction, contradicting section 2. Thus the following would complete the selector route:
  prove transversal number <= B_L-D_L for every relevant frame.
We have NOT proved this inequality. Neither the parallel-group bound nor Hall's cardinality theorem alone implies it. The optimization also has no access to a hypothetical actual balanced colouring, so synthetic tests cannot establish universal coverage.

The new theorem isolates the remaining obligation without the artificial requirement of a cheap ownership orientation. It does not show existence of suitable T-deletions, or prove an unconditional global cutoff. Full graph formalization, including V47/V56 local rigidity and V53 concentration, is still outstanding. Do not send a new global record claim to Tao.

## 5. Formalization scope

V56's Hall and balanced-scalar jobs both completed successfully at run 49774835915. V57 Lean proves the generalized pivot extension with a larger support set U union J, the graph-level conditional local-pool augmentation bound, and the group-quota algebra and exact numerical correction. The local rank theorem is an explicit hypothesis, not a new axiom. The pool-size identity and cut arithmetic are checked separately; the optimization implementation is tested against exact enumeration. No statement Erdos617.uniform at 998 is asserted.

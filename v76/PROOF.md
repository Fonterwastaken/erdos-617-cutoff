# V76 — long replacement chains and the unit-deficit star forest

Status: a new global rank restriction and exclusion of one exact escaping profile from V75. NOT a proof of cutoff 998. Uses the original Tilley/Sneiderman frame, the induced minimum-rank reduction V66–V72, V65's shifted product, and the arbitrary one-pivot anchor deletion principle in V75. No novelty or priority claim.

## 1. Setting and arbitrary anchor deletion

Let G be the selected colour in a minimum positive-rank bounded-double induced core, with h independent pivots p_i, |V|=hr+1, every vertex with one or two supports, D<=r doubles, no r-clique, and all original hereditary foreign-colour quotas. Write C_i for private cliques of size r-b_i, b_i>=1, B=sum b_i=D-1. Let H be the support multigraph on the h labels: one edge per double between its two distinct supports. A unit label has b_i=1. Write l for the number of unit labels and k=h-l for the number of nonunit labels.

For every label i, the incident double count is at least b_i+1. This follows directly by applying V66 to the pivot singleton (its closed neighborhood consists of C_i and its incident doubles), or from minimal excess on the complement of i.

As proved in writing in V75, if A is any r-set containing at most one pivot, there is a maximum independent h-set T disjoint from A: otherwise remove A, retain all other pivots and obtain a smaller rank (or an immediate rank-zero contradiction). Supports only shrink, the double cap and all original colouring conditions persist. For the uses below A=C_i union Z, where Z has b_i nonpivot vertices disjoint from C_i. No assumption that Z consists of assigned doubles is needed.

Write m for the number of G-nonedges in A. Every exterior vertex x has at most m+1 G-neighbours in A: the original missing-edge quota on A union {x} gives
    m+r-deg_G(x,A) >= r-1.
This uses the actual inherited quota, not an independence-cap assumption on arbitrary graphs.

## 2. A tight replacement must be long

Suppose U is a set of pivot labels containing i, and S is an independent set disjoint from A, |S|=|U|, with every support in U. Pad S with all original pivots outside U. This is a maximum independent h-set and is disjoint from A. It therefore dominates every vertex of A. The untouched pivots have no G-neighbour in C_i, and can dominate at most |Z|=b_i vertices of A altogether. Every vertex of S dominates at most m+1 vertices of A. Consequently
    r <= (m+1)*|U| + b_i.                         (1)
V76.replacementBound and privateAnchorBound formalize this graph argument, including the independent padding and the union of actual neighborhoods. The contact cap is an explicit hypothesis, justified above from the quota.

In particular, when r > 2*(m+1)+b_i, every double w with supports {i,j}, w outside Z, must be complete to C_j if Z is disjoint from C_j. Otherwise a private y in C_j missing w gives the tight replacement S={w,y}, U={i,j}, and violates (1). V76.otherDoubleComplete proves precisely this statement.

There is always a tight replacement whose label set is the sequence of distinct labels on a single directed path, possibly ending with a return to a visited label. To see this, choose the exterior maximum independent T from section 1. Every subfamily S of T has at least |S| supports in its union, by V65 pivot exchange. Hall's theorem assigns different labels to all members of T. Since |T|=h, this is a bijection. Write x_j for the vertex assigned to j. For a double x_j draw an arrow j to its other support; if x_j is private there is no arrow. Start at i and follow arrows until a private vertex is assigned or the next label was already visited. Finiteness ensures termination. Let U be exactly the visited labels, and S={x_j:j in U}. The label sequence has no repeats, S is independent, disjoint from A, and |S|=|U|. Every support of S belongs to U, including the final arrow (if any). Thus (1) applies to THIS path, not just to the whole core. Each consecutive pair is an edge of H.

This path extraction uses no random orientation of the doubles. It uses a Hall assignment of an actual independent set. The formal module checks the tight-replacement bound; the finite path extraction is a written argument.

## 3. Every unit-unit support component is a star

Take a double v between unit labels i,j. Its private missed counts x,y are positive, since completing either r-1 clique would create an r-clique. V65's shifted product says (x-1)*(y-1)<=1, hence at least one missed count is <=2. Choose that endpoint i. The anchor A=C_i union {v} has exactly r vertices, exactly one pivot, and m=x<=2 missing pairs.

If another double w incident with i has unit alternate j', then w is outside A and, by section 2, complete to C_(j'), because r>=998>2*(2+1)+1=7. But C_(j') union {w} would be an r-clique. Contradiction. Thus i has precisely one incident unit-unit double.

Every unit-unit edge therefore has at least one endpoint of unit-subgraph degree one, counting multiplicity. There can be no parallel unit-unit edges. There can also be no edge between two vertices of degree at least two. Every connected component of the induced multigraph on unit labels is consequently an isolated vertex, an isolated edge, or a star with at least two leaves.

Any simple path in H can pass through at most three consecutive unit labels, since the unit-only components are stars. If the path has u labels, and there are k nonunit labels in the entire graph, then
    u <= 3*(k+1)+k = 4*k+3.
Apply (1) to the anchor of the chosen unit-unit double and the actual replacement path of section 2:
    r <= 3*(4*k+3)+1 = 12*k+10.                  (2)
Thus if r>12*k+10 there are NO unit-unit doubles. In that case every unit label has at least two distinct incident doubles to nonunit labels. Each such double is counted at just one unit endpoint, so D>=2*l.

This establishes the uniform alternative
    D>=2*l OR r<=12*k+10.
At r=998, if k<=82 then l<=499. This uses all possible support arrangements, not a min-miss ownership assumption. The exact support-graph witness from V75 with one 362, three 36s and 527 ones has l=527, k=4, B=997; it is now excluded as a realizable minimal core, since D>=1054 contradicts D<=998. In V75 this integer profile avoided all 40 original public gates even if their arithmetic validity was optimistically assumed. The profile was never a graph counterexample.

## 4. A new GLOBAL rank cap for every core

Let z count isolated unit vertices, p isolated unit edges, c nontrivial unit stars, d total leaves of nontrivial stars. Then
    l=z+2*p+d+c, d>=2*c.
Every isolated unit vertex requires at least two mixed doubles, each vertex of an isolated edge at least one mixed double, and every nontrivial star leaf at least one mixed double. Mixed doubles counted this way are distinct (each has just one unit endpoint). There are p+d unit-unit doubles. Thus
    D>=2*z+3*p+2*d.
Combining gives 3*D>=4*l. Since each nonunit deficit is at least two, B>=l+2*k=2*h-l. Therefore
    8*h+4 <= 4*B+4*l+4 <= 7*D <= 7*r,
or
    h <= floor((7*r-4)/8).                      (3)
For r=998 this gives h<=872, improving the V71/V72 initial rank ceiling r-26=972. This inequality is unconditional within the stated actual minimal-core class, uniform in r>=998, and does not rely on V53's written concentration estimate. It is not a cutoff for the original colouring.

## 5. Stronger miss bounds when the nonunit part is sparse

When r>12*k+10, unit-unit edges are absent. A simple replacement path contains at most k nonunit labels, and at most k+1 unit labels, so |U|<=2*k+1.

For ANY unit label i and ANY nonpivot x outside C_i, take A=C_i union {x}, irrespective of x's support. If m=|C_i minus N_G(x)|, (1) and the actual path imply
    r <= (m+1)*(2*k+1)+1.
Hence m>=ceil((r-1)/(2*k+1))-1. At r=998,k=4 this requires at least 110 missed private neighbours for every such vertex. In particular every double touching a unit label, when this lower bound is at least 3, misses at most one vertex into its other private clique by V65's shifted product. This is a genuine necessary structural condition even for profiles having l<=r/2.

## 6. Exact coverage audit and scope

The new V76 exclusions do NOT repair the public 1760 arithmetic, nor do they cover every escaping profile. The rank-20 witness from V75's exact DP has deficits (362,36,36,36, fifteen 33s,32), sum 997 and no unit labels. It still passes the new scalar rank and unit-count restrictions; this is not a graph realization or a claim that it passes every earlier inequality. The older rank-20 diagnostic (180,95,90,40, sixteen 37s) likewise has no unit labels, so V76's unit-specific restrictions do not touch it. These cases are the remaining concrete targets, not a proof of their realizability.

The first V76 CI [49891130383](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49891130383) audited 120 declarations successfully, all seven new lemmas with no sorryAx. The subsequent extension adds Hall representatives, the star incidence and rank arithmetic, and uniform sparse-nonunit exclusions; check its own workflow before claiming the audit passed. The full classification of the unit support graph, arbitrary anchor deletion, path extraction, and integration into the V70 original-colouring statement are still written deductions, not a complete kernel proof. No Comparator run on a terminal proof or new record submission is justified.

Exact integer recheck of all 40 gates: each of the three displayed profiles has zero applicable gates. The 531-label profile fails the V76 sparse-nonunit alternative (1054>998 and 58<998); the two 20-label profiles satisfy the V76 rank, unit-count and sparse-nonunit scalar tests. In particular the optimistic rank-gate threshold 435 at r=998 remains sharp for the scalar relaxation augmented only with these V76 tests, since the rank-20 witness still has top-three sum 434. This is not a claim about feasibility of the actual graph constraints.

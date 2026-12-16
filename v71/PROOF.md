# V71 — direct initial seed and complete written reduction to bounded-double minimal core

Status: partial progress toward cutoff 998. No terminal contradiction. Reuses V41C full-private-row Hall deletion (already present in this repository and the public E617 research notes), V56 Hall compression, V65 pivot exchange, V66 deletion, and the public Tilley/Sneiderman graph reduction pinned in V70. The elementary initial seed below avoids depending on the large V49 routing certificates for this reduction.

## 1. An elementary seed at r>=998

Start with the exact original Frame in V70: r independent pivots, r^2+1 vertices, one or two supports per vertex, D<=r doubles, private cliques C_i of size r-b_i, b_i>=0, B=sum b_i=D-1<=r-1. Retain the hereditary quota m(X)>=(r-1)(|X|-r) on missing unordered pairs.

If a private row is full (b_i=0), every exterior vertex sees at most one vertex of it, by the quota on the row plus that vertex. For a double v supported on i,j, it therefore misses r-1 vertices of C_i. If v misses even one vertex y of C_j, all r-1 missed vertices of C_i must be adjacent to y: otherwise v,y and a missed vertex in C_i are an independent triple supported on only two labels, violating V65. This contradicts the outside-contact cap. Thus v is complete to C_j, and j cannot also be full. This argument uses actual missed lists, not an upper bound on the entire cross-edge count.

Suppose every deficit is <=25. Assign each double to a supported row of minimum missed count. When both deficits are positive, V65.shiftedQuota implies
    (x-1)(y-1)<=(b_i-1)(b_j-1)+1<=577.
Both x,y>=26 would give a product >=625. Hence the assigned miss is <=25. When one row is full the preceding absorption argument gives assigned miss zero into the other, nonfull row. No full row receives a double.

If some row of deficit b<=25 receives at least b+1 doubles, take precisely b+1 of them together with its private clique. This is a set of r+1 vertices. Its missing pairs number at most
    25(b+1)+b(b+1)/2 <= 975 < r-1.
This contradicts the quota. Every row thus receives at most b_i doubles, which would give D<=B, contradicting D=B+1.

Consequently some b_i>=26. If f counts original full private rows, the other r-f-1 nonfull rows each cost at least one deficit. Thus B>=26+r-f-1; since B<=r-1, f>=26. This is enough for the V41C first deletion without a numerical routing theorem.

## 2. First deletion: Hall argument (V41C, restated for integration)

Let F be the set of all f original full private rows, h=r-f. Remove their private vertices, keeping all doubles. The original quota implies every outsider has at most one neighbor in any full clique; hence cross edges between distinct full rows are a matching. No double has both supports in F, by section 1. Thus every surviving vertex has at least one retained support, at most two.

Suppose an independent S of h+1 vertices survives. For T subset S let I(T) be its retained support union and F(T) its deleted support union. If |I(T)|<|T| and |T|+|F(T)|<=r, then choose one private representative from every row in F(T) nonadjacent to T and to previous representatives: each row starts with at least r-|T| candidates, and each previously chosen vertex forbids at most one. Adjoin all original pivots outside I(T) union F(T). The resulting independent set has size r+|T|-|I(T)|>r, contradiction.

Every proper T subset S satisfies |T|<=h=r-f, so it is nondeficient. Thus S is an inclusion-minimal Hall-deficient family of retained supports. Moreover F(S)=F, since if |F(S)|<=f-1, the same extension applies even to S. Every vertex of S has at most one deleted support; every deleted support is represented by a double with singleton retained support. At least f>=26 distinct singleton members are therefore present. This contradicts V56.atMostTwoSingletons, which applies to a minimal deficient family of nonempty supports of size at most two.

The remaining graph has hr+1 vertices and independence exactly h (the retained pivots are independent); each remaining vertex has one or two retained supports and the double count has not increased. Its subset quotas are unchanged. Necessarily h>0, since h=0 would leave one vertex and no support, impossible.

## 3. Repeated deletion of arbitrary full cliques

Now h<r. If the current graph contains any full r-clique Q, then removing Q lowers independence from h to h-1. Otherwise an independent h-set outside Q would forbid at most h<r vertices of Q, since each outsider has at most one neighbor in it; a remaining vertex of Q extends the independent set. This is V71.fullCliqueDrop.

Q contains at most one current pivot, since the pivots are independent. It must contain at least one, or all h pivots would survive and violate the rank drop. Remove that one pivot as well. Every remaining vertex has at least one retained support: otherwise it would extend the retained independent (h-1)-set, contradiction. Supports only shrink, so the double count never increases. The new order is (h-1)r+1 and all hereditary quotas persist.

Iterate until there is no r-clique. The rank strictly decreases, and rank zero with one vertex is impossible. We now have a bounded-double frame with h<r, no full clique (not merely no full private row), exact deficit accounting, and all original hereditary quotas. The private cliques are automatic by V65.

## 4. Minimality without an edge-budget hypothesis

Among all such bounded-double frames at the fixed r choose one of minimum positive rank h. This class uses hereditary quotas and the no-full-clique condition, not an unproved bound on the total edges of the original least-color graph. In particular it inherits all the original subset quotas, including the stronger tangents when required, since every deletion is an induced restriction.

For a nonempty independent support-tight set T, if |N[T]|<=r|T|, V66 constructs a residual frame with smaller rank, exactly sized by trimming outside vertices while retaining the untouched pivots. It preserves support counts <=2, the double cap D<=r, hereditary quotas and no full clique. This contradicts minimality. Thus the V66 expansion and all subsequent V67--V69 consequences apply in the same actual graph as the bounded-double condition.

This is a full written reduction from V70's upstream Frame to the minimal core used by the local research, not a proof of absence of that core. It does not import the incompatible least-color global edge-budget hypothesis.

## 5. Formalization and remaining gate

CoreReduction.lean checks the finite graph proof of full-clique rank drop and the scalar initial seed, including the shifted-product, small-row overfill and sum-capacity contradictions. The initial full-row Hall extension argument above still needs to be connected in Lean to the upstream Frame representation; its key combinatorial lemma V56.atMostTwoSingletons is already kernel-checked. The first-deletion proof is inherited, not a novelty claim. The V70 bridge is conditional on the terminal exclusion.

A universal contradiction for the resulting minimal core has not been found. In particular the V69 weighted-transversal inequality has not been shown to be violated by every hypothetical core. No unconditional cutoff 998 or Comparator verification exists.

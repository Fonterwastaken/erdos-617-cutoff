# V41C — Hall-deficient supports and deletion of any three full private rows

Status: written graph proofs, exact finite checks, scalar routing certificates already kernel-checked on the parent branch. No proof of the global cutoff 999. Novelty has not been independently reviewed.

## The deletion theorem (strengthens V41 section 1)

Let G have an independent pivot set P of size h0 and alpha(G)<=h0, and let every vertex have one or two original supports (closed-neighbour pivots). The private cliques C_i consist of vertices with sole support i. In the balanced-colouring setting each C_i has size at most r; every vertex outside a full r-clique has at most one neighbour in it. Suppose F is any collection of f>=3 full private rows. Put h=h0-f. Delete these f cliques (not the doubles supported on them). Then the remaining induced graph has alpha<=h, provided h0<=r. Its surviving pivots have one or two supports per surviving vertex. In the usual application, a graph of size h0*r+1 becomes one of size h*r+1.

No double can have both supports full: otherwise its two missed sets (each of size r-1) would have to be completely joined, by replacing the two pivots, while cross edges between full cliques form a matching. Thus every surviving vertex has at least one retained support, and every vertex that lost a full support now has exactly one retained support.

Suppose S is independent of size h+1 in the remaining graph. For a subset T of S, let I(T) be its retained support union and F(T) its deleted support union. If |I(T)|<|T| and |T|<=r-|F(T)|, we can extend T to an independent set larger than h0 in the original graph. Indeed each row in F(T) has at least r-|T| candidates missing all of T; its cross edges to any other deleted full row form a matching. Greedily choose one representative in each row in F(T). Keep all h0-|I(T)|-|F(T)| untouched original pivots. The representatives are private to their own pivots, so compatible with untouched pivots. The resulting independent set has size h0+|T|-|I(T)|.

For every proper subset T of S we have |T|<=h<=r-f<=r-|F(T)|, so its retained support union has size at least |T|. But the full family S is deficient, since it has h+1 elements and at most h retained labels. Further, F(S) must equal F: if |F(S)|<=f-1, then |S|=h+1<=r-f+1<=r-|F(S)|, yielding the same contradiction. Thus S contains at least f>=3 vertices with singleton retained support, one for each deleted support.

Here is the elementary combinatorial obstruction. A finite inclusion-minimal Hall-deficient family of nonempty sets of size at most two has at most two singleton members (multiplicities allowed). Represent the two-element sets as edges of a multigraph on the union of all labels, and singleton members as marked vertices. If the graph is disconnected, some component's members outnumber its vertices; this gives a proper deficient subfamily, impossible. Hence it is connected. If there are three singleton members, take any two. If they mark the same vertex they are already a proper deficient subfamily. Otherwise take a simple path between them. The path edges plus those two singleton members outnumber their union by one, and omit the third singleton. Contradiction. Equivalently a connected graph on h labels needs at least h-1 nonloop edges and the family has only h+1 members.

Applying this obstruction contradicts the f singleton members of S. Therefore alpha of the remaining graph is at most h. No three-deficit seed is needed.

After deletion the surviving pivots have h members. Every sole-support class is automatically a clique (exchange its pivot for any two nonadjacent members). It is exactly the original retained private clique enlarged by doubles whose other support was deleted. Each such clique has at most r vertices. If t doubles lost a full support, D becomes D-t and total integer deficit becomes D-t-1. Thus the enlarged classes are exactly the cost-free absorption from V41, now proved compatible with a reduced graph without any large-f hypothesis.

The theorem iterates: delete all full rows whenever at least three remain, recompute sole-support classes, and repeat. All subset quotas persist by induced restriction. The process terminates with at most two full rows. Let F_total be the number of deleted rows and t_total the total absorbed count. With h=r-F_total and D'<=r-t_total, the final graph has total deficit D'-1. If its largest deficit is b_max, at least h-2 rows are positive, so h<=D'-b_max+2 (the inequality is immediate also if h<=2). Therefore F_total>=t_total+b_max-2.

## Consequence at 999 from the independent routing certificate

V41B proves (graph proof plus exact scalar certificate) that the original graph has b_max>0.108(r-1). The total deficit is <=r-1, so the number of full rows satisfies f>=b_max: the other positive deficits cost at least one each. In particular at r=999 there are at least 108 full rows and the deletion theorem applies unconditionally in the hypothetical counterexample, without Tilley's unavailable 0.413 seed at 999. The iterative core has F_total>=t_total+106 at r=999. Its residual double count must exceed 0.194(r-1) by V41B. These are structural restrictions, not a contradiction for all residual cores.

## Two-row local obstruction

For r>=4, no induced set of 2r+1 vertices in a hypothetical balanced colouring can have independence number <=2 in G. The complement H of G on that set is triangle-free and has independence number <=r (since G has clique cap r), so it is not bipartite. Each of the r-1 other colours has at least r+2 edges there: deleting one endpoint of each edge otherwise leaves an independent r+1 set; if there are exactly r+1 edges, two share an endpoint because 2(r+1)>2r+1, giving a vertex cover of at most r and the same contradiction. Thus e(H)>=(r-1)(r+2)=r^2+r-2.

For the upper bound, take a shortest odd cycle of length 2s+1>=5 in H. It is chordless; every outside vertex has at most s neighbours on the cycle (triangle-freeness). Mantel on the remaining 2(r-s) vertices gives at most (r-s)^2 edges. Hence e(H)<=2s+1+2s(r-s)+(r-s)^2=r^2-s^2+2s+1<=r^2+1, contradiction for r>=4.

For any pivot subset I, the induced graph on vertices all of whose current supports lie in I has alpha<=|I|, by keeping the other pivots. Its size is r|I|-sum_{i in I}b_i+D_I, where D_I is the number of doubles with both supports in I. Thus every pair I obeys D_I<=sum b_i, and every support component with positive excess has at least three labels.

## Capacity theorem for all light-light doubles

In fact for every subset I with all b_i/(r-1)<=.108, D_I<=sum b_i. If not, keep exactly sum b_i+1 of its internal doubles along with all private cliques of I. This induced graph has |I|r+1 vertices, independence at most |I|, the same subset quota and full-clique outside degree condition. Its double count is at most the original D<=r, so eD<=1.002. Apply V41B (the routing proof applies to any h<=r with these hypotheses) to contradict the assumed bound on its largest deficit. This does not depend on the 326 rank rectangles.

Consequently, for any set of light pivots with deficits <=.108(r-1), every internal double can be assigned to one of its two light supports with capacity b_i, rather than floor(Pi*b_i). To see this, form the bipartite graph between doubles and b_i distinct slots at each support. For any collection of doubles with support union I, its cardinality is <=D_I<=sum b_i, so Hall's theorem gives the assignment.

Important limitation: the assignment need not minimize missed mass, and it can assign a double to its worse support. The next mathematical task is a cost-controlled version of this capacity theorem. It must not be used to replace Pi by 1 in the old arithmetic until that extra condition is proved.

## Addendum: finish the recursive deletion one row at a time

Once the first Hall deletion has reduced the independence bound to h<r, any full r-clique C in the residual graph can be deleted while decreasing the bound from h to h-1. Otherwise an independent set S of h vertices outside C blocks at most h vertices of C (each outsider has at most one neighbour in a full clique), so a vertex of C extends S to h+1.

In particular, after the initial deletion of at least three full private rows, every newly full private row can be removed individually, even if only one or two remain. Its former doubles survive as sole-support vertices; the new independence bound guarantees the enlarged sole-support classes are cliques. The process terminates with no full private row, unless it has already contradicted the local rank-twelve theorem. With h=r-F_total, residual double count D', and maximum deficit b_max, all h deficits are now positive. Thus D'-1>=b_max+h-1, and
  F_total >= t_total+b_max.
The final core satisfies the independent routing theorem of V41B since D'<=r and all its support and quota hypotheses persist. At r=999 this yields F_total>=t_total+108 and D'>=194. V41D further gives h>=13. This is stronger than the earlier estimate F_total>=t_total+106, but does not force h<=12.
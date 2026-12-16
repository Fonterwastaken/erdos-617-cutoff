# V66 — support-tight deletion and minimal-rank expansion

**Status: a new usable reduction of the bounded-double graph problem, not the global cutoff.** This uses only actual adjacency, the original independent pivots and inherited hereditary conditions. No claim of priority for the deletion idea. The original coloring-to-frame reduction and final exclusion remain separate.

Let G be a hypothetical no-full-r-clique induced frame on hr+1 vertices, with maximum independent pivot set I of h vertices, every vertex having one or two original supports (counting a pivot as its own support), and at most r double-supported vertices. The hereditary original foreign-colour quota is retained on every induced subset.

Choose a frame of smallest possible rank h among induced subgraphs of the original graph having these properties (the pivot set is part of the choice). Suppose T is a nonempty independent set whose support union U has cardinality |T|. Such a set is called support-tight. It includes a single private vertex, or any independent transversal of private cliques on a label subset U.

## Deletion lemma

Delete the closed neighborhood N[T]. All pivots outside U survive, since no vertex of T is equal or adjacent to them. Any independent set in the residue can be joined to T, so its cardinality is at most h-|T|. The surviving pivots show equality.

Every remaining vertex has a support outside U. Otherwise that vertex, T, and the untouched pivots would form an independent (h+1)-set. Relative to the remaining pivots the new support set is the old support set minus U. It has size one or two; a surviving vertex with two new supports was already a double. Hence the number of doubles cannot increase. This argument does not require the least-colour edge budget, a min-miss assignment, or a saturated ownership orientation.

If |N[T]|<=r|T|, the residue has at least (h-|T|)r+1 vertices. Retain the untouched pivots and trim arbitrary other vertices to exactly that order. The independence cap, no-full-clique condition, hereditary quota and double-count bound all persist. If h-|T|=0 this is already impossible (the residue is nonempty but has independence zero); otherwise it is a smaller-rank frame. Thus in a smallest-rank frame,

    |N[T]| >= r|T|+1

for every nonempty support-tight independent T.

The Lean module proves untouched-pivot survival, nonempty surviving supports, the residual rank bound, monotonicity of double count, and existence of the exactly sized smaller frame. The final minimal-rank argument is the displayed written deduction, rather than a claim that the resulting minimal frame is impossible.

## Consequences for real private-clique contacts

Every private vertex has degree >=r (take |T|=1). Let C_j have size n_j=r-b_j and J be a nonempty label subset. Every independent private transversal T choosing one point in each C_j for j in J is support-tight. Its closed neighborhood contains the entire union of these cliques, so the number of distinct exterior neighbors must be at least B_J+1, B_J=sum b_j.

This supplies a new simultaneous codegree constraint, without assuming any costed assignment. Choose independent uniform random representatives x_j in the private cliques (choices are independent random variables, not necessarily an independent graph set). For v outside their union write a_vj=deg(v,C_j)/n_j. The expected number of exterior vertices touched by the selected representatives is exactly

    sum_{v outside union C_j} [1-prod_{j in J}(1-a_vj)].

By the union bound the probability that the chosen representatives are independent in G is at least max(0,1-sum_{j<k in J} E(C_j,C_k)/(n_j n_k)). The expansion condition on the independent outcomes therefore implies

    sum_v [1-prod_j(1-a_vj)]
       >= (B_J+1) max(0,1-sum_{j<k} E(C_j,C_k)/(n_j n_k)).

In particular for two cliques the left side is
    sum_v (a_vi+a_vj-a_vi*a_vj),
so the overlap of their exterior neighborhoods is subtracted, unlike the usual separate degree upper bounds. The exact identities for the two-clique average are elementary; this is a written necessary inequality, not a proof of impossibility. For a large J the union-bound term may be zero, so it cannot be claimed to solve all cases.

## Limits

The new expansion constraint must be used together with the original hereditary quotas or another structural argument to eliminate minimal-rank frames. We do not know that every such frame violates it, or that it forces any V62/V63 payment criterion. A full theorem at 998 and its Comparator replay are still missing. V64's Hall theorem by itself does not give a new proper-cut contradiction, as audited in V65. Do not send a new global record claim to Tao.

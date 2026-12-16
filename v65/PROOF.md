# V65 — actual pivot-exchange kernel and audit of the cutoff gap

**Status: no proof of cutoff 998.** This module formalizes the original graph exchange arguments that the V41–V64 arithmetic used. It is not a new scalar-family claim.

## 1. Scope of the actual graph lemma

For a finite simple undirected graph, fix an injective independent pivot family of size h and assume the independence number is at most h. A vertex's support is the set of pivots equal or adjacent to it. Then:

* Every independent set T with all its supports in U has |T|<=|U|: adjoin all untouched pivots.
* All vertices with the same sole support j form a genuine clique.
* Define the missed list M_j(T) to be all vertices with sole support j, outside T and with no edges from T. If j lies in U and |U|<=|T|, this list is empty.
* For different j,k in U, if |U|<=|T|+1, the lists M_j(T),M_k(T) are completely joined. Otherwise two nonadjacent representatives and the untouched pivots give a larger independent set.
* Thus their cardinality product equals their cross-edge count, and is bounded by the cross-edge quota on the corresponding private cliques.

Taking T={x,y} a missing pair in an assigned row i gives the genuine one- and two-alternate routing lemma (U={i,j} or {i,j,k}). Taking T={v} a double with supports {i,j} gives the complete join of its two missed lists. On C_i union C_j union {v}, the quota is
  (r-1)(r-a-b+1) <= (r-a)(r-b)-c+x+y,
where a,b are integer private deficits, c the cross-edge count, and x,y the two miss counts. Since xy<=c, this gives the shifted product
  (x-1)(y-1) <= (a-1)(b-1)+1.
The actual quota remains a graph-to-colouring premise; its algebra and the independence-exchange kernel are separately proved. Nothing here assumes cheap assignment, or a particular support size for T.

## 2. Adversarial audit of V64

For a receiver j let E_j be the number of eligible pairs. If K_j is a sampling-certified integer capacity then S_j>=min(K_j,E_j): simply choose that many eligible pairs, without requiring any simultaneous routing. Consequently truncating K_j to E_j leaves the maximum flow unchanged and makes sum K_j<=sum S_j=M-(r-1). The all-label cut then necessarily has overload at least r-1. Thus the V64 cut theorem is correct as a necessary condition under its hypotheses, but by itself it cannot show a new restriction on a hypothetical graph. It does NOT prove the existence of a proper overloaded cut. This corrects the interpretation of the earlier V64 report. A valid next contradiction must independently exclude even the all-label overload using additional graph structure. Re-running the max-flow solver cannot supply that argument.

## 3. Completion status

V64's original workflow had an Option injection error and an empty-set lemma-name error. These were fixed, as was the final strict-linter error. The new V65 workflow runs the graph exchange module with the same pinned Lean/mathlib as V56/V57/V59 and audits every printed theorem's axioms. The earlier conditional arithmetic modules do not prove the entire original graph theorem.

On 16 Dec 2026 the public ledger https://teorth.github.io/optimizationproblems/constants/101a.html lists 1760*, reported by Sneiderman on 15 Dec. This is not a verified 998 result. The target final theorem must quantify every r>=998 and every edge colouring of K_(r^2+1), with an independent (r+1)-set in one colour, without any extra frame, cost, or cutoff premise. The terminal graph exclusion and an end-to-end formal proof of that statement are missing. No valid Comparator replay or new record submission to Tao is possible at this point.

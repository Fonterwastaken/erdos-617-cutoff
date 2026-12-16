# V48 — exact anchor packing and minimum-cut normalization

**Status: no new uniform cutoff.** This is a new conditional route to combining the least-colour edge budget with a bounded number of two-supported exceptions. Written graph arguments, exact synthetic algorithm tests and separate scalar kernel checks. No priority claim. Prior context: https://erdosproblems.ai/wiki/research/erdos_617/critical_component_reduction and https://erdosproblems.ai/wiki/research/erdos_617/budgeted_independent_partners. V47B's scalar CI passed; the full inherited graph proofs have not been independently formalized.

## 1. Anchor packing inequality in the same critical residue

After simultaneous critical pruning, take a good colour j, delete all its c_j full components, and let G be its residue, h=r-c_j, n=hr+1, alpha(G)=h. Define its edge surplus
  Delta=e(G)-[h*binom(r,2)+r].
This is nonnegative by the integer complementary Turan bound. For a nongood colour use c_j=0, h=r. If j is a least critical colour, Delta<=r(r-1)/2, by the total edge budget. This is a statement about one actual graph, not separate normalizations.

Take a different good colour i with c=c_i full components. Each such line meets every full j-component exactly once, and its intersection with G is an independent h-set A_t. These sets are disjoint. Let R be the rest of G, with |R|=h(r-c)+1. Every vertex outside any A_t sees one or two points of A_t in colour j; this follows from the full line and the absence of j-edges leaving a j-component. Put D_t=sum of degrees in A_t minus (n-h), i.e. its two-support count.

Write
  X=sum_{s<t}(e(A_s,A_t)-h),
  Y=sum_t(e(A_t,R)-|R|),
  Z=e(R)-[h*binom(r-c,2)+(r-c)].
All three are nonnegative: maximum independence implies each outside vertex meets each A_t; the last is Turan. Direct expansion gives the exact identities
  Delta=X+Y+Z,  sum_t D_t=2X+Y.
In particular sum_t D_t<=2(Delta-Z), and X<=Delta-Z.
If r-c>=2, the residual R lies outside c isolated full i-components, so every i-independent set there has size <=r-c. Thus omega(G[R])<=r-c. The Turan extremizer at |R|=h(r-c)+1 would contain a clique of size r-c+1; equality is impossible. Hence Z>=1. The stronger Brouwer non-partite Turan theorem used in V42 gives Z>=r-c-1 when h>=2 and r-c>=2, since the complement is K_{h+1}-free, non-h-partite and has the displayed order. The elementary Z>=1 suffices for most of this note.

Consequences in the SAME least-colour residue:
- Some A_t has D_t<=r if 2Delta<c(r+1)+2Z (integers).
- If c>=2, some pair A_s,A_t has at most floor((Delta-Z)/binom(c,2)) extra edges above h.
- Every pair of disjoint maximum independent h-sets has a perfect matching between them, by Hall: a deficient subset of one together with the non-neighbours in the other would form an independent (h+1)-set.

For r=998, Delta<=497503. If c>=706, there is a pair with at most one extra edge, since 706*705>497503. If c=980, the stronger Z>=17 and Delta<=489526 suffice for an anchor with D<=998. The maximum least-colour allowance is still 7977 edges larger than that sufficient value; we do NOT claim the condition automatically holds. Neither the catalogue nor V47 forces c>=706 in a foreign colour.

## 2. Optimize over all mixtures of two matched anchors

Let A=(a_1,...,a_h), B=(b_1,...,b_h) be two disjoint maximum independent sets with one/two support for all vertices outside each of them. Order B by a perfect matching, so a_i b_i is an edge. A mixed anchor chooses exactly one endpoint per matched pair. Let x_i=1 mean choose a_i, and 0 mean choose b_i.

Any extra cross edge a_i b_j, i!=j, enforces x_i=>x_j for independence. Let T be the set of indices incident with these extra edges. If there are k extra edges, |T|<=2k. Enumerate orientations on T respecting the implications. Once fixed, all free indices are incident only to their own matching edge among the anchors.

For an outside vertex v (not in A or B), a matched pair with both endpoints adjacent to v contributes exactly one support, whichever orientation is chosen. After fixing T, let base be the number of selected fixed neighbours plus the number of free such forced pairs. The remaining free neighbours are single endpoints, with at most one A-side and at most one B-side neighbour. Proof of the last assertion: if any matched pair has both endpoints adjacent to v, it consumes one of each of the at most two original neighbours on either side. Otherwise, v must have an A-neighbour and a B-neighbour among indices in T: if it had no A-neighbour there, select all A on T (independent), and choose non-neighbours on free pairs (possible since no forced pair); this would produce an independent h-set missing v, impossible. Similarly for B. Also base>=1 for every admissible fixed assignment: if base=0, choose non-neighbours on every free pair, contradicting alpha(G)=h.

If base>2 reject the branch. If base=2 forbid selection of every remaining free neighbour, giving unit constraints. If base=1 and two free extras exist, one is a_p and the other b_q; forbid selecting both, exactly the implication x_p=>x_q. If at most one extra exists, impose no further constraint. For unselected vertices of A union B with index in T, their support is determined by the fixed assignment; check it lies in [1,2]. Other unselected endpoints have exactly one support. Thus these unit and implication constraints are necessary AND sufficient for the mixed anchor to be independent and two-supported.

For every feasible mixed anchor I,
  D(I)=sum_{v in I} degree_G(v)-(n-h).
Indeed its degree sum counts edges from I to its complement, and each outside vertex contributes one plus its double indicator. Hence minimizing D is minimizing the sum of costs of selected endpoints. This is an exact minimum s-t cut problem for each fixed branch:
- source -> index i, capacity degree(b_i);
- index i -> sink, capacity degree(a_i);
- implication i=>j, arc i->j of capacity INF;
- fixed/unit x_i=1 or 0, respectively source->i or i->sink of capacity INF.
Take INF>sum_i max(degree(a_i),degree(b_i)). Source-side indices choose A. A finite feasible cut has exactly the desired cost; cut capacities >=INF mean infeasibility. Minimize over branches. All-A and all-B are feasible, so an optimum exists and is no worse than either. Complexity is at most 2^(2k) polynomial min-cuts, with one min-cut when k=0 and at most four branches when k=1. The matching can be found by a standard bipartite matching algorithm.

This retains the entire graph and its edge budget. The mixed anchor need not itself come from a full line, but two-support and original hereditary quotas still hold, which is all the frame proofs need. If the optimum is <=r, this supplies the common bounded-exception/least-budget normalization for that particular residue. It is not guaranteed to be <=r.

## 3. Exact tests and limits

The attached verifier uses integral max flow and compares to exhaustive enumeration. Synthetic test graphs have a certified partition into h cliques (so alpha<=h) and independent A, B (so alpha=h). It also includes a C5 example without a forced matched pair and a strict improvement example D(A)=D(B)=2, D(opt)=1. No synthetic fixture is a purported balanced colouring or a counterexample to Erdős 617.

The global coverage remains missing: existing component counts do not guarantee a sufficiently large c in a foreign colour; even with a small-extra pair, its optimum D need not be <=r from the available inequalities; finally the V46/V47 terminal routing hypotheses do not follow from D<=r and the least-colour edge budget alone. A full theorem at 998/999 is absent. Do not send a new global cutoff claim to Tao.

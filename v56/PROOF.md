# V56 — strict Hall allocation and exact obstruction to the remaining selector

**Status: no global cutoff 998.** We separate capacity allocation from the missing simultaneous extension theorem. The new results use the written V49 and V47 graph arguments, and the original balanced-colouring quota of Tilley (DOI 10.5281/zenodo.25251931). The finite Hall theorem is standard and already formalized in Mathlib.Combinatorics.Hall.Finite. No priority claim. Full graph formalization remains incomplete.

## 1. Strict capacity for every light subset (not just individual rows)

Work with a residual two-support frame with r>=998, h independent pivots, hr+1 vertices, D<=r doubles, D=1+sum b_i, and no r-clique in the residue. The latter is true after deleting all full components of a good critical colour, as in V47B. Let I be a nonempty label subset, all of whose normalized private deficits b_i/(r-1) are <=.1135. Write B_I=sum_{i in I} b_i and D_I for doubles with both supports in I.

**Claim: D_I < B_I.** If D_I>=B_I, retain all private cliques C_i for i in I and exactly B_I internal doubles. This is an induced set X of |I|r vertices, with independence <=|I|, by retaining all untouched original pivots. It has the same two-support structure and hereditary quotas, and total normalized deficit <=1, normalized double mass <=1.002. If there are no doubles, the private cliques already yield a full r-clique. Otherwise apply the ordinary V49 certificate (B=1.002,a=.1135) to this zero-surplus frame. Its proof uses the budget bounds, not positivity of the surplus, until the final sum. In the zero-surplus frame sum m_i=sum s_i, while routing has sum c_i=sum m_i. The strict scalar inequalities in V49 imply s_i>c_i when c_i>0 (the reserve optimization is explicitly strict, as in V42 section 4), and s_i>=0 otherwise. Therefore all c_i=m_i=s_i=0. Each assigned row is a clique of size r, a contradiction. This proves strict Hall capacity, conditional on the inherited graph proof of V49. It holds in particular for the desired light threshold .047 and every larger r, without a rank bound or saturation assumption.

Let L be the set of light labels. Assign every light-light double to a supported light row with at most b_i owners. This is now always possible: create b_i distinct slots at label i; each internal double is allowed all slots at either support. For any collection A of doubles let I be the union of their supports. Its cardinality is at most D_I<=B_I, which is exactly the number of allowed slots in their union. Hall's marriage theorem gives the assignment. All mixed doubles may be assigned heavy; then no light row owns a mixed double. This assignment is NOT necessarily minimum-miss, and the V53 saturated bounds for minimum-miss ownership cannot simply be reused. That quality issue is precisely the remaining obstruction.

Moreover, in each connected component of the light-light support multigraph reserve one slot at any prescribed label (all b_i>=1). For a nonempty subset I, its intersections with distinct components are disjoint, and D_I is the sum of their internal double counts. Applying strict Hall to each nonempty intersection shows D_I<=B_I-number of intersected components. Reducing the capacity by one at the chosen label of each component therefore still satisfies Hall. More generally, an arbitrary set of reserved slots is feasible exactly when every label subset has sufficient remaining capacity (necessity by counting, sufficiency by Hall).

This is a cost-free existence theorem in the sense of cardinality only. It guarantees positive slack, not small nonedge cost.

## 2. A new balanced-block rigidity theorem at rank 16

In V42, the zero-surplus case X of size kr and alpha<=k has potential deficit <=k(k-1)/r. For k<=16 the greedy pivot excess budget satisfies A_actual<=256 since
  257-257²/(4*998)>240.
Apply the V47 support-class routing and five-resource certificate with K=16,A=256, Q=2,...,16. The exact verifier adapted from V47 checks 1920 intervals, each with a rational mixture of two resources. The same proof now gives s_j>c_j whenever c_j>0, as follows directly from the strict dual inequality and z>0. With sum(m_i-s_i)=0, every m_i=s_i=0 and the rows partition X into k r-cliques. The case without multi-support vertices is immediate. The zero-surplus rank-17 variant works for greedy Q<=7 with A=293 because
  294-294²/(4*998)>272.
It is conditional on the greedy support bound, not on the original two-support frame. The checker verifies 768 additional intervals. The graph argument inherits V47 and V42; the certificates do not constitute a complete Lean graph theorem.

Consequence: in a critical residue with no full clique, every nonempty support subset I of size at most 16 satisfies D_I<B_I, irrespective of individual deficits. For size 17, the positive-surplus local theorem only gives D_I<=B_I without an extra hypothesis. This strengthens the earlier cost-zero contraction rank 15 to 16.

In particular, take K<=16 heavy labels H, and let T_L=B_L-D_L, M the number of mixed doubles. Since D_H<=B_H-1 and D=D_H+D_L+M=B_H+B_L+1,
  M>=T_L+2.
For K=17 we obtain M>=T_L+1. Thus the naive strategy of assigning all light-light doubles and deleting every mixed demand cannot succeed in any surviving frame: at least two demands (one for rank 17) must be handled by the actual extension lemma. This is not a counterexample to the conjecture, but an exact obstruction to the delete-all strategy.

## 3. Minimal Hall deficiency and a graph-level extension interface

Let Y be the complement of the enlarged light rows after a capacity assignment, with all light-light doubles assigned light and all mixed doubles assigned heavy. Its size is Kr+1+T_L. Delete at most T_L vertices, by any method. In any surviving set Y' of at least Kr+1 vertices, if K<=17 the original local theorem V47 forces an independent set S of K+1 vertices (restrict to exactly Kr+1 first). Each has one or two original supports and at least one heavy support. The heavy support family is Hall-deficient. Choose an inclusion-minimal deficient subfamily T and let U be its union of heavy supports.

There is a short direct proof of Hall compression, not requiring a classification of paths or cycles. Minimality gives |U|=|T|-1, since deleting any member leaves a nondeficient family. Every label in U belongs to at least two members, since otherwise deleting its unique member also deletes that label and leaves a deficient family. Counting incidences yields
  2(|T|-1)<=sum_{v in T}|heavySupp(v)|<=2|T|-number of singleton heavy supports.
Thus there are at most two singleton heavy supports. As every represented light label comes from such a singleton (and each singleton has at most one light support), the union of represented light labels has size at most two. If there are zero light labels, adding untouched heavy and light pivots already contradicts alpha<=h. If one, any private representative nonadjacent to T gives the contradiction. If two, it suffices to find nonadjacent representatives in both missed lists. Their disjoint support and T's supports ensure compatibility with the untouched pivots. The formal module uses finite sets and Mathlib's standard Hall theorem, and proves the capacity implication and minimal-Hall compression by double counting. The final extension cardinal identity is a separate core Lean theorem. It does NOT prove that suitable representatives exist in every frame.

At r=998, b_i<=46 and |T|<=18. The crossing bound is at most (46-1)^2+997=3022<55². Therefore if both represented lists contain at least 55 points (or the sole list is nonempty), the extension exists. For a saturated row B_i of size r with m_i missing pairs, the subset quota gives
  |C_i\N(T)| >= r-b_i-m_i-|T|(|T|+1)/2.
Consequently any bad saturated row with a list of size <=54 has m_i>=998-46-171-54=727. All saturated rows with m_i<=726 are safe at this r. This bound is independent of the assignment algorithm, and it remains valid with the actual b_i and |T| for each instance. For a general uniform r, use the integer threshold ell=floor sqrt((bmax-1)^2+r-1)+1; the sufficient inequality is m_i<=r-bmax-171-ell.

The remaining cases are unsaturated rows with more demands than their deletion budget, or saturated rows with large missing-pair cost. The strict Hall theorem guarantees capacity but supplies no uniform bound on these two quantities. In particular with b=46, the crude min-miss bound for light-light ownership alone is b²+binom(b,2)=3151, far larger than 726. For larger r, b can scale proportionally to r. It is not justified to assume that a capacitated assignment inherits any cheap assignment property.

## 4. Gate

V53's rank bridge and all 3015 scalar leaves passed Lean and fresh replay. V56 extends the graph interface and the balanced rigidity certificates. It does not show existence of budgeted deletions and good representatives simultaneously for every two-support frame at light threshold .047. No global proof at 998 has been obtained; no Comparator or new submission to Tao is justified.

## 5. Formal graph extension interface

The Lean theorem extendPivots uses a finite pivot-label type, an injective pivot map, and the actual adjacency relation. It proves that an independent T and a compatible independent representative set R, disjoint from T and supported only on labels touched by T, can be joined to all untouched pivots. The resulting independent set has more vertices than the original pivot set whenever the touched support union has fewer elements than T+R. This is an actual graph-level conditional theorem, not just a scalar identity. Its representative-set hypothesis is exactly the missing universal extension theorem. It does not assert existence of R without that hypothesis.

## 6. The precise cheap-allocation obstruction

Let x be a proposed upper bound for missing neighbours of an owned light-light double in its assigned private clique. Suppose each internal light-light double has at least one eligible support (miss count <=x). Restrict its slot set to eligible supports. The capacity theorem applied to these smaller sets gives an exact iff: failure occurs iff a nonempty label subset I contains more forced-or-internal doubles than its total slot capacity B_I. Indeed every internal double is counted, and an external-support double is counted precisely when its other support is not eligible. Write F_I for this last boundary count; failure means
  D_I+F_I>B_I.
By strict unrestricted Hall, D_I<B_I, hence F_I>=B_I-D_I+1>=2. Thus a proof of cheap allocation must exploit actual geometry across this boundary; strict Hall alone is insufficient.

For a concrete numerical diagnostic at r=998, take two light labels each with deficit 46, and 47 doubles supported on both. Give each double miss costs 20 and 100 at the two supports, respectively. All unrestricted subset capacities are strict: for the pair 47<92 and for a singleton 0<46. The shifted pair inequality is satisfied since 19*99=1881<=2026. Yet with cost cap 46 every double is forced to the first label, overloading it by one. The crude missing-pair quota for an overfull first row does not exclude it either: 47*20+floor(47^2/4)=1492>=997. This is ONLY a numerical support/cost profile, not a realization satisfying the full graph hypotheses. It is a counterexample to the logical implication from the listed numeric conditions to cheap assignment. It explains why one cannot combine V56 capacity and V53 min-miss bounds without a new argument.

The Lean capacityObstruction theorem is the formal contrapositive of Hall's capacity implication. The small Core theorem forcedBoundary certifies the strict-slack deduction. No unconditional selector or uniform cutoff is asserted.

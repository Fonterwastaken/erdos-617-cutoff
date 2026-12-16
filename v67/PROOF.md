# V67 — cut-local exchange and joint parallel-group budget

Status: new necessary graph inequalities, not a proof of cutoff 998. V66 CI run 49812456998 at 8abf367 completed successfully. The original coloring-to-frame reduction, local rank proofs, and universal exclusion are not fully kernel formalized.

## 1. Cut-local strengthening of V66 (all label subsets)

Use a smallest-rank bounded-double frame as in V66. For a label subset J, let X_J be vertices with all supports in J, D_J the number of doubles internal to J, and B_J the sum of private deficits. Thus |X_J|=r|J|-B_J+D_J. For disjoint label subsets I,J, let Z_IJ be the doubles with one support in each. Let T be any nonempty independent support-tight set with supports in I and |T|=|I| (not necessarily private representatives).

Define Q=X_(I union J) minus N[T]. Every independent set of Q has size <=|J| by V65 pivot exchange. Moreover
  Q = (X_J minus N[T]) disjoint union (Z_IJ minus N[T]).
Indeed X_I is dominated by T by V65, since adding a surviving vertex supported inside I would exceed its pivot capacity. All supports have size one or two, so this is a partition.

Pad T by the original pivots outside I union J to form T'. These pivots are mutually independent and nonadjacent to T. The support union of T' is contained in the complement of J and |T'|=h-|J|. By supportBound it is tight. No vertex of Q is removed by these pivots (all supports of Q are inside I union J). Conversely a surviving vertex after padding has supports in I union J and misses T, so the residual is exactly Q. V66 minimality therefore yields |Q|<=r|J|. This holds even if J is large, with no row assignment or routing hypothesis.

Writing m_T(I,J)=|Z_IJ minus N[T]| and c_T(J)=|X_J intersect N[T]|, we obtain the cut inequality

  m_T(I,J) <= B_J-D_J+c_T(J).

The left side counts actual surviving boundary doubles, not the sum of pairwise misses, so a double touching several representatives is counted only if it misses all of T.

If J has one label, Q is a clique by V65: any two nonadjacent Q vertices extend T beyond |I union J| pivots. The absence of an r-clique gives |Q|<=r-1. Thus the bound improves to

  m_T(I,{j}) <= b_j-1+c_T({j}).

More generally the same -1 improvement holds for 1<=|J|<=16, conditional on the written V56 balanced-rank rigidity: if |Q|>=r|J| then an induced subset of exactly that size and independence <=|J| partitions into r-cliques, forbidden here. This local rigidity is not assumed to be newly formalized.

## 2. Simultaneous cross-contact constraints

For I={i}, T={x} with x private in C_i, and J={j}, write x_v=miss(v,C_i), y_v=miss(v,C_j) for v in Z_ij and E_ij for private cross edges. The singleton cut inequality is pointwise:

  number of v in Z_ij nonadjacent to x <= b_j-1+deg(x,C_j).

Summing over x in C_i and interchanging the finite sums yields
  sum_v x_v <= (r-b_i)(b_j-1)+E_ij,
  sum_v y_v <= (r-b_j)(b_i-1)+E_ij.

This couples parallel-group costs to the actual same cross-edge budget, not an assumed cheap assignment. For b_j=1, every miss into C_i by an ij-double is paid by a cross edge between C_i and C_j in aggregate.

For a general nonempty I disjoint from {j}, sample one uniform independent random representative from each C_i (the resulting set need not be graph-independent). Let a_vi=deg(v,C_i)/|C_i| for exterior v, let w=|Z_Ij|, and let p_bad be the probability that the selected representatives are not graph-independent. Every independent outcome obeys the singleton cut; in any other outcome m<=w and c>=0. Hence
  sum_(v in Z_Ij) prod_(i in I)(1-a_vi)
  <= b_j-1 + sum_(v in C_j)[1-prod_(i in I)(1-a_vi)]
     + max(0,w-b_j+1)*p_bad.
The union bound gives p_bad<=min(1,sum_(i<k in I) E_ik/(|C_i||C_k|)).
This is a new way to impose simultaneous actual contacts on V62/V63 candidate profiles. It is not necessarily strong if p_bad is large.

## 3. One joint budget for a parallel group

Let Z be any subset of the ij-doubles, w=|Z|, m=number of missing unordered pairs in Z, M=sum_v(x_v+y_v), R=r-1 and K=(b_i-1)(b_j-1)+R.
For any v in Z the set of its nonneighbors in C_i union C_j union Z, excluding itself, is a clique: two nonadjacent such vertices together with v would be independent and have only two support labels. Hence this set has at most R vertices. Set
  delta_v=R-x_v-y_v-deg_missing_Z(v)>=0,
  Delta=sum_v delta_v=Rw-M-2m.
V57's actual hereditary quota is Rw-M<=K-E_ij+m. Substitution gives
  E_ij + m + Delta <= K.
In addition V65 gives E_ij>=max_v(x_v*y_v) for a nonempty Z. Thus cross edges, within-group missing edges and the complement-degree slack all consume ONE budget, not three independent upper bounds. In particular m<=K-E_ij and x_v+y_v<=R for every v. It applies to every subset Z, including mixed miss thresholds.

For the full ij-group let s=b_i+b_j-w. If v,w' in Z are nonadjacent, T={v,w'} is support-tight. It dominates the complete X_{i,j}. By V66 the union of their neighborhoods outside X_{i,j} has at least s+1 vertices. Let a_v be the number of exterior neighbors of v. Then every missing pair in the group satisfies a_v+a_w'>=s+1. Double-counting implies
  (s+1)*m <= sum_v a_v*deg_missing_Z(v).
This couples the V66 expansion to the joint V57 quota above. This last finite sum argument is written, not yet formalized in Lean.

## 4. Integration and exact limits

The module CutExchange.lean supplies the graph-level local residual rank, one-slack clique, and padded-cut theorem with V66 minimality explicitly as a premise, plus the two cut arithmetic identities and joint group budget algebra. The counts in sections 1–3 are written graph deductions. The Lean workflow is a fresh check; no success claim before its result.

These constraints apply regardless of the ownership orientation and therefore can be used alongside any V62/V63 payment family or V59 component-local selector, provided the same actual graph is used. They do NOT yet imply a universal payment or selector. In particular no bound has been proved on all exterior contact patterns, and the large-heavy-row and mixed-cost families remain unresolved. No unconditional Erdos617.uniform at 998, Comparator verification or new submission to Tao is justified.

## 5. Exact fixed-T separation oracle

For fixed I,T and each label j outside I let m_j be the number of surviving boundary doubles with other support in I and c_j the number of touched private vertices. Let z_jk count doubles with supports j,k surviving T. Then, for any J outside I,

  m_T(I,J) - c_T(J) - (B_J-D_J)
    = sum_(j in J)(m_j-b_j-c_j) + sum_(j<k in J) z_jk.

Maximize the right side over all J by maximum closure: a label node has its signed singleton weight and each positive internal double-group weight is a bonus node with mandatory arcs to both labels. The finite source-sink min cut equals total positive weight minus the maximum score. A positive score disproves the candidate frame. The empty set gives score zero and is not a strict witness.

For a nonempty J of rank at most 16, an optimum >=0 is forbidden by the strict V56-dependent inequality. Force the smallest member, ban smaller labels, solve the unrestricted closure as an upper bound and, if its optimum is too large, branch by excluding one selected nonmandatory label. This is exact because every feasible smaller set must exclude some such label. The cardinality-constrained procedure is not claimed polynomial-time.

The standalone cut_optimizer.mjs implements both variants. The exact integer algorithm was tested against exhaustive enumeration on 250 deterministic synthetic instances, 500 comparisons total. There were no mismatches. It does not construct the required actual-graph T or prove that any positive witness exists.

## 6. Verified kernel status

V67 CI run 49850859720 at f0d2cbb1c25ebd403b4f4e826f29fc6661f63a98 completed successfully. Its log lists all six V67 declarations, with only propext, Classical.choice and Quot.sound among their axioms. The workflow audited 62 declarations across the combined module and rejected sorryAx. The paddedCut theorem is conditional on the explicit minimality consequence from V66; the final all-case graph contradiction has not been proved. The optimizer is a separate tested algorithm, not a Lean theorem.

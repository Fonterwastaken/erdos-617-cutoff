# V59 — component-local saturated selector and exact asymmetric list tests

**Status: no global cutoff 998.** This note uses the original two-support frame and hereditary quota of Tilley (DOI 10.5281/zenodo.25251931), V47 positive local rank 17, V56 balanced rigidity at rank 16, V58 saturation, and the formal V56 Hall compression. The two local rank theorems remain written graph deductions, not complete Lean graph proofs. No priority claim.

## 1. Only one heavy component needs good representatives

Use the minimal positive-excess core of V58 and any saturated orientation, with one extra owner at p. Choose ANY heavy label set H containing p; it need not be exactly the set above the deficit threshold. Let A be a connected component of the heavy-heavy support multigraph. Define Y_A to be the union of the enlarged rows whose owner labels belong to A.

Every vertex of Y_A has a nonempty heavy support, and all its heavy supports lie in A: a private vertex has its owner support only, a mixed double has just one heavy support, and a heavy-heavy double belongs to the same component as its owner. By saturation,
  |Y_A|=|A|r+1 if p is in A, and |Y_A|=|A|r otherwise.

If p is in A and |A|<=17, V47 gives an independent |A|+1-set in Y_A. If p is not in A, the residue has no full r-clique, and |A|<=16, V56 balanced rigidity gives the same conclusion. Thus it suffices to find ONE suitable component, even if other heavy components are large or some other light rows have arbitrarily large missing cost.

Apply the V56 minimal-Hall extraction to the heavy supports of this independent set. Obtain an independent T with |T|=|U|+1, where U is its heavy support union contained in A; in particular |T|<=|A|+1. There are at most two singleton heavy supports, hence at most two represented light labels F. All represented light labels have a mixed double assigned heavy with its heavy support in A. Non-neighbouring light labels can be ignored altogether.

If F is empty, the untouched pivots give a contradiction. If |F|=1, it suffices that its private missed list against T is nonempty. If |F|=2, choose a nonadjacent pair from the two private missed lists and add untouched pivots. These choices prove a contradiction in the original graph; no augmented edges or unproved global selector hypothesis is used in this conditional implication.

## 2. Path compression for two represented light labels

A minimal deficient family of heavy support sets is connected in its incidence bipartite graph. Indeed, if it has two or more components, each proper component family has at least as many labels as members by minimality; the label unions of these components are disjoint, contradicting total deficiency. In particular no nontrivial partition of the member family can have disjoint support unions.

Suppose two distinct light labels are represented. Each requires a singleton heavy support, so there are exactly two singleton members. The incidence lower bound 2|U| from labelTwice is then an equality: the sum of support sizes is 2|T|-2=2|U|. Every heavy label occurs exactly twice. Regard each size-two member as an edge of a multigraph on U, and each singleton as a half-edge. The graph is connected, and each label has degree two when half-edges are counted. The ordinary edges therefore form a simple path between the two singleton endpoints, with the length-zero path allowed. To see this, start at a singleton endpoint and follow its unused ordinary edge if present; no vertex can branch, and revisiting a vertex would create a closed cycle disconnected from one or both half-edges. Connectedness excludes any unused ordinary component. Thus there are |U|-1 ordinary edges and |T|=|U|+1.

In particular, if the two represented mixed doubles have the SAME heavy support, the minimal family consists of those two members alone: their two singleton supports already form a deficient subfamily, so minimality forces equality. The relevant family size is exactly two, even when A is large. This elementary implication is formalized in Lean, along with the no-split lemma.

For a pair of light labels i,j, enumerate their heavy-owned mixed support endpoints in A. An upper bound s_ij on |T| is two plus the largest length of any simple heavy-support path joining these endpoint sets (length zero for identical endpoints); ignore pairs with no such endpoints or path. The path need not be realized by independent double vertices, so this is a conservative combinatorial bound. For a single represented light label use s_i=|A|+1. One may use sharper actual-family information if available.

## 3. Exact asymmetric cost tests

For a saturated light row B_i=C_i union owners, let b_i=r-|C_i| and m_i be its INTEGER missing-pair count. For any independent T outside B_i of size <=s, its number of neighbors in C_i is at most its number of edges into B_i, which by the quota on B_i union T is <=m_i+s(s+1)/2. Thus put
  L_i(s)=max(0,r-b_i-m_i-s(s+1)/2).
For a represented singleton i, require L_i(s_i)>0. For a represented pair i,j, require both L_i(s_ij),L_j(s_ij)>0 and either
  L_i(s_ij)*L_j(s_ij)>(b_i-1)(b_j-1)+r-1,
or, in a residue without any full r-clique,
  L_i(s_ij)+L_j(s_ij)>=r.
The first follows from the cross-edge quota and simple counting; the second from the fact that both missed lists are cliques and their complete join would itself be a clique of size at least r. The exact measured cross-edge count can replace its quota upper bound. These tests are stronger than requiring every light row to obey a single uniform missing-cost cap. If they pass for all relevant labels and pairs of the target component, section 1 proves contradiction.

For r=998, b_i,b_j<=46, cross bound is 3022, so the common safe list size is 55. At component rank k, the common safe integer cost is
  m_i <= 998-46-55-(k+1)(k+2)/2.
For k=1 this is 894; k=17 gives 726. For a pair with identical heavy support endpoint, the 894 bound applies regardless of component rank. If one row has zero missing cost, the other may have up to 945 missing pairs at s=2 and up to 777 at s=18 (four candidates suffice against a list of size at least 949 or 781). Single-representative families need only one candidate, and need no crossing test.

Uniformly for r>=998 and b_i<=.047(r-1), a convenient sufficient cost bound at family size s is
  m_i <= .896(r-1)+1-s(s+1)/2.
It leaves at least .057(r-1) candidates, whose product exceeds the crossing quota because (.057^2-.047^2)*997>1. At s=2 this is stronger than the V58 .72(r-1) cost bound.

This also gives an adaptive promotion rule: for a fixed saturated orientation, one may promote expensive light labels to heavy and recompute the components, endpoint paths, and list tests. If any target component has suitable rank and passes its tests, contradiction follows. No claim is made that such a promotion always exists.

## 4. A precise remaining coverage diagnostic

We checked whether the saturation requirement can be deduced just from strict support Hall, the shifted two-miss products, the parallel-group quotas of V57, and the new concentration bound. It cannot.

At r=998 take 20 labels, with heavy deficits 200,100,80 and light deficits sixteen 36's and one 41. The sum is 997 and the three largest sum to 380. Construct a directed support-count multigraph by giving every label outgoing count equal to its deficit, except the first heavy label which has one extra. Distribute each heavy label's outgoing counts as evenly as possible among all 17 light labels, and each light label's counts as evenly as possible among all three heavy labels. Each direction of every heavy-light pair has positive multiplicity. There are 998 doubles, all mixed. For any nonempty proper subset J, at least two directed edges leave J (the underlying complete bipartite support pattern has edge connectivity three). Hence D_J<=B_J-1 even if J contains the extra label. All light-only slack and strict Hall conditions hold. There is no small tight subset. The concentration and total-budget inequalities hold.

Assign the miss-cost profile (900 into light, 1 into heavy) to each mixed double. It satisfies the individual shifted product inequality, the clique-size bound on each miss, and the pair crossing quota by taking E_ij=900 for every mixed support pair. For each of the 51 nonempty support groups, the full-group V57 inequality holds even with m_Z=0:
  96*w <= (b_i-1)(b_j-1)+997-900.
All smaller subcollections satisfy it as well. The smallest exact margin is 1230. But EVERY saturated assignment must allocate b_i mixed doubles to each light label, each missing 900 private neighbors. Its private-to-owner missing count alone is 900*b_i, far above the selector bound. Cheap-boundary V58B has no eligible mixed vertices entering light and does not rule this out.

This is a numerical support/cost profile satisfying the listed necessary inequalities, NOT a graph realization, NOT an assertion that it satisfies every earlier graph lemma, and NOT a counterexample to Erdős 617. In particular it does not prescribe the cross contacts of distinct support groups or the missing graph within heavy rows. It identifies exactly where a genuinely stronger multi-group graph argument is needed: the joint geometry of mixed doubles and heavy rows. Pair-group quota and Hall capacity alone do not prove cheap saturation. The component-local selector improves the cost test but cannot eliminate this diagnostic by those numeric assumptions alone.

## 5. Formalization and submission gate

V58B completed successfully (run 49779103352). V59 independently verifies the integer thresholds and diagnostic, and formalizes the same-singleton compression, no-split, cross-list and clique-union alternatives, and the finite component extraction interface. The local-rank theorem is a hypothesis in the latter. The complete graph-level local-rank proof and the universal target-component/representative existence statement are not yet formalized or proved in full. No Erdos617.uniform theorem at 998 and no Comparator proof exists. Do not send a new global record claim to Tao.

**V60 follow-up:** the numerical profile in section 4 is also inconsistent with the crude heavy minimum-assignment row quota. See `v60/PROOF.md` for a stronger numeric diagnostic that passes the separate row checks and a new multi-group graph theorem excluding its realization.

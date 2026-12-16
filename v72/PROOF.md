# V72 — first full-row deletion in the actual graph

Status: a formal reduction step toward 998, not the terminal contradiction. The Hall deletion argument was already described in V41C and V71; no priority claim. V70's exact original-coloring bridge remains conditional on FrameExclusion.

## Verified parent

V71 passed run 49877957595 at 2b2671b0d838feb71885c4c18eee78f7ae5bd461, auditing 78 declarations. Earlier failures were a strict unused-variable linter and missing DecidableRel adjacency and Fintype instances. These are corrected. The V70 conditional bridge passed run 49856175806. Neither result proves the cutoff.

## First full-row rank drop

Let the original pivot set have r labels and independence exactly r. Let F be a set of at least three full private rows (size r each), and assume every exterior vertex has at most one neighbor in each full row. This contact bound follows from the original hereditary missing-pair quota on a full row plus a vertex. Every vertex originally has one or two supports.

For any independent set S avoiding the deleted rows, write q(x) for its retained supports, f(x) for its deleted supports. Suppose q(x) is nonempty for every x in S. For T contained in S such that |T|+|union f(T)|<=r, greedily take one representative from every deleted label in union f(T). Each previous representative or member of T blocks at most one vertex of the next row. The total chosen before each step is <r, so a candidate exists. The chosen representatives are mutually independent and miss T. They have only the deleted labels as supports.

If |union q(T)|<|T|, V65.noExtension now gives a contradiction: T and these representatives use at most |union q(T)|+|union f(T)| pivots, fewer than their cardinality. Thus every such T is nondeficient.

If S had more than h=r-|F| elements, select W of cardinality h+1. W is deficient, since all retained supports lie among h labels. Every proper subset T of W has |T|<=h and therefore |T|+|union f(T)|<=r, so W is minimal deficient. V56.atMostTwoLight shows |union f(W)|<=2 because each original support has size <=2 and the retained support is nonempty. Hence |W|+|union f(W)|<=h+3<=r, contradicting deficiency. This proves alpha of the residual <=r-|F|.

## Absorption without a scalar surrogate

A double v with supports {i,j}, i a full row, is adjacent to every vertex y in the private row j. Otherwise v and y, both outside row i, each block at most one vertex there. If r>=3, choose a private x in i missing both. Then {v,x,y} is independent with only two pivot supports. This contradicts V65. If j is also full, the exterior contact bound there contradicts v's complete adjacency to C_j. Thus no double loses both supports.

A surviving singleton cannot lose its support either, since then it was itself in a deleted private row. Consequently the retained-support nonemptiness premise of the first-deletion theorem can be discharged. The optional final wrapper firstDeletionNoLost formalizes that argument.

## Formal verification scope

Run 49878307273 at bd48d192303c66e1c3a9b4ec92ebbaa9530107e3 passed the combined audit of 84 declarations with no sorryAx, including V72.avoidOne, greedyRows, hallRankDrop, firstDeletion, fullAbsorption and noDoubleFull. Their axiom sets are the standard Lean classical axioms. The firstDeletionNoLost wrapper passed run 49878684917 at cac8f3bb8eac03ba367a553460100d5c7ff28ea0, with 85 audited declarations. The subsequently added equalRowsCard and deleteFullRows statements construct the induced residual set and its invariants; their newer workflow must be checked separately.

The first deletion has size exactly (r-|F|)r+1 by disjointness of the full private rows. The rank drops by exactly |F| because all retained pivots survive. Repeated arbitrary full-clique deletion is V71.fullCliqueDrop. V66 tight deletion then supplies the minimality reduction in the no-full-clique bounded-double class. Translating the whole Finset development into the original Frame type and its counting/quotas remains to be integrated into V70, as does a single kernel statement for the complete reduction chain.

The global blocker remains unchanged: a proof that no minimal bounded-double core at r>=998 exists. Neither the V69 objective nor the V68 structural lemmas have yet been shown to force a violation in every such core. There is no unconditional cutoff 998 or Comparator verification, and no new record submission is justified.

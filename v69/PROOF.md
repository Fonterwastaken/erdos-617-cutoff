# V69 — global weighted transversal cuts and orientation-free dispersed groups

**Status: new necessary graph inequalities, not a proof of cutoff 998.** Uses V65 pivot exchange and V67 one-slack clique. The new inequality holds for arbitrary group sizes and ranks; it is not an exhaustive exclusion theorem. No novelty or priority claim.

## 1. One receiver, simultaneous choices of representatives

Fix a receiver label j with private clique C_j of size r-b_j, and assume b_j>=1 (there is no full r-clique). For every private vertex x in C_i, i!=j, write

  S_x = {v: supp(v)={i,j}, v is not adjacent to x},
  c_x = |N_G(x) intersect C_j|,
  w_x = max(0, |S_x|-c_x).

Given any collection P of private candidates, with at most one per label other than j, discard those with w_x=0. For two remaining candidates x,y define the contact penalty
  p_xy = |S_x intersect N_G(y)| + |S_y intersect N_G(x)|.
Define an unordered pair penalty
  k_xy = min(w_x,w_y) if xy is a G-edge,
         p_xy otherwise.

Then every actual two-support frame with independence cap h and no r-clique satisfies the orientation-free global inequality

  sum_(x in P) w_x - sum_(unordered {x,y} subset P) k_xy <= b_j-1.       (V69)

Here P denotes the positive-weight collection after discarding zero weights. There is no assumption about the pair slack b_i+b_j-|Z_ij|, no large group requirement, and no global ownership orientation.

Proof. First take an independent subset T of P. Its original support union I has |I|=|T|. For x in T, remove from S_x every vertex adjacent to any other member of T; the surviving sets A_x are disjoint because they have distinct other support labels. The union A of the A_x and B=C_j minus N_G[T] is a clique, by V67.slackOneClique on I union {j}. This follows directly by adjoining untouched pivots: two nonadjacent surviving vertices would extend T beyond the available supports. Therefore |A|+|B|<=r-1. The union bound gives
  |A| >= sum_x |S_x| - sum_{unordered {x,y} subset T} p_xy,
  |B| >= r-b_j - sum_x c_x.
Since only positive w_x are retained, this proves sum_T w_x <= b_j-1 + sum_{pairs in T} p_xy.

For arbitrary P, process its conflicting pairs once, removing a lower-weight endpoint from each pair that still survives. The independent residue T loses total weight at most the sum of min(w_x,w_y) over the original conflicting pairs. Nonconflicting pair penalties of T are bounded by those of P, all penalties being nonnegative. Combine to get V69. This proof charges each conflict locally, not a probability that an entire large sample fails.

A further useful fact: the maximum of the left side over all private choices P (optional one per label, positive weights only) equals its maximum over independent P. For any conflicting pair in a maximizer, deleting its lower-weight endpoint cannot decrease the objective: its removed conflict penalty alone is at least the deleted weight, and all other penalties are nonnegative. Repetition produces an independent maximizer. This exact optimization has no orientation variables. The objective is a lower bound on the actual V67 cut witness, not the exact cut witness, because overlapping neighbor sets are bounded by a union bound.

The Lean module proves receiverCut directly in the actual adjacency graph, weightedConflictDeletion for arbitrary finite weighted forbidden-pair sets, and globalBudget combining them with an explicit independent-set budget premise. The finite neighbor counting argument above and the optimizer equivalence are written proofs, not claimed to be fully formalized in that module.

## 2. Why small-group stability cannot by itself cover dispersed cores

At r=998 let the 20 deficits be (180,95,90,16 copies of 37,40). Sum B=997; D=B+1=998. Give each label outgoing double count b_i, except label 0 gets one extra. Distribute each outgoing count as evenly as possible among all 19 other labels (in increasing label order, excluding itself). Regard each directed unit as a distinct undirected support-pair double. This is a count profile, not a graph realization.

Every ordered pair has at least one outgoing unit. For a proper nonempty set J, at least |J|(20-|J|)>=19 units leave J. Thus
  D_J <= B_J + 1 - 19 < B_J.
In particular it meets the strict proper-subset capacity condition and has no near-saturation obstruction at the level of Hall counts. The three largest deficits sum to 365>0.2975*997, and there are only three deficits above .047*997. The exact diagnostic script verifies all 190 pair slacks exceed 31 (and the stronger minimum is printed). This does not claim that the count profile meets the actual graph quota, miss constraints, or V69. It establishes precisely why a proof of coverage cannot rely on the V68 small-slack hypothesis plus the quoted count conditions alone.

## 3. Exact search of the V69 objective

The companion optimizer takes groups of private candidates with positive integer rewards and symmetric nonnegative pair penalties computed from actual adjacency. It chooses at most one candidate per group. Branch-and-bound enumerates optional candidates, using an upper bound equal to the current score plus the sum of the best nonnegative incremental scores in all remaining groups (ignoring penalties between future candidates). The bound is valid because such penalties are nonnegative. A maximum above b_j-1 excludes the actual frame. The implementation is independently checked against exhaustive enumeration on deterministic synthetic data; these tests are not a mathematical coverage certificate.

For global orientation conflicts V69 provides an orientation-free obstruction: a positive violation rules out a graph regardless of whether a cheap saturated orientation exists. However, we have not proved that every graph for which the previous V62/V63 payment or V59 selector fails violates V69. The underlying global conjecture is still open in this work.

## 4. Submission gate

Still missing: an exhaustive theorem that every bounded-double frame at r>=998 violates an actual graph constraint, or a complete alternative rank schedule at 1/998; the integrated coloring-to-frame and local graph proofs; a final unconditional Lean statement matching the original problem; and independent replay/Comparator. A green check for local lemmas is not that statement. No announcement of a cutoff or submission to Tao is justified.

## 5. Verified results

The V69 combined workflow run [49853678320](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49853678320) at f1cb31b8adb3bb1fd9ab7d1d94c5390ce3062065 passed. The workflow audited 72 declarations, rejecting sorryAx. The three V69 declarations are the receiver clique bound, finite weighted conflict deletion, and abstract global budget. The separate exact optimizer matched exhaustive enumeration on 250 deterministic synthetic instances; the dispersed count diagnostic has minimum pair slack 70. This is not a universal graph exclusion or a full cutoff proof.

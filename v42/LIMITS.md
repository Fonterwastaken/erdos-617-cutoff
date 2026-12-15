# V42B/E — exact orientation, contraction, and the remaining global gap

## Small-deficit cost-controlled orientation

In the two-support frame (not the general multiple-support case), assign each double to a supported clique it misses least. Use unscaled integer deficits b_i and missed counts x_i. The shifted inequality says
 (x_i-1)(x_j-1) <= (b_i-1)(b_j-1)+1.
If one support is full, assignment to the other can be complete by the full-clique argument. If both deficits are positive, the assigned miss is at most 1+sqrt((b_i-1)(b_j-1)+1).

For r>=999, every row of deficit b<=9 receives at most b doubles under this nearest-support assignment, even if the other supports have arbitrary deficits <=r-1. Otherwise choose b+1 assigned doubles. Their union with the private clique has size r+1. The number of missing pairs is <=(b+1)*(1+sqrt(8(r-2)+1))+binom(b+1,2). As r>=999, sqrt(8(r-2)+1)<=.09r (square both sides), and the bound is <=.9r+55<r-1, contrary to the other-colour quota.

For the subgraph of doubles with both deficits <=25, the assigned miss is at most 25 exactly: if both integer misses >=26, then the shifted product >=625>24²+1. A row of deficit b<=25 cannot receive b+1 such doubles, since (b+1)*25+binom(b+1,2)<=26*25+325=975<r-1. Thus all light-light doubles with deficits <=25 are assigned to a minimum-miss support with exact capacity b_i. More generally an integer threshold B0 with (3/2)B0(B0+1)<r-1 works for B0>=1: the integer minimum miss is <=B0 for B0>=2; for B0=1 use a separate upper bound 2. This does not imply the old selector's capacity factor can be replaced by 1 for arbitrary normalized thresholds.

## A combinatorial obstruction to forcing small tight/positive subsets

Here is a support-count example, NOT a colouring or a counterexample to Erdős 617. It demonstrates that capacity counts, the 0.413 seed, and all small rank surplus exclusions do not suffice to finish the proof.

Take r=999, h=586, one heavy pivot of deficit b=413 and 585 light pivots each of deficit 1. Join the light pivots in a path, and the heavy pivot to 415 distinct light pivots, including both endpoints of the path. There are D=584+415=999 edges (doubles). The deficit sum is 413+585=998, hence excess 1. For a nonempty proper subset of light vertices, the induced light path is a forest of c>=1 components and t vertices, so it has t-c edges. If the heavy pivot belongs to a proper subset, its excess is spokes-c-413. Either it misses a spoke and spokes<=414, or it contains all spokes and the two path endpoints, and c>=2 because some path vertex is absent. Thus every proper subset has excess <=0. Every subset of size <=16 has strict negative excess: without the hub it is <=-1; with the hub it has <=15 spokes. The same holds for any chosen cutoff on small subsets below 414. There is no small tight subset to contract. Add 413 isolated zero-deficit original labels to obtain r labels if needed.

The example meets the support-count consequences of V41 and even a three-deficit sum >.413(r-1). It does not certify geometric realization by private cliques; that is exactly where additional graph inequalities are needed. In particular it is not evidence that the actual conjecture is false.

## Robustness obstruction: arbitrary augmentation cannot be allowed

For any prime r>=999 and 1<=k<r, take the affine plane F_r², colour by the r+1 line directions and merge two nonhorizontal colours. This is a balanced r-colouring on r² points. On k complete horizontal rows plus one point of a different horizontal row, the horizontal colour graph is the disjoint union of k K_r's and one singleton. It has independence k+1. Add the r horizontal-colour edges from the singleton to one K_r. The enlarged graph has independence k and kr+1 vertices, and normalized added mass 1/r. Thus a rank-local theorem cannot extend to all edge-augmented graphs even with arbitrarily small absolute normalized mark budgets (as r grows). This example does not model Tilley's specific replacement conflicts; it shows why their special structure is essential.

Tilley's section 5.2 builds an enlargement of Y by choosing replacement points in light rows and marking conflicts. Its independence bound is on the enlargement, not on G[Y]. A sufficient new terminal lemma would produce an original independent set of size K+1 in Y that admits simultaneous independent replacements in the light rows, or show that the conflict marks in an optimal enlarged partition cannot create the above local excess. Neither the full proof nor this replacement lemma has been obtained.

## Status / submission gate

- Local rank 16 and balanced rank 15: written proofs, exact scalar verification.
- V42A small integer deficit capacity: written proof.
- V42B tight-block contraction: written proof; support-count-only route to force a small block disproved by explicit count example.
- V42C general augmented local theorem: false; specific conflict enlargement remains open.
- V42D full global selector at 999: open.
- V42E full formal theorem at 999: open.
- Do not submit a new global cutoff claim to Tao. The published 1900 claim is separate from this work.

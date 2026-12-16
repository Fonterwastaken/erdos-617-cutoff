# V60 — cross-contact charging for expensive mixed doubles

Status: written graph exclusion theorem with exact arithmetic and finite-count interfaces; not a global cutoff. Uses the original hereditary nonedge quota and private-clique pivot exchange of Tilley (DOI 10.5281/zenodo.25251931), V57 parallel-group inequalities and V59 component-local selector. No priority claim. Local rank and original graph reduction are inherited written results, not full kernel proofs.

## 1. Definitions and scope

Let r>=998, R=r-1, and take a two-support frame with positive integer private deficits b_i, D=1+sum b_i<=r, no full r-clique, and the original hereditary quota. Label a set L light, with every b_j<=a R for j in L, a=.047, and all other labels heavy. The light threshold can be the V53 threshold, but this theorem does not require the heavy-rank bridge.

Use the original minimum-missed-count assignment of doubles, not the saturated Hall assignment. For a fixed threshold z in the table below call a mixed double high if its missed count into its light private clique is >=z R. Let H be their number. Let N be the number of OTHER doubles assigned to heavy rows. Let B_H and B_L be the respective deficit sums, and let t=B_L-(D-H-N), the signed light deficit remaining after the min-miss assignment. Thus the exact identity is H+N-B_H=t+1.

The following result applies even if some double groups are large, if the heavy support graph is connected, or if there are also light-light and heavy-heavy doubles. It is an inequality on high mixed doubles, not a cheap orientation theorem.

## 2. Assigned miss of a high mixed double

For each table row choose x>0 with x<z and
  (xz-a)*997>x+z.
For every R>=997 this gives (xR-1)(zR-1)>a R²+1. The shifted pair inequality for a mixed double supported by i,j with b_j<=aR is
  (miss_i-1)(miss_j-1)<=(b_i-1)(b_j-1)+1<=aR²+1.
If miss_j>=zR, then miss_i<xR. Hence every high mixed double is assigned to its heavy support in any min-miss assignment.

For any other double, min assigned miss is <=R/2 in integer units. Indeed its two positive deficits sum to <=R, so if the integer minimum miss were >R/2, then (min miss-1)²>=((R-1)/2)², whereas the shifted product is <=((R-2)/2)²+1, which is strictly smaller for R>=997. This also covers zero misses.

## 3. Count high cross-contact vertices using the ORIGINAL quota

Set p=.057 and q=z-p. The light-light private-clique crossing bound is
  E(C_j,C_k)< p² R²,
since E<=(b_j-1)(b_k-1)+R<=a²R²+R and (p²-a²)*997>1.

For a light label j, let W_j consist of all HIGH doubles v with at least qR neighbors in C_j. These are exterior vertices and w=|W_j|<=D<=R+1. The quota on C_j union W_j gives
  qR*w <= R*b_j+(1-b_j)w+w(w-1)/2.
Put f(w)=(qR+b_j-1)w-w(w-1)/2. Thus f(w)<=R*b_j.

Choose a rational lambda in [1,2] such that
  lambda*q>=1,
  (lambda*q-1)*997+lambda/2-lambda²/2>0,
  (q-1/2)*997>1.
At w=lambda*b_j,
  f(w)-R*b_j=b_j[(lambda*q-1)R+(lambda-lambda²/2)b_j-lambda/2]>0
by b_j>=1 and the first two comparisons. At w=R+1,
  f(w)-R*b_j=(R+1)[(q-1/2)R-1]+b_j>0.
As lambda*b_j<=2aR<R+1, concavity of f excludes every w in [lambda*b_j,R+1]. Therefore
  |W_j|<lambda*b_j.
This counts actual graph contacts, not merely eligible support pairs.

## 4. Every high-high missing pair forces a cross contact

Consider two high doubles v,w assigned to the SAME heavy row i, whose edge is missing in the original colour graph. If they have the same light alternate j, then their common missed list in C_j is nonempty because both miss at least zR and z>1/2. This would give an independent triple replacing the two pivots i,j, impossible. Hence there are no missing pairs within any single high support group.

If their alternate light labels are distinct j,k, the two common missed lists in C_j,C_k are completely joined, by the original three-pivot exchange. Their sizes are at least
  zR-deg(w,C_j) and zR-deg(v,C_k).
If both displayed cross-degrees were <qR, both lists would have size >pR, forcing more than p²R² crossing edges, contrary to section 3. Therefore one of the endpoints is in W_j or W_k for the OTHER endpoint's alternate label.

Charge each such missing pair exactly once to a high cross-contact endpoint and the alternate light label of its partner. Define g_j to be the maximum, over heavy owner rows, of the number of high doubles with alternate j in that row. For fixed contact endpoint w and label j there are at most g_j possible partners, since w has a unique owner. Thus the total number of high-high missing pairs is at most
  sum_j |W_j| g_j <= lambda sum_j b_j g_j
                      <= lambda*a*R*H.
The final inequality uses sum_j g_j<=H; the sets of high doubles of different alternate labels are disjoint, and the maximum for each label is at most its total. No bound on individual group size is required.

## 5. New global necessary inequality in the bounded-double frame

Let M_H be the total number of missing pairs within all heavy enlarged rows. The quota and exact count identity imply
  M_H >= R(H+N-B_H)=R(t+1),
even if some of these rows are underfull (a negative individual lower bound is still valid).

Missing private/high pairs number at most x R H, private/other at most (R/2)N by section 2. Missing high-high pairs are bounded by section 4. All pairs involving another owned double and a high double number at most HN, and pairs of two other owned doubles at most N(N-1)/2. Consequently
  R(t+1) <= C R H + (R/2)N + HN + N(N-1)/2,   C=x+lambda*a.
This is the new necessary inequality. It does NOT assume that the mixed doubles can be cheaply reassigned to light labels.

The table contains five fully rational choices, valid uniformly for R>=997:

  z      q      lambda   x      C
  .56    .503   2        .086   .18000
  .60    .543   1.85     .080   .16695
  .70    .643   1.56     .069   .14232
  .82    .763   1.32     .060   .12204
  .90    .843   1.19     .054   .10993

In particular, when ALL doubles are high mixed (H=D,N=0), t=B_L and
  B_L+1 <= C D <= C(R+1).
Since C<1, this forces B_L<C R. Thus, for example, if every double is mixed and misses at least .82R into its light clique, then B_L<.12204R; if it misses at least .90R, then B_L<.10993R. These are exclusion theorems for entire families, without the V59 costed-saturation hypothesis or a group-size cap.

For mixtures with other doubles the full inequality in section 5 is the relevant one. It need not give a contradiction when N is large or the light deficit after assignment is small.

## 6. Stronger diagnostic, and why the new theorem matters

The V59 numerical profile in section 4 of its note satisfies its listed conditions, but in addition violates the crude heavy min-assignment row quota: this makes it an insufficient test of the new multi-group argument. We record a stronger numeric-only diagnostic.

At r=998, set b=(600,100,70, thirteen repeated sixteen times,19), twenty labels with total 997, of which the three large labels are heavy. Each heavy label sends its deficit count (the first sends one extra), divided as evenly as possible among all 17 light labels. Every light label sends its deficit count to the first heavy label, except that two light labels redirect one each to the second heavy and two other light labels redirect one each to the third. There are 998 mixed doubles. For any nonempty proper subset containing the first heavy label: if a light label is outside, at least two arcs leave to it; otherwise at least two arcs leave to any omitted heavy label by the redirection rule. For a subset without the first heavy label, any included light label sends at least two arcs to it, and if there are no included light labels the small heavy labels send to every light label. Hence D_J<=B_J-1 for every proper nonempty subset. All strict Hall inequalities hold.

Assign miss costs (900 into light,1 into heavy). Every group satisfies the shifted product and exact parallel-group inequality with crossing count 900 and zero within-group missing count. The min-miss heavy ownership counts are (824,102,72). Even the individual-row nonedge quota can be met numerically: take all within-group pairs adjacent, all across-group pairs missing, and each double missing one private neighbor. For a heavy row with owned count o, deficit b and maximum group size g, any subset of w owned doubles has at least w(w-g)/2 missing pairs across groups. The exact verifier checks w(w-g)/2 >= R(w-b) for b<w<=o in all three rows. This already suffices for every subset within that row, regardless of which private vertices are retained, since retaining fewer private vertices weakens the quota. These are consistent individual-row count models, not a simultaneous graph realization.

Every saturated orientation still requires all light rows to own b_j expensive doubles. However the V60 high-contact theorem excludes this profile's hypothetical realization: all doubles are mixed with light miss>=.90R, while B_L=227>.10993R. Therefore no original graph satisfying the pivot exchange and hereditary quota can realize these data. The old separate pair and row tests alone would not have detected this particular obstruction.

No claim is made that every remaining support/cost profile satisfies the high-miss threshold or that every case is covered. Medium-miss groups and mixtures with substantial N remain, among other configurations.

## 7. Formalization and gate

The independent rational verifier checks every table inequality and both the earlier and strengthened numeric-only diagnostics. Lean formalizes the high-contact concavity argument, the shifted threshold, the finite incidence charging count, the high-pair contact alternative under its explicit common-list inequalities, and the final budget consequence. The original quota and pivot exchange are still imported as written mathematical assumptions of the graph deduction. No unconditional Erdős 617 theorem at 998 or Comparator proof exists. Do not send a new global record claim to Tao.

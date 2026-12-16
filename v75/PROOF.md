# V75 — direct attack on the 998 barrier

Status: partial mathematical progress and exact audit; NO unconditional cutoff or full proof of 998. Sources: Tilley (DOI 10.5281/zenodo.25251931), Sneiderman's public 1760 proof, pinned commit 31bd462ca22b15e667c15d7122829d04672c424b (Apache-2.0), and V53, V58, V66, V71–V74 of this project. The upstream arithmetic is run without altering the source or its proof statements.

## 1. Exact replay, not an extrapolation

The public check_schedule.py confirms the agreement of 40 blocks, 279 rows and 27,900 root inputs with their Lean literals, as well as the final tail -12097/10000000 at the original normalization.

ScheduleAudit.lean imports the actual pinned arithmetic and plan. It evaluates rowOK, fixed, scheduleOK and globalOK at scales 1760, 1500, 1200, 998. It retains the original inputs, previous ranks, per-row accumulated mass, prices and root witnesses.

Successful run 49886692358 (commit 1f998a032764b576405b485c0c5a70af548b7bcb):
    scale   rowOK  fixed  both   blocks   globalOK
    1760    279    279    279    40/40    true
    1500      0      0      0     0/40    true
    1200      0      0      0     0/40    false
     998      0      0      0     0/40    false

The first diagnostic run failed on rows.head! requiring Inhabited Row. Replaced with explicit nonempty-block check; rerun succeeded. Success means the diagnostic evaluated the predicates, not that any new graph theorem was proved. The public theorem at 1760 is not being independently reverified end-to-end by this diagnostic.

Even changing the roots cannot repair a rowOK failure, since rowOK does not read the roots. One explicit guard is a^2+1/R < w^2. For the first five rows its minimum admissible integer R is 1760; at scale 998 the first-block a=.03605 would require w>sqrt(.03605^2+1/998), approximately .047975, instead of .043220763. Other guards may fail too. The upstream globalOK threshold 1500 is another independent restriction, not a removable numerical assertion.

## 2. Sharp integer rank-gate coverage assuming all blocks valid

Consider all nonincreasing nonnegative integer sequences b_1,...,b_h (padded with zeros to length r), total <=r-1. Let t_n=sum_{i>n} b_i. The n-th-rank gate (cap,price) applies exactly when
    t_n/r < cap AND b_(n+1)/r <= price.
For this section ALLOW every original gate regardless of arithmetic failure; thus this is an optimistic relaxation of the proof strategy.

A profile avoids all gates at rank n iff
    b_(n+1) >= L_n(t_n)
where L_n(t)=max(0, floor(r*price)+1 for each gate at rank n with t/r<cap).

For 14<h<=r define dp(n,t) as the smallest possible bound on the preceding deficit allowing a nonincreasing suffix of length h-n, sum t, avoiding all gates at ranks n,...,13. If no such suffix exists use infinity. For n=14 there are no gates, hence dp(14,t)=ceil(t/(h-14)). Exactly:
    dp(n,t)=min {d: L_n(t)<=d<=t, dp(n+1,t-d)<=d}.
This follows by choosing b_(n+1)=d, so the remaining tail must fit under d. Conversely every d passing the recurrence can be extended by a suffix witness. The recurrence is exhaustive by induction from n=14 down to 3.

For a given t_3, a prefix of three nonincreasing integers can be added iff 3*dp(3,t_3)+t_3<=r-1. Its sum can be increased to r-1-t_3 by increasing the first deficit. Therefore the smallest avoiding t_3 gives the maximal possible avoiding first-three sum. rank_coverage.py implements the recurrence with exact integer comparisons and reconstructs and checks each witness against all 40 gates.

At r=998, h=r, min avoiding t_3=563, maximal avoiding top-three sum=434, and a sufficient top-three sum is 435. One witness is (362,36,36,36,527 copies of 1), total 997, padded with zeros. It avoids every gate. It is an INTEGER PROFILE ONLY, not a graph or a counterexample. At this scale V53's inherited written seed >.2975*(r-1) guarantees only >=297, leaving a gap of 138 units in the sufficient uniform top-three bound.

Run [49887221671](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49887221671) reproduced the recurrence results, including the constrained-rank thresholds (434 at maximum rank 18, 435 at maximum rank 20 and all tested higher ranks) and the exact square guard count (39 rows fail this guard at scale 998, 33 at 1500). This calculation does not certify the old graph row predicates at those scales.

The old 20-label diagnostic (180,95,90,40,16 copies of 37) has total 997 and top-three sum 365. In fact it fails the tail condition of every gate, even if all arithmetic rows were valid. V74 has not been shown either to admit or to exclude a genuine graph realizing this profile. Do not treat either profile as a graph witness satisfying all V66–V74 constraints.

## 3. New necessary row-missing bound from actual colours and minimum rank

Choose a minimum positive-rank h bounded-double frame among induced subsets of the original hypothetical colouring, with no full r-clique, order hr+1 and h independent pivots. Use r>=998 and h<r from V71–V72. The double cap and all original colour independence caps are preserved.

Take ANY r-vertex set C containing at most one pivot. Then there exists an independent h-set T in the selected colour G outside C. Indeed, if C contains no pivot, the original pivots suffice. If C contains one pivot and alpha_G(X minus C)<=h-1, all other pivots remain, so alpha is exactly h-1. Every surviving vertex has at least one support in those pivots (otherwise it extends them); supports only shrink and the double count never increases. The residual has exactly (h-1)r+1 vertices, inherits the actual colours and no-full-clique condition. This contradicts minimality (and rank zero would give one vertex with independence zero). Thus T exists.

T dominates C in G, since an undominated vertex would extend T. Let m=m_G(C) be the number of missing unordered G-pairs inside C. For each foreign colour k let
    s_k=r-alpha_k(C), S=sum s_k.
Deleting one endpoint per k-edge gives alpha_k(C)>=r-e_k(C), hence 0<=S<=m. For x in T let q(x) be the foreign colours absent on all its edges to C, and n_k=|{x in T:k in q(x)}|, M=sum n_k. Since |C|=r and R=r-1, |q(x)|>=deg_G(x,C)-1. Domination gives
    M>=r-h=:d>0.

A maximum independent k-set in C extends by any independent k-set among T missing k into C. Hence each W_k has alpha_k<=s_k, and W_k is empty when s_k=0. As in V74, actual k-edges on W_k are disjoint between colours, and their sum is at most binom(h,2). Applying Turan's bound, including the integer tangent at multiples of s_k, gives
    M^2 <= S*(h*(h-1)+M),
    2*a*M <= h*(h-1)+S*a*(a+1)   for every integer a>=1.
The function M^2/(H+M) is increasing for M>=0 and H=h*(h-1)>=0: cross multiplication gives (M-d)*(H*(M+d)+M*d)>=0. Substituting M>=d, S<=m yields the new necessary inequality
    m*(h*(h-1)+r-h) >= (r-h)^2.
And for every integer a>=1,
    m*a*(a+1) >= 2*a*(r-h)-h*(h-1).
The ordinary per-outside-vertex bound deg_G(x,C)<=m+1 also follows because at most m foreign colours appear inside C, and each other foreign colour must be seen into C from x. Thus domination gives h*(m+1)>=r.

Define Q(r,h) as the maximum of 1, ceil(r/h)-1, ceil(d^2/(H+d)), and the integer tangent lower bounds ceil((2*a*d-H)/(a*(a+1))) for 1<=a<=r. (This finite range is sufficient for the examples below; allowing all integer a>=1 can only strengthen the lower bound.) Then every such r-set must have m>=Q(r,h). The inequality holds regardless of how its doubles are assigned.

This is stronger than the old singleton quota/degree bound in many ranks. It is derived from all actual foreign colours and remains valid under the original induced deletion, not under an arbitrary quota-only graph.

## 4. Consequence for the support-count model

For each private label i, C_i has r-b_i vertices and contains its own pivot only. Any b_i doubles supported on i, added to C_i, form an r-set with exactly one pivot. Thus they must induce at least Q(r,h) missing pairs with each other and C_i.

In a subset J whose deficits are all <=k (positive), assign every internal double to a support of minimum missed count. For k>=2 the V65 shifted product and V71.smallAssignedMiss give at most k missed private neighbours at the assigned row. If a row received b_i or more doubles, choose b_i of them. Their total missing pairs in the enlarged r-set are at most k*b_i+binom(b_i,2)<=k^2+binom(k,2). If this is <Q(r,h), every row must receive at most b_i-1 internal doubles. Hence
    D_J <= B_J-|J|.
For k=1 the assigned miss bound is 2 (both misses >2 violate the shifted product), so Q>=3 rules out ALL internal doubles between deficit-one labels. This handles r=998 and h<=413, since (998-h)^2>2*(h*(h-1)+998-h) throughout that band (the difference is decreasing there). Uniformly for r>=998 and 1000*h<=414*r the same difference is positive: multiplied by 10^6 it is at least 604*r^2-344000*r>0, by monotonicity in h. This does not handle arbitrary larger ranks. For every proper nonempty J in the small-light range with D_J<=B_J-|J|, minimality also gives D_(complement J)<=B_(complement J). Thus the number of crossing doubles is at least |J|+1, by D=B+1. This is stronger than merely strict Hall capacity. No orientation or receiver-specific assumptions are added.

At r=998:
  h=20: Q>=788; k=23 gives 782<788.
  h=40: Q>=379; k=16 gives 376<379.
  h=100: Q>=75; k=7 gives 70<75.
  h=200: Q>=16; k=3 gives 12<16.
  h=300: Q>=6; k=2 gives 5<6.
These are universal count restrictions on the corresponding subset J in an actual minimal coloured core. They do not prove the absence of all such cores.

One may also combine this with V58's inherited all-light inequality 103*M_J<=20*(r-1)*t_J, where t_J=B_J-D_J. For t_J<=5 the minimum-miss assignment is not overfull anywhere. At least |J|-t_J rows are then saturated; each has at least Q missing pairs. Hence 103*Q*(|J|-t_J)<=20*(r-1)*t_J. This uses the V58 written graph result and applies in the same actual minimal coloured core; no universal t_J bound is asserted.

## 5. Remaining terminal obligation

The unchanged 1760 strategy is blocked both by arithmetic and by coverage. The new row inequality excludes some support-count configurations using V74 and minimality rather than simply retuning public parameters. No proof yet forces a violation of the strengthened count system in every minimal core. The graph-to-Turan steps of section 3 are written mathematics, not an end-to-end Lean proof. There is no unconditional cutoff 998 or Comparator certificate. No new record claim or submission to Tao is justified.

## Lean audit

The corrected run [49888411442](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49888411442) at c5e2e935eb8faf516849edd99842e60918de925f passed 113 combined declarations (six V75), without sorryAx. The initial V75 row run failed only on the explicit missing-mass sum conversion; replacing it with a natural-number cardinality identity fixed the issue. The graph domination, missing-colour mass, scalar joint moment, tangent, light-cost contradiction and fixed-998 deficit-one band are kernel checked. The arbitrary r-set reduction under minimum rank and the application of actual per-colour Turan bounds to the summed moment are written, not fully integrated Lean graph theorems. Neither the 113-declaration audit nor the separate schedule diagnostic proves FrameExclusion(998).

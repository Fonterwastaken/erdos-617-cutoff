# V94 — unified conditional proof and exact-double / one-high-support exclusion

**Status: mathematical research manuscript, not a proof of cutoff 998.** The terminal universal exclusion remains unproved. This branch integrates the previously separate V91 and V93 branches without changing their verified contents. V91 run 49980978140 passed 266 declarations at 1ece8f2938fb566134c7ba04759eb376a8b4eac7. Corrected V93 run 49990184124 passed 248 declarations at 9fc0549d4acc4c9f1aaf53b5c1dba7ed8e42b5b6, including exact interval/ratio replay. The branches share 234 declarations; their union contains 280 declarations. The V94 audit adds 13 and must actually succeed before claiming 293 audited declarations. Neither the old nor the new audit is an original-statement Lean proof.

## 1. Target and logical reduction

For each integer r>=998, let P(r) be the original increasing-pair palette statement: every r-colouring of K_(r^2+1) contains r+1 vertices on which at least one colour is absent. Our goal is forall r>=998, P(r), not just P(998).

The pinned upstream reduction (see v70/PROOF.md, including attribution) reduces a hypothetical failure of P(r) to a selected-colour Frame with r independent pivots, r^2+1 vertices, one or two pivot supports per vertex, at most r doubles, private row cliques C_i of size r-b_i, b_i>=0, and D=B+1 where B=sum b_i. In the actual restricted original complete colouring every colour has independence number <=r. Write R=r-1 and m(X) for the number of unordered missing selected-colour pairs in any induced set X. The original colour constraint implies the hereditary quota
    m(X)>=R*(|X|-r)
whenever |X|>=r (and trivially for smaller X if interpreted over integers). The sharper Turan bounds used later come from the actual foreign colours, not this linear quota alone.

The V71 elementary seed shows that if all b_i<=25, assign every double to its supported row with the smallest private missed list. The shifted pair quota (see V65) gives a minimum miss <=25 for positive deficits. If a double touches a full row, every outsider sees at most one vertex of that row; the two-label independent-set capacity forces the double complete to its alternate nonfull row. Thus no full row gets an owner. An overfull row with b_i+1 owners has at most 25*(b_i+1)+binom(b_i+1,2)<=975<R missing pairs on r+1 vertices. Every row must receive <=b_i owners, contrary to D=B+1. Therefore one b_i>=26, and the total deficit B<=r-1 forces at least 26 full rows.

Delete the full rows using the V71/V72 Hall extension proof. The remaining graph has hr+1 vertices, independence exactly h, 0<h<r, one or two supports and at most r doubles. Repeated deletion of an arbitrary r-clique lowers independence by one: every outsider has <=1 contact to the clique, so an exterior independent h-set with h<r could be extended into it. Retain the surviving pivots. These deletions preserve the actual original colour bounds, the quota and the support cap. A zero-rank graph of positive order is impossible. The resulting graph has no r-clique.

Pass to the V77 weighted minimal class: choose minimum positive rank among actual induced cores with no r-clique and some maximum independent pivot set of weighted excess E<=r. Then choose a maximum independent set minimizing the sum of its pivot degrees. Its excess equals sum of pivot degrees minus (hr+1-h), hence still <=r. This is the reason higher supports are allowed. Never assume that a pivot exchange preserves support size two. Deletion or trimming retaining a maximum independent pivot set on the residual shrinks the supports and cannot increase the appropriate weighted excess.

For the resulting core define:
    h: independence rank, 1<=h<r;
    C_i: private clique, size r-b_i, b_i>=1;
    W: nonprivate vertices v, support S_v of size >=2;
    D=|W|, E=sum_(v in W)(|S_v|-1), F=E-D;
    B=sum_i b_i=D-1, D<=E<=r;
    a_i=number of v in W with i in S_v, a_i>=b_i+1.
Any independent set supported entirely within J has size <=|J| by padding with untouched pivots. Minimality gives the proper-subset Hall bound D_J<=B_J: otherwise the vertices supported in J can be trimmed to |J|r+1 retaining the J pivots, preserving weighted excess and giving a smaller core. This supplies saturated supported allocations, but does not supply a cheap one.

This is the written reduction (V70–V77, V84–V85). Its individual kernel components exist; the entire original Frame-to-weighted-core chain is not connected as a single Lean theorem. The exact upstream bridge remains conditional on FrameExclusion. The arguments below use only the actual weighted-core class just described.

## 2. Common exclusions in the unified proof

The following earlier written results can be used in the SAME weighted class. They are not declarations of the terminal theorem.

* Rank 1 is impossible by order and the absence of an r-clique. Rank 2 is excluded by the rank-two hereditary complement bound (V78).
* V77 degree budget uses a minimum-sum maximum independent pivot set. Write Q=sum b_i^2, P=sum b_i*a_i, d2=#exact doubles and C=ceil(r(h-1)/(r-h+1)). Then
      rE+D+2r-1+Q-2P-CF+d2 <= rh(h-1)+2h.
  V88 improves the right hand side by 2R(h-1). Indeed every foreign colour F_k on hr+1 vertices satisfies alpha(F_k)<=r and omega(F_k)<=h. Its complement is K_(r+1)-free and not r-partite, since r independent parts of size at most h cannot cover hr+1 vertices. Brouwer's classical non-r-partite Turan theorem (n>=2r+1) gives at least r*binom(h,2)+2h-1 foreign edges. The edge classes are disjoint, giving the improved aggregate bound. This uses a classical external theorem not yet proved in this Lean development.
* The V78 degree-exchange envelope retains actual exact-double fees and a separate high-support penalty. Its V88 rational interval checker excludes high budgets uniformly for r>=998. The V92 additional interval starts at D/r=.196 for rank 15. Exact checker source and its soundness proof are in v78/PROOF.md, v88/PROOF.md, v92/PROOF.md.
* The V82–V86 receiver framework uses the minimum-miss supported assignment, missing-pair routing, shared occupancy, rank-sensitive weighted Turan reserve and actual-colour moment. V88, V92 and V93 certify all budgets for h<=15 by combining their low-budget receiver inequalities with the high-budget intervals. Specifically the V93 finite-ratio recurrence certifies positive independent-transversal probability for arbitrary support sizes at h=15, D/R<=.1965, with X=.26346, P=.25654. The receiver-specific denominator R(c-o+X), weighted moment and cubic certificate in v93/PROOF.md pay all incoming pairs. The other branch D/R>.1965 implies D/r>.196, which is covered. Corrected V93 kernel/arithmetical audit passed. The full graph-to-probability and graph-to-moment deductions remain written.
* V90 eliminates unit-unit support stars, using an exterior tight pair to protect a private unit clique from all but two exceptional vertices. V91 selects one high-miss incidence per unit, bounds high-support charges by 2F, and couples near-attachment capacities with saturation. It gives the global rank cap 7h+5<=5r, with no restriction on support sizes, and the sharper 98h+70+13A+28(F-t)<=70E when 2h>=r+3. Here t is the number of higher-support vertices and A=sum_(b_i>=2)(b_i-2). The written details and audited scalar interfaces are in v90/PROOF.md and v91/PROOF.md. These two branches share the same underlying weighted class; combining their conclusions is legitimate without assuming E=D.

Consequently any remaining core must satisfy
    16<=h<=floor((5r-5)/7).
At r=998 this is 16<=h<=712. This is a necessary range, not a list of realized counterexamples.

## 3. New V94: pay every ordinary pair, with asymmetric receiver thresholds

A missing pair within a row after minimum-miss assignment is called ordinary if neither endpoint is a vertex of support size >=3. Private vertices have singleton supports, so every ordinary missing pair includes at least one owned exact double. Other missing pairs are exceptional. All row surpluses are computed using ALL owners and ALL missing pairs, including exceptional pairs.

Suppose D/R<=c, with c=.282 or c=.291 as specified below. Normalize b=b_j/R for a receiver j and e=1/R<=epsilon=1/997. Let B0=.051. Define rational thresholds depending on this actual receiving deficit:
    if b<=B0: Y_j=c/2-.032, delta_j=.032;
    if b>B0:  Y_j=c/2,       delta_j=500/50847=epsilon/(2B0).
Set X_j=Y_j+2e, P_j=b+delta_j, both normalized by R.

For every exact double on i,j, the shifted-product inequality is
    (x_i-1)(x_j-1)<=(b_i-1)(b_j-1)+1
in vertex units. In particular its minimum private miss is <=R*X_j. To see this, note b_i<=D-b_j, so the right side is at most R^2*b*(c-b)+1. For the small-b branch, b(c-b)<=B0(c-B0)<=Y_j^2 (since 2B0<=c and the constants satisfy the second inequality). For the large-b branch, b(c-b)<=(c/2)^2=Y_j^2. If both misses exceeded R*Y_j+2, the product of their decremented counts would exceed (R*Y_j+1)^2>=R^2*Y_j^2+1, impossible. This proof includes zero or one miss without needing to multiply inequalities of negative factors.

The common-list routing threshold P_j is also safe. We have b>=e, and P_j^2>=e+(b-e)^2: for small b use delta_j^2>=epsilon; for large b use 2*b*delta_j>=epsilon. Thus for any two alternate labels i,j, Cauchy-Schwarz, or the identity
    (e+u^2)(e+v^2)-(e+uv)^2=e(u-v)^2>=0,
gives P_i*P_j>=e+(b_i/R-e)(b_j/R-e), the normalized private cross-edge quota. For a missing pair in an owner row with two distinct alternate labels, their common missed lists cannot BOTH exceed the thresholds: their Cartesian product would contain more pairs than the possible G-edges between the private rows, giving two independent representatives and a support-capacity contradiction. If there is a single alternate label, the common missed list must be empty by the same capacity argument. Therefore every ordinary missing pair can be routed once to an alternate receiver j where its endpoints' combined contacts into C_j are >=r-b_j-R*P_j. This uses the support-two hypothesis on the participating nonprivate vertices, not on all nonprivate vertices of the core.

Let o_j be the actual total owners of receiver j; write o=o_j/R. For ALL ordinary pairs routed to receiver j choose the common denominator
    beta_j=R*(c-o+X_j)>0.
This bounds every endpoint's incidence in its sender class: a supported eligible exact owner has at most R*X_j private misses and at most D-o_j other owners, since sender and receiver owner sets are disjoint. A private endpoint or owner not supporting j only has partners among the eligible owners of that sender, and so is covered as well. If a row has high-support owners, they are counted in D-o_j but never as ordinary endpoints. Thus the same denominator is safe even in that case.

Write Z_j=number of ordinary missing pairs routed to j divided by beta_j, z=Z_j/R. Every ordinary routed pair touches an eligible owner supporting j, and each eligible owner accounts for <=beta_j pairs. Eligible owner sets from different senders are disjoint and exclude owners of j, so
    o+z<=a_j/R<=D/R<=c.

As in V82/V86, sample every endpoint x independently with probability its number of ordinary incidences routed to j divided by beta_j. The expected sample size is 2Z_j, the expected G-contact count into C_j is at least (r-b_j-RP_j)Z_j. The complement of G has clique number <=h, so the weighted Turan inequality bounds expected missing pairs within the sample by 2k Z_j^2, k=1-1/h. The hereditary quota applied to the receiver row plus sample gives the SAME surplus S_j of the entire row:
    S_j/R^2 >= (1-e+b-P_j-2o)*z - 2k*z^2
             = (1-e-delta_j-2o)*z-2k*z^2.
The incoming ordinary cost is beta_j Z_j=R^2(c-o+X_j)z. It is paid if
    c+Y_j+delta_j+3e+o+2kz<=1.
Since h>=2 and o,z>=0, o+2kz<=2kc. Also Y_j+delta_j<=c/2+500/50847. Thus sufficient is
    (3/2+2k)c+3/997+500/50847<1.                   (94.1)
If z=0 the ordinary incoming cost vanishes and S_j>=0 suffices.

All constants are exact rationals. For c=.282 and k<=1, (94.1) is strict. For c=.291 and k<=17/18 it is also strict. The small-row square condition holds in both cases. See Integrated.lean and exact_constants.py. Therefore every ordinary missing pair is paid, uniformly at every receiver, for:
    any h>=2, D/R<=.282; or
    2<=h<=18, D/R<=.291.
This argument is a written graph deduction from the actual V65 and V82/V86 premises, with scalar conditions in Lean; not an original-statement kernel theorem.

## 4. New V94: exception counting and consequences

Let M be total missing pairs in all enlarged owner rows, O the number of ordinary such pairs and Bbad=M-O the number of exceptional pairs. Let S=sum_j S_j. Since D=B+1,
    S=M-R.
Each ordinary pair was routed exactly once. Section 3 proves S>=O, even if higher-support owners exist. Hence
    Bbad>=R.                                       (94.2)
This is a necessary condition, not an assertion that all exceptional pairs can be paid.

If E=D, every nonprivate vertex has support two, so Bbad=0, contradiction. Thus any all-double weighted core has D/R>.282 (any rank), and D/R>.291 if h<=18.

The earlier V88 high-budget cover excludes D/r>=.245 for h=16 and D/r>=.28 for h=17. For every r>=998,
    .291*(r-1)/r >= .291*997/998 > .28.
Therefore every core of rank 16 or 17 with E=D is impossible. This is a whole-branch exclusion, including all budgets; it does not eliminate higher-support cores of those ranks.

In fact the same rank-16/17 branches cannot contain exactly one higher-support vertex v. The general V82 row-sum transversal bound gives all assigned misses <=.4R when h<=17 and D/R<=.291, because
    (.291)^2+4*(17-1)/997 < (.4)^2.
Indeed the normalized maximum pair-quota row sum is at most (h-1)/R+(D/R)^2/4, and V82's independent-transversal recurrence applies at the threshold .4R. The vertex v is the only possible exceptional endpoint and has exactly one owner; its row has at most D owners. Thus all exceptional missing pairs number at most .4R+D-1<R. This contradicts (94.2). The high-budget branch is already excluded. Consequently every remaining weighted core of rank 16 or 17 has at least two distinct higher-support vertices and F=E-D>=2. No claim is made for t>=2.

These are uniform new deductions for all r>=998. For h=18 and E=D the remaining budget satisfies .291R<D<.32r, subject to all other constraints; this is not a full rank-18 exclusion.

## 5. Residual domain and missing terminal lemma

At r=998 the following are safe residual bounds from the union of V88, V93 and V91, plus section 4. Bounds are necessary only, and other existing inequalities may cut them further.

| Rank | Necessary integer D interval at r=998 | Additional condition |
|---|---|---|
| 1..15 | empty | written low/high overlap |
| 16 | 191..244 | t>=2 |
| 17 | 187..279 | t>=2 |
| 18 | 183..319 | if E=D then D>=291 |
| 19 | 179..379 | if E=D then D>=282 |
| 20 | 175..419 | if E=D then D>=282 |
| 21 | 172..469 | if E=D then D>=282 |
| 22 | 168..538 | if E=D then D>=282 |
| 23..712 | not fully covered | e.g. V93 low bounds and V91 upper rank condition |
| 713..997 | empty | written V91 rank cap |

Here t=#nonprivate vertices with support >=3; no assumption that E=D is generally valid after pivot normalization. For all r the residual rank interval scales as in section 2. The support multigraph diagnostic at r=998,h=40,D=E=998 from V85 remains outside the new small-budget theorem and is not known to be eliminated. It is NOT a graph realization; no existence of a counterexample is asserted.

**Missing terminal lemma:** For every r>=998, no actual weighted minimal core in the remaining domain can exist. A sufficient way to prove it is to show that some row C_i admits b_i+1 exterior supported vertices A with m(C_i union A)<R, or to obtain a global contradiction by paying all missing pairs simultaneously. The exact-double ordinary-payment theorem only addresses the stated budget intervals, and the exceptional-pair inequality Bbad>=R does not contradict all t>=2 branches. The middle ranks and concentrated large budgets require a new graph argument. It is not sound to replace this lemma by a finite list of diagnostic failures, a conjecture that a cheap Hall assignment always exists, or an axiom.

If this terminal lemma were proved, the original reduction would show P(r) for every r>=998. That implication is the unified proof skeleton, NOT a proof of the lemma. Even P(998) alone would not establish a uniform cutoff; all r>=998 must be covered or a separately verified tail used.

## 6. Reproducibility and release decision

- Pinned parent V93 9fc0549d4acc4c9f1aaf53b5c1dba7ed8e42b5b6, successful run 49990184124, 248 declarations.
- V89/V90/V91 files copied without change from successful V91 commit 1ece8f2938fb566134c7ba04759eb376a8b4eac7, run 49980978140. Shared V88 baseline 234 declarations; these three modules add 32.
- One V94 workflow replays all existing exact Python certificates and checks a combined Lean file with 293 expected audited declarations. Status must be checked before claiming it passed.
- The full probability, graph-to-quota, Brouwer and interval-coverage deductions remain written, with separately verified scalar components. No new custom axiom is authorized.
- Original-statement Lean integration and independent Comparator remain incomplete; the upstream 1760 tail is not independently verified by this project.
- No record claim, no Tao submission, no breakthrough announcement. This manuscript consolidates the genuine partial proof, explicitly isolates the unproved obligation, and records the new V94 exclusions. Do not remove the qualification from the title or abstract.


## Addendum V95: packed exchange and explicit low-rank residual

V94's combined audit run 50043850013 succeeded (293 declarations, commit 5e02636760873e641a7a6643214dccfcb4c5dd40). The following additional written deductions are in [V95/PROOF.md](../v95/PROOF.md). They supersede the corresponding rank-16/17/18 bounds in section 5, not the terminal open obligation.

For h<=18 and D/r<=.32, the V78/V88 degree budget implies E<=.34r. Packing disjoint tight independent replacements in the private missed pools of each vertex of support size s proves S+sum deg(v)>=Dr+sum_v min_(i in supp(v))(a_i-b_i-1). This removes the prior higher-support degree-loss term and gives the necessary bound (r-D/4)F<=D^2/2-C0'. Combining the rank-16 budget D/r<.237 with the V93 coupled-payment certificate and union-bound thresholds for at most five supports eliminates that entire branch. Thus h=16 requires a support of size at least six and, using V94's two-high-vertex result, F>=5.

At r=998, the updated necessary bounds for h=16,17,18 are respectively D in [191,229], [187,273], [183,319]; F in [5,36], [2,71], [0,108]; E<=234,275,320. The exact quadratic tail test rules out h=16 for all r>=1177, h=17 for all r>=1393, and h=18 for all r>=1625. These are whole-rank tail exclusions, not coverage of the lower finite ranges or the higher ranks.

V95 adds ten scalar declarations and an exact arithmetic replay, for 303 expected audited declarations. The graph packing and complete proof chain remain written rather than fully formalized. The global terminal lemma is still open; do not announce a cutoff or claim a full proof on the basis of this addendum.

## Addendum V96: local weights and tightened residual

V95 corrected run 50077388248 passed 303 declarations. [V96/PROOF.md](../v96/PROOF.md) proves the local weighted packed-exchange loss inequality for all support sizes and ranks, and retains the gain in V95's low-rank scalar envelope. The exact covers imply D/r<.222,.267,.306 at h=16,17,18. At h=16 maximum support <=6 is excluded by the V93 finite-ratio and coupled-payment proof; hence F>=6 and a support of size at least seven. The rank-16 tail now excludes all r>=1172. At r=998 the necessary D intervals are [191,221], [187,266], [183,305]. These supersede the corresponding V95 bounds. The rank-40 diagnostic is still not contradicted by the new scalar budget. The local graph deductions and the exact interval argument are not fully formalized. V96's 311-declaration audit must pass before counting it. All unresolved terminal obligations remain, and the original cutoff theorem is not proved.

## Addendum V97: shared mixed payment closes ranks 16 and 17

The V96 combined audit succeeded (311 declarations, run 50079055583). [V97/PROOF.md](../v97/PROOF.md) proves a new sufficient payment lemma using a single independent receiver sample with two denominators: ordinary pairs of exact doubles/private vertices use a smaller private-miss and contact bound, and exceptional pairs use the arbitrary-support finite-transversal thresholds. Shared occupancy and the weighted-excess cap bound the total and exceptional pair masses simultaneously, and the refined owner quota controls the receiver deficit. The scalar sufficient test is nonpositivity at the two endpoints of a convex quadratic. Thirteen exact rational bands, each with a uniform quadratic bound on F/R and finite-transversal recurrences, cover all remaining budgets at ranks 16 and 17 and the rank-18 lower range D/R<=.217. Hence all ranks 1..17 are excluded in the written weighted class for all r>=998. The rank-16/17 residual ranges in earlier addenda are superseded. At h=18,r=998 the necessary D range is 217..305, still subject to the earlier bounds. The unresolved range at r=998 is now h=18..712. The concentrated rank-40 diagnostic remains outside the new argument. V97 adds eight scalar lemmas, with 319 expected audited declarations. The new graph-to-sampling argument is written, not fully formalized. The terminal universal contradiction, original-statement Lean integration, and independent Comparator remain open. No cutoff or record announcement is justified.

## Addendum V98: individual denominators eliminate the prior heavy diagnostic

V97 audit run 50098486675 succeeded (319 declarations). [V98/PROOF.md](../v98/PROOF.md) proves a sufficient certificate for any exact-double support multiset using precise alternate routing, conditional owner caps and per-owner quantile denominators. Each routed pair has one weight; a single receiver sample controls its effective cost. The global shortfall criterion sum L_j<R replaces the unnecessary requirement L_j=0 for every receiver. The exact outward-rounded integer-grid replay certifies 3,331,619 prefix margins for the modified V85 rank-40 diagnostic, with total shortfall 1567699053579/2000000000<997 and strict margin 426300946421/2000000000. This supersedes statements that this specific support multiset survives the current integrated certificates. It is not a universal proof for its deficit pattern, other exact-double profiles or arbitrary higher supports. A separate two-row tangent inequality combines actual cross contacts and owner costs, but is not used in that elimination. V98 expects 325 audited helper declarations; the actual graph deduction remains written. Ranks 18..floor((5r-5)/7) and the uniform terminal exclusion remain incompletely covered. No unconditional cutoff 998, terminal Lean theorem, independent Comparator or announcement is justified.

## Addendum V99: support-weighted mixed payment excludes rank 18

V98 audit run 50106123726 passed 325 declarations and the exact heavy diagnostic replay. [V99/PROOF.md](../v99/PROOF.md) derives size-dependent private and alternate thresholds, a shared sender owner cap, a single weighted sample, the excess cost bound sum(q*w)/R<=F/R, and a concave majorant of support-size gains. Its actual-colour moment and piecewise quadratic certificate bound global normalized shortfall across nineteen consecutive D/R bands [.217,.305] by 24771233272831/45922817000000000<11/20000<1/1623. V95 already gives r<=1624 at rank 18. The final D/R>.305 range splits into F=0 (zero shortfall through .3064) and F>=1 (r<=1044, so the exact V96 packed cover of D/r in [.3046,.306] with f0=1/1044 excludes it). Thus all rank-18 weighted cores are excluded in the written argument uniformly for r>=998. The earlier rank-18 residual intervals are superseded. The residual rank range at r=998 is now 19..712. V99 adds eight scalar lemmas, expected audit count 333; CI confirmation and graph-to-Lean integration are still required. Other concentrated profiles, universal coverage, original-statement Lean integration and independent Comparator remain open. No cutoff or record announcement is justified.

## Addendum V100: one global endpoint mass budget

V99 audit 50123250450 passed 333 declarations and the rank-18 certificates. [V100/PROOF.md](../v100/PROOF.md) strengthens rank-19 degree accounting: E<=.39r and total packed-exchange loss <=rF/1500. Its exact upper-budget interval replay excludes D/r>=.351 at rank 19. A receiver-independent pair denominator equal to its sender owner count plus the maximum actual assigned miss of its endpoints implies a single endpoint incidence bound across ALL receivers. Consequently total pair mass <=D and total support-excess-weighted pair mass <=F, without duplicating budgets across receivers. Nine exact global affine certificates exclude D/R in [.179,.212], and the previous V93 lower bound covers the smaller budgets. A positive quadratic tail gives r<=1603 for any remaining rank-19 core; at r=998, 212<=D<=350. This is partial rank-19 coverage, not an exclusion of that rank. The general mass lemma applies at arbitrary rank, but the tested numerical certificate does not. Expected V100 combined audit: 340 declarations. Graph integration, universal exclusion, original-statement Lean theorem and independent Comparator remain incomplete; no cutoff or announcement is justified.

## Addendum V101: two-endpoint occupancy and complete rank-19 exclusion

V100 run 50125924899 succeeded with 340 audited declarations and the exact partial rank-19 coverage. [V101/PROOF.md](../v101/PROOF.md) counts both endpoints of owner-owner pairs, obtaining Z1_j+2Z2_j+o_j<=D and the analogous global bound. The globally shared support-excess budget remains valid. The refined moment uses separate private-owner and owner-owner thresholds. A mixed concave hull controls the excess-priced gains at the actual mass-dependent mean-excess bound f/z, with local owner occupancy depending on the owner-owner fraction. The remaining piecewise affine-plus-nonnegative-reciprocal score is convex on every piece. Nine exact closed bands [.212,.3514] pass all 9000 combined boxes, every hull-majorant check and the global scaled excess bound <1. V100 excludes smaller budgets and D/r>=.351; the scales overlap for all r>=998. This closes rank 19 in the written weighted class for arbitrary support sizes. The residual rank range at r=998 is now 20..712. V101 adds seven scalar lemmas, expected combined audit count 347, not a completed original-statement Lean proof. Full graph formalization, universal elimination of remaining ranks, unconditional cutoff, independent Comparator and announcement remain open. No submission is justified.

## Addendum V102: partial exchange credits for ranks 20–22

V101 run 50128984469 passed 347 audited declarations and the rank-19 replay. [V102/PROOF.md](../v102/PROOF.md) proves a general packed-exchange inequality retaining a fraction eta of the top-pair pivot gain and charging explicit losses ell*rF+beta*rD. The safe E/r caps are .45,.53,.67 at h=20,21,22; the rank-22 nonzero V78 correction is included. Exact interval covers (174097 accepted boxes) give D/r<.401,.458,.535 respectively. Thirteen V101-style mixed-hull bands (15000 combined boxes) exclude D/R<=.309 at h=20 and <=.270 at h=21, using previous V93 lower bounds. Positive quadratic tails exclude h=20 for all r>=1302 and h=21 for all r>=1619. At r=998 the necessary D ranges are [309,400], [270,457], [168,533] respectively, not graph realizations. No entire new rank is closed. V102 adds eight scalar declarations, with 355 expected in CI. The graph-to-budget and interval arguments remain written; the original-statement Lean integration, universal exclusion, independent Comparator and release remain open. No cutoff or record announcement is justified.

## Addendum V103: owner-free anchor mass and coupled budgets

V102 run 50132253775 replayed all exact covers and checked the eight proof bodies, but failed the strict unused-variable linter. The corrected binder is included in V103. [V103/PROOF.md](../v103/PROOF.md) proves nine sharper F/R caps for the residual rank-20 budget (30345 accepted interval boxes), and an independent mass cutoff from the quota on the private clique without owners plus a scaled sample. Four exact two-endpoint bands exclude D/R in [.309,.316]. The positive quadratic tail gives r<=1277 at h=20. At r=998 the necessary D range is now [316,400]; rank-21/22 bounds remain unchanged. Two additional general coupled-budget inequalities constrain the receiver's own excess versus exterior sample excess and the actual sender price versus private-owner mass, but have not yet yielded complete coverage. V103 adds five scalar declarations (360 expected in CI); full graph integration, universal elimination of remaining ranks, unconditional cutoff, independent Comparator and release remain open. No cutoff or record announcement is justified.

## Addendum V104: Mantel capacity and F>=4 at rank 20

V103 run 50135548656 succeeded with 360 audited declarations. [V104/PROOF.md](../v104/PROOF.md) proves three simultaneous capacity inequalities for arbitrary support sizes: o+Z1+3Z2<=D+2Q, o+Z1+4W<=D, o+Z1+2Z2+(7/5)W<=D+Q, where W is ordinary weak owner-owner mass. They follow from a finite threshold-layer Mantel bound on the same-alternate groups and the private mass already spent. The new common group row budget (104.2) is another general restriction. An exact continuous-domain outward interval verifier proves local priced shortfall <=.000166*b with price .3 for all rank-20 cores having F<=3; summation contradicts 1<=61571877/62500000<1. Hence F>=4 at h=20. Using this fact, 165414 accepted V102 envelope boxes exclude D/r>=.396. At r=998 the necessary D range is now [316,395] and F>=4 at rank 20; r<=1277 still holds. Exploratory larger-F coverage remains incomplete. V104 adds nine scalar lemmas, expected combined audit count 369. The new graph steps remain written, not a fully integrated original-statement Lean theorem. Universal exclusion, cutoff 998, Comparator and announcement remain open. No submission is justified.

## Addendum V105: analytic energy budget and self-improving caps

V104 run 50140891115 succeeded with 369 audited declarations. [V105/PROOF.md](../v105/PROOF.md) eliminates the two ordered-deficit coordinates from V102 by completing squares, giving the necessary analytic budget J_h=rE-beta*rD-ell*rF-D^2/4-E^2/[4(A-1)]+2r-r(h-1)(h-2)+2-4h<=0, A=3-(1-eta)^2/(4eta). Thirteen exact lower-budget bands (16800 combined boxes) extend the D/R lower exclusions to .346,.282,.260 at ranks 20,21,22. An exact finite bootstrap of this budget with sharper packed residual losses yields E/r<=.401,.459,.539, D/r<.396,.458,.523 respectively, and retained gain eta=1,.9493,.82119. Final positive tails give r<=1118,1500,1786. At r=998 the necessary D intervals are [345,395],[282,456],[260,521] with F maxima 43,138,208 and F>=4 at h=20. Another general weighted Mantel inequality gives sum_j(Z1_j+2Z2_j+2S_j^str)<=D, with its receiver-specific consequence; it is not used in the above exclusions. V105 adds eight scalar lemmas, expected combined audit count 377. These results remain partial: no entire new rank is closed, no terminal original-statement Lean proof, unconditional cutoff 998 or independent Comparator exists. No announcement or submission is justified.

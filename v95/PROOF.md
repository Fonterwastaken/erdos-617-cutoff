# V95 — packed independent exchanges pay the whole weighted degree deficit

Status: partial mathematical result, not a proof of cutoff 998. Parent V94 commit 5e02636760873e641a7a6643214dccfcb4c5dd40, [run 50043850013](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/50043850013), passed the combined audit of 293 declarations and exact arithmetic replay. The new scalar lemmas require their own successful audit.

## 1. Scope and prior excess cap

Use the actual weighted minimal core in V94/UNIFIED_PROOF.md, with minimum-total-degree maximum independent pivots, 3<=h<=18, D/r<=.32, r>=998, E<=r, F=E-D. Let C=ceil(r(h-1)/(r-h+1))<=18. Define b_i, a_i, w_i=r-b_i-1+a_i>=r, P=sum b_i*a_i, Q=sum b_i^2, and S_i=sum_(x in C_i)(deg(x)-w_i)>=0, S=sum S_i. In this section C denotes the scalar, while C_i denotes a private clique.

The V78 degree-exchange budget with the V88 Brouwer correction uses
    C0'=rD+D+2r-r(h-1)(h-2)+1-4h.
Since Z=max(0,D-r+b1+b2)=0 (b1+b2<=D-1 and 2D<r), discarding the nonnegative gain gives
    C0'+Q-P+(r-D-C)F<=0.
Since 4(P-Q)<=sum a_i^2<=D(2D+F), it follows that
    (r-5D/4-C)F<=D^2/2-C0'.
Here C0'>=rD-272r, C/r<=.019, 272/r<=.273. Therefore d=D/r, f=F/r satisfy
    (.981-1.25d)f<=.5d^2-d+.273.
The coefficient is positive for d<=.32. If d+f>.34, the left side exceeds (.981-1.25d)(.34-d). Its difference from the right side equals
    .75d^2-.406d+.06054
      = .75(d-203/750)^2 + .005594666... >0.
The final decimal is merely an illustration; its exact value is 2098/375000. Thus E<=.34r. This is a uniform consequence for every actual core in the stated regime, not an assumed upper bound on E.

## 2. Packed independent replacements for arbitrary support size

Let v be nonprivate with support T, s=|T|>=2, q=s-1. Put tau_v=min_(i in T) w_i=r+g, t=(tau_v-deg(v))_+. Let N be the set of vertices in the supported private cliques missed by v. Because v and untouched pivots extend any independent s-set in N to an independent h+1-set, alpha(G[N])<=q.

If t>0, then
    |N|>=sr-B_T-deg(v)=(s-1)r-B_T-g+t,
where B_T=sum_(i in T)b_i<=D-1. Successively remove disjoint independent sets of size q from N until the residual N0 has independence <=q-1. Let p be the number of removed sets.

If s=2, all missed vertices can be removed (q=1), hence N0 is empty. If s>=3, apply the continuous multi-colour Turan comparison to the residual, whose selected-colour independence is at most a=s-2 and whose other colour independences are at most r. The ordinary bound for a graph on n vertices of independence <=a is 2e>=n^2/a-n. Summing over the selected and R foreign colours gives n(r-a)<=arR. Thus
    |N0|<=ar+ar(a-1)/(r-a)<=ar+C(a-1).
This yields in all cases
    qp=|N|-|N0|>=r-B_T-g+t-C*max(0,s-3).
Write L=r-B_T-g-C*max(0,s-3).

Each removed independent q-set consists of vertices in distinct supported private cliques, since each private clique is complete. Together with v it is a tight independent replacement for the s pivots on T. The minimum-total-degree pivot choice gives that the sum of private surpluses in this q-set is at least w_i-deg(v), where i is the sole supported label not represented by the q-set. This is at least tau_v-deg(v)=t. Since the q-sets are disjoint and every private surplus is nonnegative,
    q*sum_(i in T)S_i >= qp*t >= (L+t)*t.

For s=2 or 3, g<=D, hence L>=r-2D>=.36r>=E. For 4<=s<=18, we also have g<=sum_(i in T)a_i/s<=(D+E)/s<=.66r/s. Therefore
    L/r>=.68-.019(s-3)-.66/s>=.34.
The last inequality is the exact quadratic inequality .019(s-3)s+.66<=.34s on [4,18]; it follows from concavity of the difference and the two endpoint inequalities. Thus L>=E for all support sizes. When t=0 the payment conclusion is trivial even without the pack.
Consequently E*t<=q*sum_(i in T)S_i for every v. Sum over W. Since sum_v q=E and all S_i>=0, the right side is at most E*S. Divide by E>0:
    S>=sum_v (tau_v-deg(v))_+.
In particular
    S+sum_(v in W)deg(v)>=sum_v tau_v
      =Dr+G,   G=sum_v min_(i in supp(v))(a_i-b_i-1)>=0.       (95.1)

This pays every nonprivate degree deficit, including higher-support vertices, without assuming that a pivot exchange preserves support size or weighted excess. The exchanges here only use minimum-total-degree among all maximum independent sets of the same graph. No minimality of the exchanged frame is needed. The packing and multi-colour Turan comparison are written graph deductions, not a completed Lean graph theorem.

## 3. Improved global degree budget

The private baseline is hr(r-1)-(2r-1)(D-1)+Q+r(2D+F)-P. Add (95.1) and use V88's global upper degree sum. Rearrangement gives
    C0'+Q-P+rF+G<=0.                                  (95.2)
The previous higher-support loss term D F+C F is removed; the min-pivot gain G is retained. In particular
    (r-D/4)F<=D^2/2-C0'.                               (95.3)
This is valid uniformly in the stated h<=18,D/r<=.32 regime. By V88, every hypothetical core of rank 16,17,18 lies in this regime. At r=998, combining (95.3) with the V93 lower bounds and V88 high-budget bounds gives the following necessary integer maxima (not graph realizations):
    h=16: D<=235, F<=36, E<=235;
    h=17: D<=275, F<=71, E<=275;
    h=18: D<=319, F<=108, E<=320.
The companion checker enumerates all integer D in those already proven ranges and computes the exact floor upper bound on F. Other inequalities can reduce these maxima further.

## 4. Every rank-16 core must have a support of size at least six

At h=16, r>=998, write d=D/r and f=F/r. As in V88,
    C0'/r^2>=d+(d+2-210)/998-63/998^2.
From (95.3),
    d+(d+2-210)/998-63/998^2+(1-d/4)f<=d^2/2.
For .237<=d<=.32, the difference between the part independent of f on the left and d^2/2 is positive at d=.237 and increasing: its increment from .237 is (d-.237)(1+1/998-(d+.237)/2)>=0. Therefore d<.237 and D/(r-1)<=.238 for all r>=998.

Suppose all nonprivate supports have at most five labels. For m private lists, the sum of pairwise cross quotas divided by R^2 is at most
    binom(m,2)/R + (1-1/m)c^2/2,
where c=.238 bounds D/R and we used sum b_i/R<=c and Cauchy-Schwarz for sum b_i^2. The expression is nondecreasing in m. Hence independent uniform representatives and the union bound give an independent transversal whenever all m lists have size >XR, with
    X=.180798, X^2>=10/997+(2/5)c^2
for m<=5. For routing a missing pair in an owner row, the union of alternate supports contains at most 2(5-1)=8 labels; the same proof at
    P=.229927, P^2>=28/997+(7/16)c^2
gives the common-missed-list threshold P*R. Single alternate labels have an empty common missed list by support capacity. For both applications the selected representatives together with the original vertex or pair would violate support capacity, so the thresholds bound the actual assigned misses and allow routing every missing pair.

Apply V93's receiver-specific denominator R(c-o+X), shared occupancy o+z<=c, and actual-colour moment with a=1-P-1/997, k=15/16. Its scalar cubic certificate coupledPay requires a split B0=.099. The six exact conditions on the polynomial coefficients and the large-deficit margin are all strict where required, as checked by exact_constants.py and the new Lean declaration. Therefore every receiver pays every incoming missing pair. Summing gives the contradiction sum S_j=sum m_j-R>=sum m_j. This uses all missing pairs, not V94's ordinary-pair-only theorem. Thus no rank-16 core with maximum support size <=5 exists.

Combined with V94, every remaining rank-16 core must have at least two higher-support vertices, at least one with six or more supports. Its F is therefore >=(6-2)+(3-2)=5. At r=998, applying F>=5 to (95.3) gives a further restriction on the D upper bound (see exact checker).

## 5. Finite tails for ranks 16, 17 and 18

Use (95.3) and define the polynomial
    J(r,h,D,F)=rD+D+2r-r(h-1)(h-2)+1-4h+(r-D/4)F-D^2/2.
Necessarily J<=0. In the regime D<=.32r, J increases in F. After substituting a lower bound F0<=F with F0<=r, it is increasing in D: for D0<=D its difference is
    (D-D0)*(r+1-F0/4-(D+D0)/2)>=0.
By V93, D>.191R, .187R, .183R at h=16,17,18 respectively. By V94/V95 take F0=5,2,0 respectively. At r=998, the exact checker now gives:
    h=16: 191<=D<=229, 5<=F<=36, E<=234;
    h=17: 187<=D<=273, 2<=F<=71, E<=275;
    h=18: 183<=D<=319, 0<=F<=108, E<=320.
All are necessary bounds only.

Substitute the corresponding D0=c*(r-1) and F0 in J. This is a quadratic A*r^2+B*r+C. Exact rational arithmetic gives A>0, 2*A*r0+B>0 and J(r0)>0 at:
    h=16: r0=1177;
    h=17: r0=1393;
    h=18: r0=1625.
Hence J(r)>0 for every r>=r0, by the difference identity (r-r0)*(A*(r-r0)+2*A*r0+B)>=0. This contradicts (95.3). So all potential rank-16 cores have 998<=r<=1176; rank-17 cores have 998<=r<=1392; rank-18 cores have 998<=r<=1624. This covers the full support class above those thresholds, not the finite ranges below them, and not higher ranks. The exact polynomial coefficients and margins are replayed by exact_constants.py.

## 6. Verification and remaining terminal gap

PackedExchanges.lean checks the scalar cap, polynomial support bound, finite sum payment, rank-16 budget and exact thresholds. The finite independent-set packing and graph-to-budget derivation above are written, not fully integrated Lean. This branch does not exclude arbitrary support sizes at h=16 or all medium ranks, and does not address the high-budget h=40 diagnostic. No universal original-statement cutoff 998, terminal Lean proof, independent Comparator or announcement is justified.

V95 strengthens the unified V94 proof but does not close its missing terminal lemma. A successful auxiliary audit cannot discharge that lemma. No final submission is made.

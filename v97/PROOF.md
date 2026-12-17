# V97 — simultaneous ordinary/exceptional payment closes ranks 16 and 17

**Status: partial mathematical result, not a proof of cutoff 998.** Parent V96 commit 95fca5dfc3b6a27ba8545d4e9f96fd5c93891607 passed [run 50079055583](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/50079055583), 311 audited declarations and the exact arithmetic replay. The new V97 graph argument is written below; its scalar interfaces and exact arithmetic are separately checked. It does not assert an end-to-end kernel proof or a priority claim.

## 1. Setting and result

Use the actual weighted minimal core of V77–V96, with r>=998, rank h, private cliques C_i of order r-b_i, D nonprivate vertices, weighted excess E<=r and F=E-D. All b_i>=1, sum b_i=D-1, and all nonprivate supports have at least two labels. Every independent set supported within J has size at most |J|. The hereditary missing-pair quota is m(X)>=R(|X|-r), R=r-1, and alpha(G)=h. All actual original colour independence bounds are retained.

The new conclusion is that **no such weighted core of rank 16 or 17 exists for any r>=998**, regardless of the maximum support size. At rank 18, D/R<=.217 is impossible. The remaining middle/high ranks are not excluded.

## 2. A reusable mixed-payment lemma

Assume bounds D/R<=c and F/R<=f, with 0<f<=c. Put e=1/R<=epsilon=1/997 and k=1-1/h. Use the same minimum-private-miss assignment as V82; each nonprivate vertex has exactly one owner i among its supported labels. Let o_j be the actual number of owners at row j and A_j=C_j union its owners. Its missing-pair count is m_j and its quota surplus is
    S_j=m_j-R(o_j-b_j)>=0.
Then
    sum_j S_j=sum_j m_j-R.
Here S_j is a missing-pair surplus, not the private degree surplus from V95.

Call a missing pair in A_i ordinary if neither endpoint is a vertex of support size >=3, exceptional otherwise. Every missing pair has a nonprivate endpoint since C_i is a clique.

Let X,P be safe normalized upper thresholds respectively for the minimum assigned miss of every nonprivate vertex and for common missed lists among the alternate labels of every missing pair. These thresholds can come from the V93 finite-ratio recurrence on at most h and h-1 lists respectively. Assume X>=Xd where
    Xd=c/2+2*epsilon,
    Pd_j=b_j/R+1/30,
    H=X-Xd>=0.
For every exact double its assigned miss is <=R*Xd: the V65 shifted product is bounded above by (D/2)^2+1, since b_i+b_j<=D. If both misses exceed R*Xd>=D/2+2, the product of their decremented counts exceeds this bound. This includes zero or one miss without multiplying negative factors.

Every ordinary pair can be routed once to an alternate receiver j where its two endpoints have combined contacts into C_j at least r-b_j-R*Pd_j. For one alternate label the common missed list must be empty by tight support capacity. For two alternate labels, the thresholds satisfy
    Pd_i*Pd_j >= e+(b_i/R-e)(b_j/R-e).
Indeed Pd_i^2>=e+(b_i/R-e)^2 since epsilon<=1/900 and b_i/R>=e; apply the square-product identity of V94 (or Cauchy-Schwarz). If both common missed lists exceed their respective thresholds, the private cross-edge quota gives a nonadjacent representative pair, contradicting support capacity. There can be at most two alternate labels for an ordinary pair. An exceptional pair is routed once using the general P threshold: its alternate union excludes the owner label and contains at most h-1 labels, and an independent transversal of all common missed lists would violate support capacity. It therefore has combined contacts into its receiver C_j of at least r-b_j-RP. Every routed pair has at least one owned endpoint supporting its receiving label, including when the exceptional endpoint itself does not support the receiver.

### 2.1 One sample with two denominators

Fix receiver j and write o=o_j/R, b=b_j/R. Define
    beta_d=R(c-o+Xd),
    beta_H=R(c-o+X).
Both are positive, and beta_H>=beta_d. For each endpoint x outside A_j, let
    p_x= (number of its incoming ordinary incidences)/beta_d
          +(number of its incoming exceptional incidences)/beta_H.
An endpoint belongs to exactly one sender row (private cliques and owner sets are disjoint). We have 0<=p_x<=1, as follows.

* A private endpoint is paired only with owners in its sender row, at most D-o_j<=R(c-o). Both denominators dominate that number.
* An exact-double owner has at most R*Xd ordinary private misses and at most D-o_j other owner partners of either class. All of its private misses belong to ordinary pairs. Both denominators are >=R(c-o+Xd). Thus its weighted incidences are <=1.
* A higher-support owner has only exceptional pairs, at most R*X private misses and at most D-o_j other owner partners. Its denominator beta_H bounds the sum.

These statements are about missing pairs within the enlarged sender row; no adjacency assumptions between owner sets are made. In particular there is no separate sample, duplicated receiver surplus or assumption of independence between pair events.

Let Z_d be the count of ordinary pairs routed to j divided by beta_d, and Z_H the corresponding exceptional mass divided by beta_H. Set z=(Z_d+Z_H)/R and u=Z_H/R. Then
    0<=u<=z, o+z<=c, u<=f.
To prove the shared occupancy, charge each scaled routed pair to an eligible endpoint supporting j, whose owner is not j. The total charge at that endpoint is <=p_x<=1. All such endpoints are among the a_j nonprivate vertices supporting j, disjoint from the o_j owners at j. Thus Z_d+Z_H+o_j<=a_j<=D. To bound exceptional mass, charge each exceptional pair instead to one of its higher-support endpoints (it need not support j). Again its total charge is at most p_x<=1, and there are at most F higher-support vertices in the entire graph, because each consumes at least one unit of F. Hence Z_H<=F. These are two simultaneous bounds on the same pair masses; neither requires that the designated endpoints agree.

Independently include each exterior endpoint x with probability p_x. Expected sample size is 2Rz. Linearity of expectation and the actual routing bounds give expected contacts into C_j at least
    R^2[(1+e-b-Pd_j)(z-u)+(1+e-b-P)u].
By weighted Turan (V86, the complement has clique number <=h), the expected number of missing pairs within the sample is <=2kR^2 z^2. The hereditary quota on A_j union the sample gives, after averaging and dividing by R^2,
    S_j/R^2 >= (1-e+b-2o)z-2kz^2-Pd_j(z-u)-Pu.
This is one lower bound for the actual surplus S_j of the entire row, based on the single mixed sample.

The total incoming cost at j, normalized by R^2, is exactly
    (c-o+Xd)(z-u)+(c-o+X)u.
Using Pd_j=b+1/30, sufficient for its payment is
    (c+epsilon+o+2kz+A-1)z+(X+P-A-b)u<=0,             (97.1)
where A=Xd+1/30. Replacing the actual e by epsilon is safe since z>=0.

### 2.2 Refined owner quota

Let v be the number of higher-support owners at j divided by R. Then v<=F/R<=f. Its owner's private missed-pair bound differs from that of the exact doubles:
    m_j/R^2 <= Xd*o+(X-Xd)*v+o^2/2.
The last term bounds all unordered missing pairs between owners, without requiring any additional structure. The quota m_j/R^2>=o-b and o<=c give
    L*o<=b+H*f,
    L=1-Xd-c/2.
This remains valid if o<b or if the row has no owners.

### 2.3 Exact two-endpoint test

Define
    B=X+P-A-L*c+H*f,
    T=2k-1,
    J=2*c+epsilon+A-1.
Suppose 0<=L<=1, T>=0, B>=0, and
    J+B+(T+L)f<=0,                                  (97.2)
    T*c^2+(J+L*f)*c+B*f<=0.                         (97.3)
The left side of (97.1) is at most
    J*z+T*z^2+(B+L*z)u.
The difference between this upper bound and the left side of (97.1) is exactly
    (c-o-z)(z-L*u)+(b+H*f-L*o)u,
nonnegative by shared occupancy, 0<=u<=z, 0<=L<=1 and the refined owner quota.

For z<=f, use u<=z, B+Lz>=0 and T+L>=0. The upper bound is at most
    z[J+B+(T+L)z]<=0
by (97.2). For f<=z<=c, use u<=f to bound it by the convex quadratic
    T*z^2+(J+L*f)z+B*f.
Its value at f is f[J+B+(T+L)f]<=0 and its value at c is nonpositive by (97.3). Thus it is nonpositive on the entire closed interval. No maximum search, independent worst-case owner/mass assignment or approximation is needed.

This proves (97.1), so S_j pays all incoming pairs, simultaneously ordinary and exceptional, for every j. Summing contradicts
    sum_j S_j=sum_j m_j-R
since every missing pair is routed once and R>0. The lemma is valid for arbitrary support sizes whenever the stated numerical bounds and transversal thresholds hold. The scalar proof is MixedPayment.lean; the sampling, routing and actual graph quota deductions above are written.

## 3. Obtain f from the existing degree budget

For h<=18 and D/r<=.32, V95 proved the necessary inequality
    J0(r,h,D,F)=rD+D+2r-r(h-1)(h-2)+1-4h
                 +(r-D/4)F-D^2/2 <=0.
V96 shows this regime holds for every hypothetical core of rank 16,17,18. If D/R>=l and F/R>=f, then by V95.budgetMonotone with D0=lR and F0=fR,
    J0(r,h,D,F)>=J0(r,h,lR,fR).
The polynomial on the right is quadratic in r. The exact verifier checks its positive leading coefficient, positive derivative at r=998, and strictly positive value at r=998. Therefore it is positive for every r>=998 (use V95.positiveTail). Contradiction. Thus D/R>=l implies F/R<f on each certified band. This uses a rigorous polynomial tail check, not an extrapolation from r=998.

For each band [l,c], also certify the finite-ratio thresholds X,P of V93 with positive downward-rounded factors q_m through m=h and m=h-1. The endpoint bound
    rho_m=max(c^2/4,(m-1)/997+(c-(h+1)/997)^2/4)
is safe for every r>=998 in the band, as proved in V93. Check rho_m<=X^2 q_(m-1)(1-q_m) (and analogously for P). This proves the requisite independent transversals, with no upper bound on support size except h.

## 4. Exact coverage

The following are exact decimals (all rational, not floating-point tolerances). Each row has positive small-branch and large-branch margins in (97.2),(97.3) and an exact positive budget-tail certificate. The checker verifies every recurrence inequality with Fraction arithmetic.

| h | l | c | f | X | P |
|---:|---:|---:|---:|---:|---:|
|16|.191|.223|.0376|.2863|.2799|
|17|.187|.228|.0725|.2952|.2889|
|17|.228|.250|.0388|.3099|.3039|
|17|.250|.261|.0211|.3175|.3117|
|17|.261|.267|.0124|.3218|.3160|
|17|.267|.268|.0077|.3225|.3167|
|18|.183|.197|.1095|.2820|.2754|
|18|.197|.205|.0979|.2866|.2802|
|18|.205|.210|.0914|.2896|.2832|
|18|.210|.213|.0873|.2914|.2851|
|18|.213|.215|.0849|.2926|.2863|
|18|.215|.216|.0833|.2932|.2869|
|18|.216|.217|.0825|.2938|.2875|

All rows were checked with exact rational arithmetic locally. See mixed_cover.py for reproduction, including strict positivity of each quadratic tail and the two margins. Margins are not claims of distances from realizable graph counterexamples.

V93 excludes D/R<=.191 at h=16 and D/R<=.187 at h=17. V96 gives D/r<.222 at h=16 and D/r<.267 at h=17, so respectively D/R<.223 and D/R<.268 for all r>=998. The rows for each rank cover the remaining closed intervals without a gap. Hence **ranks 16 and 17 are fully excluded in the actual weighted minimal core class**. This includes all higher-support vertices, not only supports of a bounded size. The rank-16/17 positive tails from V95–V96 are consequently redundant as separate residual cases.

Rank 18 previously had D/R>.183. The seven new adjacent intervals prove D/R>.217, so at r=998 necessarily D>=217 (because .217*997=216.349). The previous D/r<.306 still holds. This does not close rank 18.

## 5. Remaining terminal obligation

In the written weighted theory, ranks 1..17 are now excluded, and V91 excludes h>floor((5r-5)/7). At r=998 the not-completely-excluded ranks are 18..712. No new claim is made for concentrated rank-40 configurations, all r>=998, or the upstream 1760 tail. The full graph proof and original-colouring reduction are not integrated in Lean; the new module supplies eight scalar declarations. The expected combined audit count is 319, not a completed terminal theorem. Independent Comparator and any announcement remain blocked by the universal missing contradiction.

The purpose of V97 is to combine two payment classes rigorously in one sample, not to assert an unproved universal selector. No cutoff or record submission is justified.

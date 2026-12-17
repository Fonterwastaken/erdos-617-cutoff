# V96 — local packed-exchange weights and tightened low-rank coverage

Status: partial mathematical progress, NOT a proof of cutoff 998 or a completed release gate. The corrected V95 audit [50077388248](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/50077388248) at 32f4898b41d8722e4b41383ddbb5ce2cebb21417 succeeded with 303 declarations and exact arithmetic replay. The first run failed only the unused-hypothesis linter; all ten proof bodies had standard axioms. V96 adds eight scalar declarations and exact arithmetic. Written graph steps and interval coverage are not an integrated original-statement Lean proof.

## 1. General local packed-exchange inequality

Retain the actual weighted core and notation of V94–V95, but do not assume h<=18 or D/r<=.32 for this section. Write q_v=|supp(v)|-1>=1, E=sum q_v, w_i=r-b_i-1+a_i, tau_v=min_(i in supp(v)) w_i=r+g_v, t_v=(tau_v-deg(v))_+, and C=ceil(r(h-1)/(r-h+1)). For each private row let S_i be the sum of its nonnegative degree surplus above w_i. Put S=sum_i S_i.

The disjoint tight replacement packing of V95 section 2 proves, without its final low-rank numerical assumptions,
    q_v * sum_(i in supp(v)) S_i >= (L_v+t_v)*t_v,
    L_v=r-sum_(i in supp(v)) b_i-g_v-C*max(0,|supp(v)|-3).
For t_v=0 the inequality is immediate. Otherwise greedily pack independent q_v-sets in the missed private pool. Each set plus v replaces the supported pivots. The remaining pool has independence at most q_v-1, and its size is bounded by the actual-colour Turan comparison. Each disjoint pack pays at least t_v in private surplus. This is precisely V95's packing argument before using L_v>=E, and is valid even when L_v is negative.

Define the local weighted incidence
    W_i=sum_(v: i in supp(v)) q_v,
    M_v=max_(i in supp(v)) W_i.
Then 0<M_v<=E. For each fixed label i,
    sum_(v: i in supp(v)) q_v/M_v<=sum_(v: i in supp(v)) q_v/W_i=1
if W_i>0; when W_i=0 the sum is empty. Multiplying the packing inequality by 1/M_v and summing therefore yields
    S>=sum_v (L_v+t_v)*t_v/M_v.
For t>=0, the completion of a square gives
    t-(L+t)*t/M <= max(0,M-L)^2/(4M).
Indeed put z=max(0,M-L); (M-L)*t-t^2<=z*t-t^2<=z^2/4. Since deg(v)+t_v>=tau_v, this proves the general necessary inequality
    S+sum_v deg(v)>=sum_v tau_v
             - sum_v max(0,M_v-L_v)^2/(4M_v).             (96.1)
If every L_v>=M_v, all losses vanish. The proof uses local weighted incidences rather than E for every vertex, and covers arbitrary support sizes. When E=D and all supports are doubles, W_i=a_i, so M_v=max(a_i,a_j). This improves the loss denominators of V78 in cases with dispersed incidences, and extends the same local charge to higher supports.

For the V85 rank-40 diagnostic r=998, D=E=998, b=(250,200,100,three 13s,34 12s), a_max=377 and first three incidences 377,303,229, L_v>=M_v for every possible exact double in that diagnostic: both-heavy pairs have L>=998-450-128=420, mixed pairs have L>=998-263-128=607, and light-light pairs have L>=998-26-375=597. Thus the loss vanishes. Nevertheless the global budget C0'+Q-P+G<=0 is not violated by this consequence alone. Even using the upper bound G<=998*375, its left side is <=-178928 (P=190884,Q=117903,C0'=-480197). This diagnostic is not an actual graph, and its survival is not an existence assertion. The new local degree inequality is insufficient to eliminate it. The joint actual-colour structure or another graph contradiction is still necessary.

## 2. Retain the pivot gain in the V95 low-rank budget

Restrict now to h<=18 and D/r<=.32, where V95 proved
    C0'+Q-P+rF+G<=0.
Here G=sum_v min_(i in supp(v))(a_i-b_i-1) and C0'=rD+D+2r-r(h-1)(h-2)+1-4h. Let b1>=b2, v0=a1+a2-D, u=max(0,v0-F). At least u exact doubles have supports {1,2}: at most F of the vertices in the intersection of the incidence sets can be higher supports. Each of these exact doubles contributes at least max(0,u-b1-1) to G. Thus G>=u*max(0,u-b1-1).

The V78 tail bound applies unchanged:
    P<=b1*D+b2*(u+F)+Qtail+tail+cap*(b1+b2-u),
where tail=B-b1-b2 and cap=min(b2,tail). In particular u<=b1+b2. Cancel Qtail from the degree budget. Normalize all cardinalities by r, writing d=D/r, f=F/r, t=(b1+b2)/r, x=b1/r=t-y, y=b2/r, u for u/r, cap=min(y,d-t), and epsilon=1/998. As in V78/V88, replacing actual tail/r by its upper bound d-t and actual cap/r by cap is safe since t-u>=0. A necessary condition for h<=H (H=16,17,18) is
    0 <= A+s*u-u*max(0,u-x-epsilon) -(1-y)*f,
    A=x*d+cap*t+epsilon*(d-t)-C_H'(d)-x*x-y*y,
    s=y-cap,
    C_H'(d)=d+(d+2-(H-1)*(H-2))*epsilon-(4H-1)*epsilon^2.
The domain is 0<=u<=t<=d, 0<=y<=t/2, f>=0. Every substitution is an upper bound on the right hand side. In particular epsilon>=1/r weakens the subtracted gain; C_H' is a lower bound from V88.

If f>=f0 then replace f by f0, since 1-y>=0. For a closed box d in [dl,dh], t in [tl,th], y in [yl,yh], use the same domain pruning, xlo,xhi, caplo,caphi as V78. The constant term is bounded above by
    xhi*dh+caphi*th+epsilon*(dh-tl)-C_H'(dl)
    -xlo^2-yl^2-(1-yh)*f0.
The linear coefficient is at most yh-caplo, the gain threshold at most xhi+epsilon, and u<=th. All factors of positive terms are nonnegative on the retained domain. The maximum over u of A+s*u-u*max(0,u-c0) is exact by the four-case concave quadratic formula in V78 with quadratic coefficient one. Bisect closed boxes until a strictly negative upper bound is found. The empty boxes are inconsistent with t<=d or 2y<=t; discarding them loses no feasible point. This is an exact rational interval proof on the stated necessary scalar domain, not a graph feasibility enumeration or a kernel-integrated certificate.

V95 already proves rank-16 r<=1176, rank-17 r<=1392, rank-18 r<=1624. V94/V95 give F>=5 at h=16 and F>=2 at h=17. Thus take f0=5/1176, 2/1392, 0 respectively. The exact local replay succeeded:
    H=16, d in [.225,.237], f0=5/1176: 1875 accepted boxes, 5 empty, depth 17;
    H=17, d in [.267,.280], f0=1/696: 1208 accepted, 4 empty, depth 15;
    H=18, d in [.306,.320], f0=0: 14235 accepted, 13 empty, depth 24.
All accepted maxima are strictly negative, and packed_cover.py checks exact counts and largest rational maxima. The higher intervals were previously excluded by V88/V95. Consequently every remaining rank-16 core has D/r<.225, rank-17 D/r<.267, and rank-18 D/r<.306.

## 3. Exclude maximum support six at rank 16

From d<.225, D/R<=.226 for every r>=998. Assume every support size <=6. The V95 union bound for at most six private lists gives safe common threshold X=.1906, since
    X^2>=15/997+(5/12)*(.226)^2.
For an alternate common-missed-list collection, at most ten labels occur. Use the finite V93 recurrence instead of the weaker ten-list union bound. At h=16, c=.226, P=.248, the positive downward-rounded ratio certificate through m=10 is, in units of 1/1000000:
    1000000,792387,734873,691932,649244,601064,541954,461904,333344,27314.
The exact cross-multiplied recurrence inequalities hold, so P*R is a safe common missed-list threshold. This applies to every actual missing pair, including higher-support vertices.

Now apply V93's receiver-specific denominator R(c-o+X), shared occupancy and actual-colour moment with k=15/16, a=1-P-1/997, and cubic split B0=.093. Its small-polynomial and large-branch margins are respectively
    926484180471361/247756743250000000,
    72721/19940000.
Both positive. The exact square, ratio and polynomial certificates were checked locally; the corresponding Lean declarations are submitted to CI. Therefore all incoming pairs are paid and the total quota gives a contradiction. This excludes every rank-16 weighted core whose maximum support is at most six.

Combined with V94, every surviving rank-16 core has a support of size at least seven and at least one other higher-support vertex. Hence F>=6. Repeat the interval proof in section 2 on d in [.222,.225], now with f0=6/1176=1/196. Exact local replay: 220630 accepted boxes, 7 empty, maximal depth 34, largest upper bound -11864153423/131007766079733760000<0. Hence D/r<.222 at rank 16.

## 4. Updated necessary residual and tail

At r=998 the exact V95 degree bound and V96 intervals give:
    h=16: 191<=D<=221, 6<=F<=36, E<=232, max support >=7;
    h=17: 187<=D<=266, 2<=F<=71, E<=273;
    h=18: 183<=D<=305, F<=108, E<=317.
These are upper/lower bounds, not statements that any configuration is realized.

For rank 16, substitute D0=.191(r-1), F0=6 into the monotone V95 budget polynomial J. The exact quadratic coefficients are A=345519/2000000, B=-202250019/1000000, C=-125845481/2000000. At r0=1172 the polynomial is strictly positive and its derivative is positive. Since A>0, it remains positive for all r>=1172. Thus h=16 is excluded above that tail, leaving only 998<=r<=1171. The other V95 tails are unchanged. This does not cover the entire finite bands, nor ranks 19 and above.

## 5. Terminal review — all outstanding dependencies

A. Original-colouring reduction: the written V70–V77 reduction is available. The upstream Frame bridge is still conditional and the Finset development not yet connected to it end-to-end.
B. Low-rank graph mathematics: written exclusions 1..15 and V96 refinements of 16..18. Remaining supports of size >=7 at rank 16, other arbitrary-support branches at 17..18, and their finite bands are not eliminated.
C. Middle/high ranks: V91 gives h<=floor((5r-5)/7); V96's local loss inequality applies at all ranks but does not contradict all concentrated profiles. The rank-40 diagnostic specifically survives the new scalar budget. Universal selector or joint graph contradiction is still unproved.
D. Global parameter coverage: the uniform r>=998 theorem does not follow from the finite tails for three ranks. The alternative 1760 tail has not been independently validated by this project and the 998..1759 band is not fully covered.
E. Lean: V95 303 audited declarations passed. V96 expects 311; verify its run before counting. The new graph packing/aggregation and interval soundness remain written dependencies; no terminal original-statement theorem.
F. Independent Comparator and release: blocked by absence of the terminal theorem. No record announcement, submission or claim of solving Erdős #617 is justified.

V96 narrows the residual but does not close it. Do not treat local certificate success as the global proof.

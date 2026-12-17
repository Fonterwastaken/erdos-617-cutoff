# V102 — partial packed-exchange credits beyond rank 19

**Status: partial mathematical progress, NOT a proof of cutoff 998.** V101 run [50128984469](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/50128984469) passed 347 audited declarations and the exact rank-19 coverage at commit 720af873e53ddb27a990f6f588e62084c86c1b4e. V102 extends the packed-exchange argument to ranks 20, 21 and 22, and the V101 two-endpoint certificate to lower-budget bands at ranks 20 and 21. The exact numerical tests were performed independently in the local container. The new combined CI must pass before counting 355 audited declarations. The graph deductions and numerical interval soundness remain written, not fully integrated in Lean.

## 1. Setting

Use the actual weighted minimal core of V77–V101, r>=998, h independent pivots, hr+1 vertices, no r-clique, all actual original foreign-colour independence caps <=r. Write R=r-1, D nonprivate vertices, sum_i b_i=D-1, a_i the number of nonprivate vertices supported at label i, E=sum_v(|supp(v)|-1)<=r, F=E-D. All b_i>=1, a_i>=b_i+1. The pivot set minimizes total degree among maximum independent sets of its graph. Let w_i=r+a_i-b_i-1 and S_i the total private degree surplus above w_i. Put S=sum_i S_i. Define P=sum b_i*a_i, Q=sum b_i^2, and
    C0'=rD+D+2r-r(h-1)(h-2)+1-4h
as in V88. All support sizes up to h are allowed. The previous V88 upper exclusions give D/r<.42,.47,.54 for ranks 20,21,22 respectively.

## 2. Safe weighted-excess caps, including the nonzero correction at rank 22

Write C=ceil(r(h-1)/(r-h+1)); C<=h for r>=998 and these three ranks, since r>=h(h-1). The V78/V88 inequality, dropping its nonnegative gain, gives
    C0'+Q-P+(r-D-C)F <= Z P/(4D),
    Z=max(0,D-r+b1+b2).
Here b1>=b2 are the two largest deficits. Because 4(P-Q)<=sum_i a_i^2<=D(2D+F), and P<=D sum b_i<=D^2, we obtain
    (r-5D/4-C)F<=D^2/2-C0'+Z D/4.
Normalize d=D/r, f=F/r. For h=20 or 21 the upper budget has d<1/2, so Z=0. At h=22 this is NOT valid: use Z/r<=max(0,2d-1)<=.08, hence ZD/(4r^2)<=.0108. The original C0' satisfies C0'>=rD-((h-1)(h-2)-1)r since r+D+1-4h>=0. Thus the following safe normalized inequalities hold throughout the respective upper-budget regimes:
    (a-5d/4)f<=d^2/2-d+B.

| h | dmax | C/r upper | a | B | M |
|---:|---:|---:|---:|---:|---:|
|20|.42|.021|.979|.342|.45|
|21|.47|.022|.978|.380|.53|
|22|.54|.023|.977|.431|.67|

All decimals in this document are exact rationals. The coefficient a-5d/4 is positive. If d+f>M, the left side exceeds (a-5d/4)(M-d). Its difference from the right side is
    (3/4)d^2+(1-a-5M/4)d+aM-B
    = (3/4)(d+2(1-a-5M/4)/3)^2
      + aM-B-(1-a-5M/4)^2/3.
The last constant is strictly positive in every row, with exact values 3237/4000000, 6373/4000000, 9813/4000000. Hence E/r=d+f<=M. The correction at rank 22 is included in B=.431; replacing it by .420 and claiming M=.64 would not be justified. That preliminary calculation is superseded.

## 3. General partial-credit theorem from the packed exchange

For every nonprivate v let s=|supp(v)|, q=s-1, g_v=min_(i in supp(v))(a_i-b_i-1)>=0, tau_v=r+g_v, t_v=(tau_v-deg(v))_+. Let B_v be the sum of b_i over its support. The V95 packing proof, valid before any low-rank numerical specialization, gives
    q*sum_(i in supp(v)) S_i >= (L_v+t_v)*t_v,
    L_v=r-B_v-g_v-C*max(0,s-3).
Use the COMMON charge denominator Mr, where M is the certified upper bound on E/r. For each label, the sum of incident q divided by Mr is <=E/(Mr)<=1. Thus the total charge counts each nonnegative S_i at most once. Square completion as in V96 yields
    S+sum_v deg(v) >= Dr+sum_v (g_v-max(0,Mr-L_v)^2/(4Mr)).       (102.1)

### 3.1 Exact-double gain

For s=2, B_v<=D<=dmax*r, so L_v>=r-dmax*r-g_v. Normalize g=g_v/r, and define delta=M+dmax-1 and
    phi(g)=g-(max(0,delta+g))^2/(4M).
The summand beyond r in (102.1), divided by r, is at least phi(g). Every g lies in [0,dmax] since a_i<=D. Assume dmax+max(0,delta)<=2M, as verified in the three rows below. Then phi is nondecreasing there: if g>=g0, the positive parts p,p0 obey 0<=p-p0<=g-g0 and p+p0<=4M, hence p^2-p0^2<=4M(g-g0). In particular all doubles contribute at least -beta, where beta=(max(0,delta))^2/(4M).

Let u=max(0,a1+a2-D-F). As in V78, at least u EXACT doubles have supports {1,2}: the intersection contains at least a1+a2-D vertices, at most F of which are higher-support vertices. On those doubles g_v>=g0=max(0,u-b1-1); the V78 tail incidence bound gives u<=b1+b2, hence g0/r<=b2/r<=dmax/2. For t in [0,dmax/2], the convex function p(t)^2=(max(0,delta+t))^2 is bounded by the chord joining its endpoints (positive part is convex and nonnegative; squaring preserves convexity there). Therefore, provided
    ((max(0,delta+dmax/2))^2-(max(0,delta))^2)/(4M)
         <=(1-eta)*dmax/2,
we have phi(t)>=eta*t-beta. Monotonicity then gives phi(g_v/r)>=eta*g0/r-beta on the u exact doubles. All other doubles still contribute at least -beta. This retains eta of the actual top-pair pivot gain even when the entire deficit cannot be paid.

### 3.2 Higher-support loss

For s>=3, averaging g_v over its supported labels and using sum_i a_i=D+E gives
    g_v <= (D+E-B_v)/s.
Consequently
    L_v >= r-D-E/s-C*(s-3)
        >= r*[1-dmax-M/s-Cmax*(s-3)].
The last inequality uses Cmax as the certified bound on C/r. Dropping nonnegative g_v, the loss beyond the baseline r for a higher-support vertex is at most
    r * (max(0,M-(1-dmax-M/s-Cmax*(s-3))))^2/(4M).
If this is <=r*ell*(s-2) for every integer s=3,...,h, summing gives loss <=ell*rF. Unlike the double gain estimate, this part uses only the actual support size and the global excess budget.

All scalar hypotheses above are exactly checked by packed_credit.py and lossNumbers in PartialCredit.lean, with

|h|eta|ell|beta|
|---:|---:|---:|---:|
|20|.98|.002|0|
|21|.88|.015|0|
|22|.74|.071|441/26800|

The largest normalized high-support loss per excess unit before rounding is 249001/129600000 at h=20, 53/3600 at h=21, and 169/2412 at h=22. The beta charge applies to at most D exact doubles, which is an upper bound even when some vertices have more supports. Equation (102.1) now implies
    S+sum_v deg(v) >= Dr+eta*u*g0-ell*rF-beta*rD.
Adding the private degree baseline and comparing with the V88 Brouwer global upper degree sum proves
    C0'+Q-P+(1-ell)*rF+eta*u*g0<=beta*rD.            (102.2)
The derivation applies whenever the stated numerical cap and chord inequalities hold; it does not depend on enumerating support multigraphs.

## 4. Exact upper-budget covers

Use the V96 tail bound for P and u<=b1+b2; cancel the tail square sum from (102.2). Normalize by r, with the V96 notation d,t,x=t-y,y,u, f=F/r, cap=min(y,d-t), epsilon=1/998. The necessary condition is
    0<= A+s0*u-eta*u*max(0,u-x-epsilon)
             -(1-ell-y)*f,
    A=x*d+cap*t+epsilon*(d-t)-C_H'(d)-x*x-y*y+beta*d,
    s0=y-cap,
    C_H'(d)=d+(d+2-(H-1)(H-2))*epsilon-(4H-1)*epsilon^2.
This follows in the safe direction from the same substitutions as V96, and beta*d is bounded above by beta*dh on a box. Because 1-ell-y>=0 in all three domains, discard the f term by taking its lower bound zero. Maximize the remaining concave function of u exactly on [0,t]: the V96 four-case formula with quadratic coefficient eta>0. The checker uses only rational arithmetic and closed interval bisection. The exact local replay gave:

| h | D/r closed interval | accepted nonempty boxes | empty | depth | largest accepted upper bound |
|---:|---|---:|---:|---:|---|
|20|[.401,.42]|59183|17|30|-9531623/13054823628800000|
|21|[.458,.47]|24688|8|25|-1028104659/13054823628800000|
|22|[.535,.54]|90226|5|28|-1522089209/699738546503680000|

Together with the previous V88 cover, these prove D/r<.401,.458,.535 respectively, uniformly for r>=998. The h=22 replay uses the corrected M=.67, eta=.74, ell=.071, beta=441/26800, NOT the preliminary invalid .64 cap. Total accepted boxes: 174097. The checker confirms these counts and exact maxima.

## 5. Lower-budget two-endpoint certificates at ranks 20 and 21

For h=20,21, beta=0. Drop the nonnegative gain from (102.2) and use 4(P-Q)<=D(2D+F) to get
    J_h(r,D,F)=C0'+(r*(1-ell)-D/4)*F-D^2/2<=0.
For each D/R band [l,c], the polynomial J_h(r,lR,fR) is checked positive with positive leading coefficient and derivative at r=998, hence positive for every r>=998. Here f is a rounded-up normalized excess cap computed in mixed_credit.py. The same monotonicity in D,F used in V100 is valid: F coefficient is positive on the stated d domain, and for fixed F0<=F<=r the difference in D is (D-D0)*(r+1-F0/4-(D+D0)/2)>=0. Thus F/R<f. The positive quadratic tail at f=0 similarly gives r<=rmax(l). These deductions require no assumption that f<=c; an upper bound f larger than c can be used without affecting any V101 inequalities, since only f>0 and F/R<=f enter its mixed hull, occupancy, moment and global excess price.

The two-endpoint certificate of V101, unchanged except for the rank, the f cap and its budget polynomial, now applies. Its threshold recurrence is checked at the actual rank; the threshold cache is reset between ranks. Each band sets the nonnegative price lambda by rounding down .999/((rmax-1)*f). It checks that every mixed-hull score maximum is negative and that (rmax-1)*lambda*f<1. The same graph-level pair weighting, refined moment and convexity proof from V101 applies; all rational thresholds and hulls are checked.

Independent local exact tests succeeded on the following consecutive bands (strict score margins reproduced by mixed_credit.py):
    h=20: [.175,.210], [.210,.240], [.240,.270], [.270,.280],
          [.280,.290], [.290,.300], [.300,.303], [.303,.305],
          [.305,.307], [.307,.309].
    h=21: [.172,.210], [.210,.240], [.240,.270].
Each of the first six h=20 bands and the three h=21 bands uses 600 closed combined boxes; the last four h=20 bands use 2400 boxes each, total 15000. V93 already excludes D/R<=.175 and <=.172 respectively. Thus D/R>.309 at rank 20 and D/R>.270 at rank 21. No other lower-band exclusion is asserted. Some higher-band tests fail this sufficient certificate; failure is not graph existence.

At h=20 substituting l=.309,f=0 into J_h yields the exact quadratic in r with coefficients
    A=522519/2000000, B=-339904519/1000000, C=-158713481/2000000.
It is positive with positive derivative at r=1302. At h=21, l=.270,f=0 gives
    A=4671/20000, B=-3779271/10000, C=-1666129/20000,
positive with positive derivative at r=1619. Both have A>0. Therefore any remaining rank-20 core has 998<=r<=1301, and rank-21 core 998<=r<=1618. The positive tails exclude those entire ranks at larger r, but the finite bands remain open.

At r=998 the necessary D intervals are now [309,400] at h=20, [270,457] at h=21, and [168,533] at h=22 (the last uses the old V93 lower bound). These are not feasible graph profiles.

## 6. Verification and terminal gap

Eight additional scalar declarations check the cap, gain monotonicity, chord majorization, constants and tails. A combined 355-declaration audit is requested; verify its actual outcome. Exact local replays were performed for the stated covers, but the graph proof and interval verifier are not integrated in Lean. No universal exclusion of the remaining ranks follows. The previous rank cap and V101 exclusions through rank 19 remain in force in the written class. At r=998 ranks 20..712 are still incompletely covered. Neither the unconditional cutoff 998, the terminal original-statement Lean theorem, independent Comparator, nor a breakthrough announcement is justified. No submission is made.

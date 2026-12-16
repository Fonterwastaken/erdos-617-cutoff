# V78–V80 — weighted-support exchange and exact residual coverage

Status: partial mathematical progress, NOT a global cutoff 998. V78 extends the V77C degree exchange to arbitrary support sizes in the weighted minimum-rank, minimum-degree-pivot class. V79 gives exact additional uniform range exclusions. V80 explicitly isolates the uncovered parameter domain and a surviving support-count witness. No priority claim or submission.

## 1. Frame and normalization

Use the weighted class of V77: induced graph of one selected colour of an original hypothetical r-colouring, |V|=hr+1, minimum positive rank h, no r-clique, a maximum independent set of h pivots minimizing their degree sum, all original colour independence caps. Every vertex has nonempty support, s(v) counts its supported pivots including itself. Let W be the nonprivate vertices, D=|W|, E=sum_v(s(v)-1)<=r, F=E-D>=0. For private row C_i let n_i=r-b_i, b_i>=1, a_i count members of W supported on i. Then
    B=sum b_i=D-1,
    sum a_i=2D+F,
    b_i+1<=a_i<=D,
    w_i=deg_G(p_i)=r-b_i-1+a_i>=r.
The lower bound on a_i uses singleton tight expansion in the weighted minimal class. Degree minimization yields deg_G(x)>=w_i for x in C_i. Write S_i=sum_(x in C_i)(deg_G(x)-w_i), S=sum S_i>=0. Define P=sum b_i*a_i and Q=sum b_i^2.

The rank is at least 3. Rank one would give an r+1-clique. In rank two the complement on 2r+1 vertices is triangle-free, so each complement neighbourhood is a G-clique of size <=r-1. Thus its edge count is <=(2r+1)(r-1)/2, contradicting the inherited quota (r-1)(r+1). The upper rank cap h<=floor((7r-4)/8) follows from V77's weighted unit-star count. In the rest of the proof use h>=3.

## 2. V78: extend V77C to arbitrary support sizes

Let W_2 consist of exact doubles and W_H of vertices with support >=3. Let P_2 and P_H denote the sums of supported private deficits over these two classes, so P=P_2+P_H and P_H<=B*|W_H|<=D*F. Indeed each high-support vertex consumes at least one unit of F, and the sum of its supported deficits is <=B.

For a double v with supports i,j, use the actual pair exchange from V77: if v misses x in C_j, then {v,x} replaces the two pivots and
    deg_G(v)+deg_G(x)>=w_i+w_j.
Put tau_v=min(w_i,w_j)=r+g_v, t_v=(tau_v-deg_G(v))_+, L_v=n_i+n_j-tau_v. By summing the missed-private-vertex degree surpluses,
    S_i+S_j>=L_v*t_v+t_v^2.
If t_v=0 this is immediate; otherwise deg_G(v)>=n_i+n_j-(misses in C_i and C_j), and every missed vertex must supply at least t_v surplus. Summing over exact doubles counts each S_i at most D times, including when high-support vertices are also present. Thus
    S+sum_(v in W_2) deg_G(v)
      >= sum_(v in W_2) [tau_v-max(0,D-L_v)^2/(4D)].
This is completing a square per exact double; D>0 because B=D-1 and h>=3.

Set t=b1+b2 for the two largest deficits, Z=max(0,D-r+t). For a double on i,j let z_ij=max(0,D-r+b_i+b_j). The V77C calculation gives
    tau_v-max(0,D-L_v)^2/(4D)
       >= r-z_ij^2/(4D)+g_v*(4D-2*z_ij-g_v)/(4D).
All gains are nonnegative, since z_ij<=b_i+b_j<=D and g_v<=D-max(b_i,b_j)-1. Also sum_(W_2) z_ij^2<=Z*P_2.

Let v0=a1+a2-D and u=max(0,v0-F). At least v0 vertices of W have both top supports (by intersection counting), and at most F of these can be high-support vertices. Therefore at least u EXACT doubles have supports {1,2}. On them g_v>=g0=max(0,u-b1-1). The function g*(4D-2Z-g) is increasing on the relevant interval because Z+g_v<=D+b2-1<2D. Consequently the sum of all gains is at least u*g0*(4D-2Z-g0). Denote this last expression by Gain.

For a vertex v in W_H with s>=3, V77's general miss-pool bound gives
    deg_G(v)>=r-sum_(i in supp(v))b_i-C*(s-2),
    C=ceil(r*(h-1)/(r-h+1)).
The proof of that bound uses the ordinary continuous Turan inequalities for the pool of private vertices missed by v (its independence <=s-1, otherwise v and untouched pivots extend a maximum set). It does not require s<=2. Summing this bound over W_H gives |W_H|*r-P_H-C*F.

Add the high-support contribution and the exact-double exchange contribution:
    4D*(S+sum_(v in W)deg_G(v))
        >=4D*(D*r-P_H-C*F)-Z*P_2+Gain.

The private degree baseline is
    h*r*(r-1)-(2r-1)*(D-1)+Q+r*(2D+F)-P.
The total graph degree upper bound from the exact integer Turan quota is
    h*r*(r-1)+r*h*(h-1)+2*h.
Write C0=r*D+D+2r-1-r*h*(h-1)-2*h. Combining yields
    4D*(C0+Q+r*F)<=4D*(P+P_H+C*F)+Z*P_2-Gain.
Since P_2<=P and P_H<=D*F, we obtain the new necessary inequality
    4D*(C0+Q)<=(4D+Z)*P-Gain-4D*(r-D-C)*F.          (V78)
Unlike V77C, this holds for arbitrary s(v). The loss for higher supports is explicitly paid; no claim that pivot minimization preserves s<=2 is made.

## 3. Reduce V78 to a compact scalar domain

Let tail=B-t, cap=min(b2,tail), qTail=sum_(i>=3)b_i^2. The tail incidence sum equals D+F-v0. Its baseline is tail+h-2, so the incidence excess is F-v0+t+3-h>=0. Bounding a1<=D and the tail excess contribution by cap gives
    P<=b1*D+b2*v0+qTail+tail+cap*(F-v0+t+3-h).
The right side is nondecreasing in v0 (cap<=b2). Since v0<=u+F, and h>=3, we get
    P<=b1*D+b2*(u+F)+qTail+tail+cap*(t-u).
Moreover 0<=u<=t: if v0>F, this follows from the tail incidence excess; otherwise u=0. Also qTail<=cap*tail.

Normalize by r. Use d=D/r, f=F/r, t=(b1+b2)/r, x=b1/r=t-y, y=b2/r, u=actual u/r, z=max(0,d-1+t), and epsilon=1/998. Thus
    0<d<=1, 0<=f<=1-d, 0<=t<=d, 0<=y<=t/2, 0<=u<=t.
Write cap=min(y,d-t), an upper bound on the actual normalized tail maximum. For 3<=h<=H and r>=998,
    C/r<=H/(999-H),
    C0/r^2>=C_H(d):=d+(d+2-H*(H-1))*epsilon-(1+2*H)*epsilon^2.
The first follows from the ceiling bound; the second uses d+2-h*(h-1)<=0 and r>=998.

As in V77C, after moving Q/r^2 to the right, the coefficient of qTail/r^2 is z>=0, so bound that sum by cap*(d-t). The gain factor has the lower bound
    u*max(0,u-x-epsilon)*(4*d-2*z-y)
in normalized units: g0/r>=max(0,u-x-epsilon), g0/r<=y because u<=t, and 4d-2z-y>0. The coefficient of f after combining the P upper bound with the last V78 term is at most
    K=(4*d+z)*y-4*d*(1-d)+4*d*H/(999-H).
Since f<=1-d, its contribution is at most max(0,K)*(1-d). Thus a necessary scalar condition is
    A+s*u-c*u*max(0,u-c0)>=0,                       (V78-scalar)
where
    A=(4*d+z)*(x*d+cap*t+epsilon*(d-t))
       +z*cap*(d-t)-4*d*(C_H(d)+x*x+y*y)
       +max(0,K)*(1-d),
    s=(4*d+z)*(y-cap), c=4*d-2*z-y, c0=x+epsilon.
All upper bounds are in the safe direction, including when the actual coefficient of f is negative.

## 4. Exact rational interval certificate and V79

For a box d in [dl,dh], t in [tl,th], y in [yl,yh], restrict using t<=d and 2y<=t. The lower x bound is max(0,tl-yh,tl/2); upper x is th-yl; upper z is max(0,dh-1+th); lower/upper cap are max(0,min(yl,dl-th)) and min(yh,dh-tl). C_H is increasing. For the negative term in A we require C_H(dl)>=0, otherwise subdivide. For K use upper factors in positive terms and the exact lower bound min(dl*(1-dl),dh*(1-dh)) for the concave function d*(1-d). Use upper positive part of K times 1-dl. Hence the code's A is an upper bound on actual A. Also use upper s, lower positive c, upper c0 and upper U=th. Since u>=0 this bounds V78-scalar above throughout the box.

The maximum of A+s*u-c*u*max(0,u-c0) on [0,U] is given by the four-case formula in V77C (linear increasing to c0, concave quadratic after c0). The exact rational checker subdivides the longest box interval whenever it cannot certify a negative bound. The closed boxes cover their parent; only boxes with no point satisfying t<=d and 2y<=t are discarded. No floating-point arithmetic, optimizer tolerance, or assumption of graph realizability is used.

The local exact runs completed as follows (accepted nonempty boxes, discarded empty boxes, maximal depth):
    H=21,d in [3/5,1]:       157876,2055,28
    H=21,d in [11/20,3/5]:     4463,23,17
    H=20,d in [47/100,11/20]:  3746,33,19
    H=19,d in [21/50,47/100]:  1406,8,15
    H=18,d in [9/25,21/50]:    1968,20,17
    H=22,d in [33/50,7/10]:   58374,277,22
All accepted upper bounds strictly negative. The companion weighted_cover.py checks exact counts, maximum accepted rational bounds, and the residual diagnostic.

Consequently, uniformly for r>=998, arbitrary supports D<=E<=r:
    h<=18 and D/r>=.36 is impossible;
    h<=19 and D/r>=.42 is impossible;
    h<=20 and D/r>=.47 is impossible;
    h<=21 and D/r>=.55 is impossible;
    h<=22 and .66<=D/r<=.70 is impossible.
The first four statements combine the relevant intervals with the H=21 high-budget cover. These are exclusions in the normalized weighted minimal-core class, not in every graph with the same order. No lower bound on D in that class has been inferred from earlier two-support-only routing certificates.

A separate attempt to weaken C_H to permit ranks increasing with r (h*(h-1)/r<=420/998) exceeded the local execution limit. No claim is made for that wider domain. The full proof of the displayed intervals is written graph mathematics plus exact rational arithmetic; the interval proof is not yet a Lean kernel certificate.

## 5. V80: exact remaining gate and a diagnostic surviving V78

In the weighted normalized class, if a core remains it must be in at least one of the following disjoint ranges:
    3<=h<=18, D/r<.36;
    h=19, D/r<.42;
    h=20, D/r<.47;
    h=21, D/r<.55;
    h=22, D/r<.66 or D/r>.70;
    h>=23 up to floor((7r-4)/8).
Rank 1 and 2 were excluded in section 1. This is a covering of residual parameter ranges, NOT a proof of feasibility or a complete enumeration of graphs within them.

An exact support-count diagnostic outside the new covered ranges is
    r=998, h=22, D=E=998,
    b=(578,399,1 repeated 20 times),
    a=(998,958,2 repeated 20 times).
The support multigraph consists of 958 parallel doubles on the two largest labels, plus two doubles from the largest label to each unit label. The sums satisfy B=997, sum a=1996, a_i>=b_i+1 and a_i<=D. For any proper nonempty label subset J, D_J<=B_J: without the largest label there are no internal doubles; with the largest but not second label this is 2k<=578+k for k<=20; with both labels it is 958+2k<=977+k for k<=19. The unit labels have no unit-unit doubles, so the weighted V77 unit-star and sparse alternative tests are satisfied. This diagnostic is NOT claimed to satisfy every V65–V77 inequality, nor to be an actual graph or a colouring.

The V78 values are
    P=959126, Q=493305, C0=537877, Z=977, u=958, g0=379, F=0.
The right-minus-left slack in (V78) is +47065512. Thus the new inequality, even with exact incidence data rather than relaxed boxes, cannot exclude this support-count diagnostic. It also satisfies the weak rank-22 budget range, outside [.66,.70]. This identifies an explicit missing case for the degree-budget approach rather than disguising it as a numerical uncertainty.

The terminal theorem is still conditional on excluding ALL six residual ranges (or proving an alternative universal contradiction). In particular higher ranks and lower budgets are not solved. A complete Lean integration into the V70 original-colouring statement and an independent Comparator run remain absent. No unconditional cutoff 998 or record announcement is justified.

## 6. Verification status

V77 corrected CI [49897252680](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49897252680) succeeded with 147 declarations; the standalone V77 rank20 kernel workflow did not succeed, although its Python arithmetic logged the exact fixed and uniform covers. The new V78/V79 arithmetic was run locally in Python with exact Fraction operations. The V78 scalar algebra and branch coverage are submitted to a separate CI check, not claimed verified until the relevant run succeeds. The graph-to-budget summations and rational interval soundness remain written arguments.

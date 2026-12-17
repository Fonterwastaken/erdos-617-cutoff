# V104 — Mantel capacity, shared private mass, and rank-20 excess exclusion

**Status: partial mathematical progress, NOT a proof of cutoff 998.** V103 run 50135548656 at 310bd12ff55d8d316dd96efa5dccf5a36a037a47 succeeded with 360 audited declarations and both exact numerical certificates. Corrected V102 run 50134640164 also succeeded. The graph arguments below are written deductions; the new scalar Lean interfaces and numerical replay are separate from an end-to-end original-statement Lean theorem.

## 1. Setting

Use the weighted minimal core of V77–V103. Let r>=998, R=r-1, h independent pivots, hr+1 vertices, no r-clique, private cliques C_i of size r-b_i with b_i>=1, and D nonprivate vertices. Write E=sum_v(|supp(v)|-1)<=r and F=E-D. All actual foreign-colour independence caps and hereditary quotas are retained. The nonprivate vertices are assigned to a supported row minimizing the number m_x of missed private vertices; m_x=0 for private vertices. Let o_i be its owner count, A_i its enlarged row, and S_i=m(A_i)-R(o_i-b_i)>=0. As before sum S_i=sum m(A_i)-R.

Route each missing pair once according to V101, with receiver-independent weight w_xy=1/(o_i+max(m_x,m_y)) in sender i. Total incidence weight at any endpoint across all receivers is <=1. For a fixed receiver j let Z1 and Z2 be the incoming masses of private-owner and owner-owner pairs, respectively. Let Q be incoming support-excess-weighted mass, using q_xy=(|supp(x)|-2)_++(|supp(y)|-2)_+. Then sum_j Q_j<=F and o_j+Z1+2Z2<=D (V101).

An ordinary pair has no higher-support endpoint (support size >=3). An exceptional pair has at least one such endpoint. Among ordinary owner-owner pairs routed to j distinguish strong pairs, where both owners have the exact same support {i,j}, and weak pairs, where they have distinct alternates. Strong pairs have zero common-miss threshold into C_j, whereas weak pairs may have a nonzero threshold. Let W be the total ordinary weak mass into j. All weights and quantities in this section and section 2 are unnormalized.

## 2. New Mantel capacity lemma, valid at arbitrary rank

Fix sender i != j. Let m be its number of exact-double owners, n<=m the number of these owners having support {i,j}, and U the ordinary private-owner mass routed from i to j. For every eligible exact-double owner v let u_v be the total weight of its private-owner missing pairs. All such pairs route to j: their alternate union consists only of j. Thus u_v=m_v/(o_i+m_v), and U=sum_v u_v. If n=0, all ordinary incoming mass from this sender is zero. Otherwise o_i>=m>=n>=1.

For every ordinary owner-owner pair incident to eligible v, its weight is <=1/(o_i+m_v)=(1-u_v)/o_i. For a weak pair the other endpoint is an ineligible exact-double owner of the sender; there are at most m-n such partners for each eligible v. Hence its weak mass W_i satisfies
    W_i <= (m-n)*(n-U)/o_i <= (1-n/m)*(n-U).

For a strong pair both endpoints are in the same exact group. The missing-edge graph on this group is triangle-free: three independent G vertices on two supports would violate support capacity. Each strong pair vw has weight <=min(1-u_v,1-u_w)/o_i. For t in [0,1] take the subset of eligible owners satisfying 1-u_v>=t. The number of missing edges in the subset is at most n(t)^2/4 by Mantel, where n(t) is its size. Integrating over t gives
    sum_(strong pairs vw) min(1-u_v,1-u_w)
      <= integral n(t)^2/4 dt
      <= n/4 * integral n(t) dt
      = n*(n-U)/4.
Equivalently this finite integral is a sum over the intervals between distinct weights. It requires no limiting argument or randomness. Thus strong mass S_i^str <= (n/(4m))*(n-U).

Normalize t=n/m and u=U/m, so 0<=u<=t<=1. If A>=0 and A*t<=1, then u+A*(t-u)<=1: for A<=1 use t<=1; for A>=1 write A*t-(A-1)*u<=1. Apply this with the three coefficients
    3*(1-3t/4), 4*(1-t), (17/5)*(1-t)+t/2.
Their products with t are <=1, by completing squares (the third maximum is 289/290). The previous strong/weak bounds give
    U+3*(W_i+S_i^str)<=m,
    U+4*W_i<=m,
    U+(17/5)*W_i+2*S_i^str<=m.
These inequalities are not a claim that every ordinary owner-owner pair consumes three endpoint incidences individually. They are aggregate consequences of the common-group triangle-free constraint and the private mass already spent.

Sum over senders. Let T be the number of higher-support owners outside receiver j. Total exact-double owner capacity outside j equals D-o_j-T. Let Ue,Ve be the exceptional private-owner and owner-owner masses. Every exceptional pair touches a higher-support owner, and charging to one such endpoint gives Ue+Ve<=T by the incidence bound. Also Ve<=Q since every exceptional pair has excess at least one. Adding the exceptional masses to the three ordinary inequalities yields the simultaneous necessary bounds
    o_j+Z1+3Z2 <= D+2Q,
    o_j+Z1+4W  <= D,
    o_j+Z1+2Z2+(7/5)W <= D+Q.                       (104.1)
The older bound o_j+Z1+2Z2<=D remains valid. These are valid for arbitrary higher-support sizes and arbitrary rank in the actual weighted core. They use the SAME routed pairs, not different assignments. In particular with F=0 the local owner-owner capacity is stronger than V101, and a nearly saturated receiver cannot also assign most of its mass to weak pairs.

## 3. Additional general row capacity from V74 (not used in the replay)

For any selected exact-double owners of one support group {i,k}, let n be their count, x_v their minimum private missed counts, e the actual cross G-edge count between C_i,C_k, and m_g their within-group missing pairs. The missed-list rectangle implies x_v^2<=e. V74 gives e+m_g<=K_ik with K_ik=R+(b_i-1)(b_k-1). Therefore
    sum_v x_v + m_g <= n*sqrt(e)+K_ik-e <= K_ik+n^2/4.
This also holds for empty groups, and uses the actual common cross-edge budget rather than spending it for each vertex separately.

For an owner row with o owners, t higher-support owners, and n_k exact-double group counts, the total missing pairs in its enlarged row satisfy
    m(A_i)<=binom(o,2)+sum_(k!=i) K_ik
              -sum_k n_k^2/4 + (o-t)/2 + sum_(higher owners v) x_v.
Use sum n_k=o-t, sum n_k^2>=(o-t)^2/(h-1), and binom(o,2)+(o-t)/2<=o^2/2. If D/R<=c, F/R<=f, X_s bounds normalized minimum private miss at support size s, and theta=max_(s>=3) X_s/(s-2), then in normalized notation o=o_i/R,b=b_i/R the row quota implies
    o-b <= o^2/2+(h-1)/R+b(c-b)
              -(max(0,o-f))^2/[4(h-1)] + theta*f.   (104.2)
The assumption h>=2 holds in the relevant class. This is a new necessary owner-count restriction, using common cross budgets and group size. The exploratory combined certificate incorporating it has not yet established a stronger complete excess range. It is not used to justify the exclusion in section 5.

## 4. Scalar inequalities for the exact F<=3 certificate

Now restrict to rank h=20. By V103 every remaining core has 998<=r<=1277, .316<D/R, D/r<.401, hence D/R<=c=.402. Suppose F<=3. Write normalized b=b_j/R, o=o_j/R, u=Z1/R, v=Z2/R, z=u+v, q=Q/R, w=W/R. Let epsilon be any rational upper bound on 1/R, and f=3*epsilon, so F/R<=f. Each exceptional pair's integer excess is at most 3. Thus
    0<=q<=min(f,3z), o+u+2v<=c, o+u+3v<=c+2f,
    w<=min(v,(c-o-u)/4,5*(c-o-u-2v+f)/7).
The last bound uses both mixed inequalities (104.1).

Use X=c/2+2epsilon for ordinary assigned minimum misses, X_j=sqrt(b(c-b))+2epsilon or a safe rational upper bound not exceeding X, and safe nondecreasing support-size thresholds Y_s>=X (s=3,4,5) from the union bound
    Y_s^2 >= binom(s,2)*epsilon+(1-1/s)*c^2/2.
For an exceptional pair, its alternate union has at most min(19,q_xy+2) labels. Use the same squared union-bound threshold T_m for m lists. Let
    H=max_(s=3..5) (Y_s-X)/(s-2),
    H_j=max_(s=3..5) (Y_s-X_j)/(s-2),
    rho=max_(a=1..3) T_min(19,a+2)/a.
The constants can be rounded upward. In particular H_j>=H. The row owner quota gives L*o<=b+Hf where L=1-X-c/2>0. Every sender's normalized owner count is <=C_j=min(c-o,(c-b+Hf)/L), as in V101.

For weak ordinary pairs choose the V99 threshold b+delta with epsilon<=2b*delta+delta^2. The strong ordinary threshold is zero. Exceptional pair thresholds are bounded by rho*q_xy. Consequently the normalized weighted sum P of all routing thresholds obeys
    P <= (b+delta)*w+rho*q.
This preserves the stronger Mantel cap on weak mass, not simply the total owner-owner mass.

Let I be the incoming pair COUNT normalized by R^2. There are two simultaneous upper bounds:
    I <= A+H_j*q, A=(C_j+X_j)*u+(C_j+X)*v,
    I <= B+(C_j+H_j)*q, B=X_j*(c-o)+(C_j+X)*v.       (104.3)
For the first, bound the weight-denominator of a private-owner pair by its sender count plus X_j for ordinary pairs, and add at most H_j*q_xy for an exceptional pair. For owner-owner pairs use X and H (which is <=H_j) instead. For the second, count the ordinary private-owner missing pairs directly: their normalized count is at most X_j times the normalized number of eligible exact-double owners. This count is at most c-o-T/R, where T counts all outside higher-support owners. The exceptional private mass Ue/R<=T/R, so the X_j part of their cost is absorbed by the capacity already subtracted. Their additional cost is at most (C_j+H_j)*q for this type, and exceptional owner-owner cost beyond its ordinary bound at most H*q for that type. Adding both types proves B+(C_j+H_j)*q. No higher-support budget is counted twice.

The normalized actual-colour moment M of the sample satisfies
    M^2<=b*(M+4kz^2),
    M>=(1-e+b)z-P,
where e=1/R and k=19/20, by V86. The owner-free anchor quota from V103 also gives (1-e+b)z-P-2kz^2<=b. These may discard impossible mass boxes. Finally write s=S_j/R^2. The ordinary row quota and full sample quota give the two reserve lower bounds
    s>=b-o,
    s>=(1-e+b-2o)z-2kz^2-P.
The first follows from m(A_j)>=0. The sample reserve uses no second expenditure. Taking the maximum of these reserves and using both incoming cost bounds gives an upper bound on signed shortfall I-s. Price each unit of q at lambda=.3. We seek
    I-s-lambda*q <= .000166*b.                      (104.4)

## 5. Exact outward interval certificate

The verifier mantel_cover.py proves (104.4) for all continuous coordinates in the indicated domain. Its integer scale is N=1000000, cN=402000 and epsilon*N=ceil(N/997)=1004. X, L, Y_s, H, rho, X_j and delta are represented by integers (upper bounds except for the lower owner coefficient L). Square roots are rounded outward by integer isqrt. Every real coordinate (b,o,u,v) lies in a closed box with integer-grid endpoints; subdivision retains the shared midpoint. When tightening a lower endpoint use floor, and when tightening an upper endpoint use ceiling. These rounding directions are essential: the coordinates need not themselves be grid points. The final local replay was performed after correcting and rechecking the outward propagation.

Here are the exact interval operations. Subscript l or h means the lower or upper endpoint of a box. Tighten bounds with Lo<=b+Hf and the two owner occupancy inequalities. Set z_l=u_l+v_l and z_h=min(u_h+v_h,c-o_l-v_l,c+2f-o_l-2v_l). Use C_j upper bound min(c-o_l,(c-b_l+Hf)/L), and X_j upper bound from max b(c-b) over the closed b interval (at the clamped point c/2). Delta is an outward-rounded min(1/30,sqrt(epsilon+b_l^2)-b_l); both choices satisfy the squared threshold condition. The weak mass bound is evaluated using o_l,u_l,v_l and v_h, with division rounded up. Write p0=(b_h+delta)*w_upper.

For the moment exclusion use M_l=(1-epsilon+b_l)*z_l-p0-rho*f. If M_l>0 and M_l^2>b_h*(M_l+4k*z_h^2), discard: the function M^2/(M+4kz_h^2) is nondecreasing for M>=0 (V86). Also discard if M_l-2k*z_h^2>b_h by the anchor quota. No graph-realization premise is added by these tests.

Set Qmax=min(f,3*z_h), and evaluate A,B with upper masses, lower o and upper sender count. For the baseline reserve s>=b-o the upper bound on I-lambda*q is
    C0=min(A+(H_j-lambda)_+*Qmax,
           B+(C_j+H_j-lambda)_+*Qmax).
For the sample reserve the upper bound on I+P-lambda*q is
    C1=p0+min(A+(H_j+rho-lambda)_+*Qmax,
              B+(C_j+H_j+rho-lambda)_+*Qmax).
Hence a valid upper bound on the priced shortfall is the minimum of
    C0+o_h-b_l,
    C1+(epsilon+2o_h-1-b_l)*z_l+2k*z_h^2.
The coefficient of z_l is strictly negative (2c+epsilon<1). For small z another valid upper bound follows from the uniform X bound and P<= (b+delta)z+rho*q:
    (C_j+X+delta+epsilon+2o_h-1+2k*z_h)*z
           +(H+rho-lambda)_+*Qmax,
maximized at one of z_l,z_h. Use the minimum of all three upper bounds. The integer code implements these expressions in units N^2, with ceilings for divided positive terms. Accept a box if this bound is <= b_l*.000166. Otherwise bisect its longest interval. All discarded boxes are inconsistent with necessary inequalities, and all accepted boxes cover the entire closed domain, including off-grid points.

The corrected exact local replay succeeded:
    total processed boxes: 356861
    accepted: 174411
    excluded by necessary constraints: 4020
    largest accepted integer upper bound: 65282372 (in units 1/N^2).
The last bound is not used as a uniform per-receiver charge; the stronger per-box b-dependent inequality (104.4) is what is summed.

Summing (104.4) over receivers and using sum_j q_j<=F/R, sum_j b_j=(D-1)/R<=c and the global identity sum_j(I_j-s_j)=1/R gives
    1 <= lambda*F+R*.000166*c
      <= .9+1276*.000166*.402
      = 61571877/62500000 < 1.
Contradiction. Thus every rank-20 core in the entire remaining domain must satisfy F>=4. This excludes every exact-double core, as well as all higher-support patterns of total excess one, two or three. It is uniform in r>=998 using the existing V103 tail and not an enumeration of support multisets.

## 6. Upper budget and precise remaining gate

If D/r>=.396, then D/R>=.396. Use the V102 budget J_20 and D0=.396R,F0=0. The quadratic coefficients are A=39699/125000, B=-21240199/62500, C=-9934301/125000. Its derivative and value at r=1071 are positive; the value is 299401/1250. Hence r<=1070 for this high-budget branch. The just-proved F>=4 implies F/r>=4/1070. Substitute that lower bound into the V102 partial-credit envelope, preserving eta=.98, ell=.002 and beta=0. The exact rational replay of the V102 interval checker on D/r in [.396,.401] yielded 165414 accepted boxes, 6 empty boxes, maximal depth 32, largest upper bound -662931503973/1787988644200448000000<0. Thus D/r<.396.

At h=20 the new necessary domain is
    998<=r<=1277, .316<D/R, D/r<.396, F>=4,
together with all previous excess caps and graph restrictions. At r=998 this gives 316<=D<=395. At higher ranks the general Mantel and common row-budget inequalities apply, but the numerical certificate above is only for rank 20 and F<=3. The attempt at larger F did not produce a complete certified exclusion, and some exploratory runs timed out. These are not assertions of feasible graphs.

V104 adds nine scalar Lean declarations and exact replays. The combined expected audit count is 369, not yet a passed audit. The finite weighted Mantel argument, graph-to-sampling inequalities, row-budget argument, interval soundness and original-colouring reduction remain written rather than connected to a terminal Lean theorem. The residual ranks at r=998 remain 20..712 in the written class. Universal heavy-core exclusion, unconditional cutoff 998, terminal Lean and independent Comparator remain open. No submission or breakthrough announcement is justified.

# V100 — shared global endpoint masses and rank-19 packed-loss bounds

**Status: partial mathematical progress, NOT a proof of cutoff 998.** V99 run 50123250450 at 75ff344ede9616410bff6b2687c390946b24f70b succeeded with 333 declarations and its exact rank-18 coverage. V100 proves two additional exclusions at rank 19, and a reusable graph-level global mass inequality. The new scalar lemmas are separate from the written graph proof. The exact numerical tests were replayed locally in rational arithmetic; a fresh successful combined CI is required before claiming 340 audited declarations.

## 1. Setting and conclusions

Use the actual weighted minimal core of V77–V99, with r>=998, R=r-1, h independent pivots, hr+1 vertices, no r-clique, private cliques C_i of size r-b_i, b_i>=1, D nonprivate vertices, sum_i b_i=D-1, weighted support excess E<=r and F=E-D. All actual foreign-colour independence caps <=r and hereditary missing-pair quotas are retained. The selected pivot set minimizes total degree among maximum independent sets of its graph. All nonprivate supports have size at least two; no maximum support bound smaller than h is assumed.

V99 excludes ranks 1..18. At h=19, V88 gives D/r<.38 and V93 gives D/R>.179. Here we prove:
    E<=.39r,
    C0'+Q-P+rF+G<=rF/1500,
    D/r<.351,
    D/R>.212,
    r<=1603.
Here C0'=rD+D+2r-r(h-1)(h-2)+1-4h, P=sum b_i*a_i, Q=sum b_i^2, and G=sum_v min_(i in supp(v))(a_i-b_i-1). The capital G in the last formula denotes the scalar gain, not the selected-colour graph. At r=998 this leaves the necessary integer range 212<=D<=350 at rank 19. These are restrictions on hypothetical cores, not graph realizations. No claim is made that the entire rank is excluded.

## 2. Nearly lossless packed exchanges at rank 19

As h=19 and D/r<.38, the V78 correction Z=max(0,D-r+b1+b2) vanishes. The V78/V88 weighted budget, after discarding the nonnegative exchange gain, gives
    C0'+Q-P+(r-D-C)F<=0,
    C=ceil(r(h-1)/(r-h+1))<=19.
The incidence inequality 4(P-Q)<=D(2D+F) then gives
    (r-5D/4-C)F<=D^2/2-C0'.
Use C0'>=rD-305r, C/r<=.02 and 305/r<=.306. With d=D/r and f=F/r,
    (.98-1.25d)f<=.5d^2-d+.306.
The coefficient is positive. If d+f>.39, substituting f>.39-d yields a contradiction, because the difference of the two sides at that boundary is
    .75d^2-.4675d+.0762
      = .75(d-187/600)^2 + 1607/480000 >0.
Thus E<=.39r.

For every nonprivate vertex v let s=|supp(v)|, q=s-1, tau_v=min w_i over its supports, w_i=r+a_i-b_i-1, g_v=tau_v-r, t_v=(tau_v-deg(v))_+. Use the V95 disjoint independent replacement packs before its final numerical specialization:
    q * sum_(i in supp(v)) S_i >= (L_v+t_v)*t_v,
    L_v=r-B_v-g_v-C*max(0,s-3),
where B_v is the sum of its supported deficits and S_i the total private degree surplus above w_i. The packing proof remains valid at rank 19. Since g_v is at most the mean of a_i-b_i-1 on the supported labels and sum_i a_i=D+E,
    g_v <= (D+E-B_v)/s.
Together with B_v<=D this yields the stronger uniform bound
    L_v >= r-D-E/s-C*max(0,s-3)
        >= r*(1-.38-.39/s-.02*max(0,s-3)).
Exact integer checks for s=2..19 show L_v>=.39r for s<=13 and L_v>=.279r for s>=14.

Set the same positive charge denominator M=.39r for all vertices. Since sum_v q=E<=M and all S_i>=0, summing the individual charges q*sum_(i in supp(v))S_i/M counts each private surplus at most once. The square-completion inequality of V96 bounds a vertex's uncovered deficit by
    max(0,M-L_v)^2/(4M).
This is zero for s<=13, and at most
    r*(.111)^2/(4*.39)<.008r
for s>=14. Each such vertex consumes at least 12 units of F, since its excess is s-2. Consequently the sum of all losses is at most .008r F/12 = rF/1500.

Adding the private baseline degree bound and V88's foreign-colour Brouwer upper bound exactly as in V95 now proves
    C0'+Q-P+rF+G<=rF/1500.                       (100.1)
In particular
    J19(r,D,F):=C0'+(r-r/1500-D/4)*F-D^2/2<=0.  (100.2)
The coefficient of F is positive throughout D/r<=.38. The scalar estimate remains valid even when support size 14 or larger occurs, and no new assumption E=D was made.

For the V96 tighter tail envelope retain the gain G>=u*max(0,u-b1-1) and the same V78 upper bound for P. The normalized necessary inequality becomes
    0<= A+s0*u-u*max(0,u-x-epsilon)
             -(1-1/1500-y)*f,
with exactly the remaining notation and domain from V96 section 2. The new f coefficient remains positive, so take f0=0. The exact V96 interval checker with this one coefficient modification excludes d in [.351,.38] at h=19: 26885 nonempty accepted boxes, 21 empty, depth 28, largest rational upper bound -1275553/50995404800000<0. See packed19.py. Together with V88 this proves D/r<.351.

## 3. Global endpoint masses: a single incidence budget across all receivers

This argument is valid at arbitrary rank and arbitrary support sizes. Assign every nonprivate vertex to a supported row minimizing its private missed count. A_i is the enlarged row; o_i its actual owner count; m_i its number of missing pairs. Use the missing-pair surplus S_i^*=m_i-R(o_i-b_i)>=0, not the degree surplus S_i of section 2. Then
    sum_i S_i^*=sum_i m_i-R.
Every missing pair in A_i touches an owner. Route each pair exactly once to an alternate receiver, using the ordinary and exceptional thresholds of V99. For any endpoint x in A_i put m_x equal to its actual assigned private missed count if it is an owner, and zero if private. For each missing pair xy in A_i choose the ONE denominator and weight
    beta_xy=o_i+max(m_x,m_y)>0,
    w_xy=1/beta_xy.
This denominator is independent of which receiver was chosen. The number of all missing pairs in A_i incident to x is at most o_i+m_x. Every such pair has denominator at least o_i+m_x. Therefore, for every vertex x,
    sum_(all missing pairs incident to x) w_xy <=1.       (100.3)
If o_i+m_x=0 there are no incident pairs and the conclusion is immediate.

Let p_xj be the sum of weights of pairs incident to x routed to j. Since the enlarged rows partition the graph, (100.3) implies sum_j p_xj<=1 for every vertex, not merely p_xj<=1 separately. Define Z_j=sum of incoming pair weights and Q_j=sum of incoming weights multiplied by q_xy=(|supp(x)|-2)_++(|supp(y)|-2)_+. In each pair charge its weight to any owner supporting the selected receiver. Such an owner exists by the routing construction, and cannot be an owner at the receiver. Across all receivers each owner's total charged weight is at most its total incident weight, hence at most one. For each receiver the same argument gives the usual occupancy Z_j+o_j<=a_j. Summing the charges globally and summing the weighted endpoint excess identities gives
    sum_j Z_j<=D,
    sum_j Q_j<=F.                                      (100.4)
These are genuinely shared global budgets. The second follows since each nonprivate vertex of support size s contributes (s-2)*sum_j p_xj<=s-2, and private endpoints contribute zero. This does not require that a higher-support endpoint be eligible at its receiving label. Both charges can be made simultaneously on the same weights.

Independently sample the exterior vertices for receiver j with probabilities p_xj. Different receivers do not need to be sampled independently of one another: the argument only takes the expectation of the hereditary quota at each receiver separately. Each S_j^* is used once.

## 4. General sufficient global affine certificate

Normalize z=Z_j/R, Q=Q_j/R, o=o_j/R, b=b_j/R. Assume D/R<=c, F/R<=f, e=1/R<=epsilon=1/997, and use the safe thresholds X_s,P_m of V99. In this variant use Xd=c/2+2epsilon for ALL ordinary pairs, rather than receiver-specific Xd_j, since the noneligible endpoint's actual private missed count also occurs in the new denominator. This change is necessary for validity. Let X_2=Xd, H=max_(s>=3)(X_s-Xd)/(s-2), L=1-Xd-c/2>0. The same owner quota and shared sender bound as V99 yield
    Lo<=b+Hf,
    C_j=min(c-o,(c-b+Hf)/L)
as a cap on the normalized owner count of each sender.

For ordinary pairs beta_xy/R<=C_j+Xd. For exceptional pairs of sizes s>=t with s>=3, beta_xy/R<=C_j+X_s, because X_s is nondecreasing. Route ordinary pairs with threshold b+delta_j, where epsilon<=2b delta_j+delta_j^2, and exceptional pairs with threshold P_min(h-1,s+t-2). These are the V99 independent-transversal routing bounds. Set A=Xd+delta_j and k=1-1/h. The same weighted Turan and hereditary quota calculation as V99 shows that the normalized signed shortfall of receiver j is at most
    (C_j+epsilon+2o+2kz+A-1)*z
      + sum_(exceptional pairs) [X_s+P_min(h-1,s+t-2)-b-A]*w_xy/R.
The signed inequality suffices: summing actual signed shortfalls gives 1/R. The actual-colour moment cap from V99 applies unchanged, since all p_xj belong to [0,1] and are obtained from the same weighted pairs. The local exceptional mass is <=f by (100.4).

For a nonnegative rational lambda, subtract lambda*q from each exceptional gain and take its maximum with zero over the possible sizes. Let m be a valid upper bound on
    C_j+epsilon+2o+2kz+A-1
      + max(0,max_(s,t exceptional)(X_s+P_min(h-1,s+t-2)-b-A-lambda*q)).
This yields the signed shortfall bound max(0,m)*z+lambda*Q. Now SUM over the receivers, using (100.4):
    1/R <= max(0,m)*c+lambda*f.                         (100.5)
Thus a strict upper bound smaller than 1/R excludes the entire class under the stated numerical assumptions. This is a general reusable sufficient criterion, not a proof that suitable lambda,m exist for all cores.

## 5. Exact rank-19 lower bands and finite tail

The checker global_cover.py uses the necessary J19<=0 in (100.2). For any band D/R in [l,c], the polynomial J19(r,lR,fR) is strictly positive uniformly for r>=998 at its chosen f, certified by positive leading coefficient, positive derivative and positive value at 998. J19 is increasing in F; at fixed F0<=r it is increasing in D on [0,.38r], by the difference
    (D-D0)*(r+1-F0/4-(D+D0)/2).
Hence F/R<f. Similarly the first integer r0>=998 with J19(r0,l(r0-1),0)>0 and nonnegative derivative certifies r<=r0-1. This is a rigorous positive quadratic tail rather than testing only finitely many possible r.

For each band certify the finite-transversal thresholds by V99's union bound or exact rounded recurrence. Partition [0,c] into 400 closed deficit boxes. For box [bl,bh] use the safe delta of V99, O=(bh+Hf)/L, T=(c-bl+Hf)/L, o_max(z)=min(c-z,O). The base coefficient has upper bound
    min(c-o_max(z),T)+epsilon+2o_max(z)+2kz+A-1,
since min(c+o,T+2o) is nondecreasing in o. Its maximum on [0,zc], with zc the rigorously checked V99 moment cap, occurs at the endpoints or the internal breakpoints c-O,T. It is piecewise affine, so these checks are exact. For the gain take bl instead of b. For each candidate lambda the checker computes a valid common m from all 400 boxes and all exceptional support-size pairs; it then checks (100.5) using the certified upper r bound. No numerical optimizer is assumed correct; every tested candidate is evaluated by exact Fraction arithmetic.

The local exact replay of all nine bands succeeded:

| D/R interval | upper r | global normalized bound |
|---|---:|---|
| .179–.190 | 1865 | 515545465581/4015766450000000 |
| .190–.195 | 1767 | 4191/20000000 |
| .195–.200 | 1727 | 339/1000000 |
| .200–.202 | 1688 | 987/2500000 |
| .202–.204 | 1674 | 91/200000 |
| .204–.206 | 1659 | 1283/2500000 |
| .206–.208 | 1645 | 11403/20000000 |
| .208–.210 | 1631 | 11259/20000000 |
| .210–.212 | 1617 | 247/400000 |

Every listed bound multiplied by its upper r minus one is strictly below 1. All bands meet at their closed endpoints and V93 already excludes D/R<=.179. Therefore D/R>.212 at h=19.

Substitute l=.212 and f=0 into J19. The exact quadratic coefficients are
    A=23691/125000,
    B=-18997191/62500,
    C=-9404309/125000.
It is positive with positive derivative at r=1604; it stays positive thereafter. By monotonicity in D,F, every remaining rank-19 core has 998<=r<=1603. At r=998 the necessary interval is 212<=D<=350. This is not a full exclusion of rank 19.

## 6. Status and outstanding obligations

The exact arithmetic was replayed locally for packed19.py's 26885-box coverage and global_cover.py's nine bands. Seven new Lean scalar declarations are provided. The combined expected audit count is 340, not a terminal original-statement theorem. Verify the new CI before treating it as passed. The full graph proof, routing, sampling, global incidence charge and interval soundness remain written rather than end-to-end Lean.

The general global mass lemma removes duplication of the F budget across receivers, but its tested certificate only covers the stated rank-19 bands; it does not yet exclude all profiles or all ranks. At r=998 ranks 19..712 remain incompletely covered. No unconditional cutoff 998, terminal Lean theorem, independent Comparator, or announcement is justified. The previous V98 diagnostic exclusion and V99 rank-18 exclusion remain in force in the written class. No submission is made.

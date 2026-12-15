# V33B: two independent thresholds and weighted marks

Status: written graph argument + exact rational scalar certificate, not a Lean theorem and not a new global cutoff. This extends the marking/truncation proof in V33A `PAIR_PROOF.md` (credit 0.204), which in turn builds on the work of Svyable and Sneiderman. Use the same graph H, pivot set P, singleton cliques C_i and two-supported vertex count b <= r. Thus alpha(H), omega(H) <= r, |V|=r^2+1, deficits d_i=r-|C_i| sum to b-1, and f(U)>=(r-1)(|U|-r). This last inequality follows by removing one endpoint from each edge of each foreign colour. These hypotheses are those furnished by the upstream pivot reduction for a hypothetical counterexample.

## Theorem
For every integer r >= 3807, under these hypotheses the sum of the two largest deficits is strictly greater than (143/625)r = 0.2288r.

Proof. Let m,n be the largest two deficits. Assume m+n <= g r with g=143/625. Choose a band [l,u] containing m/r, h=min(u,g-l), e=1/3807, rho=1/r. All other deficits are at most hr. Row 0 has maximal deficit. Use certificate parameters (w,v,A,B,W,V,q0,q1), all rational and positive. Here B is a cap coefficient, not the double-support count b. The first pair w,v are assignment hole thresholds; W,V are separate marking hole thresholds. Define c=1-2e-W-2q0, c'=1-2e-V-2q1, d=1-e-w-2q0, d'=1-e-v-2q1, t=(v+B/2)/(1-e), x*=max(0,(l-t)/(1-t)). `verify.py` checks the 29 strict scalar guards on every band. All inequalities involving rho are bounded with e >= rho.

### 1. Assignment and independent marking thresholds
Since e(C_i,C_j)<=r-d_i-d_j+d_i*d_j, any two sets of holes of sizes floor(w_i r)+1 and floor(w_j r)+1 contain a nonadjacent cross pair, by wv>e+uh and v²>e+h² (w_i=w for i=0, v otherwise). Therefore a double-supported vertex has <=w_i r holes in at least one of its two singleton rows. Assign to that row. The singleton vertices stay in their row, giving parts T_i=C_i union X_i, sum |X_i|=b.

For marking put p_i=floor(W_i r)+1, H_i=floor((|C_i|+p_i-1)/2), where W_i=W if i=0, V otherwise. Mark in M_i all vertices outside T_i with at most H_i holes in C_i. Independently of assignment, WV>e+uh and V²>e+h² ensure the analogous cross-pair property for p_i. Every nonedge within T_i has an endpoint marked in some M_j: if neither endpoint is marked in any additional support row, their common holes in each such row number at least p_j. For zero, one or two additional support rows, choose respectively zero, one or two common holes (nonadjacent cross pair in the two-row case). Together with the two endpoints and the pivots outside the union of their supports this gives an independent (r+1)-set. The singleton-clique property ensures a nonedge has at least one assigned outsider. This argument works with independent marking thresholds; they need not equal assignment thresholds.

### 2. Caps and forced occupancy
For s selected assigned outsiders in row i, the nonedges in their union with C_i are at most w_i r s + s²/2. The hereditary lower bound is (r-1)(s-d_i). If the number x_i=|X_i| exceeded A r (respectively B r), select s=floor(A r)+1 (respectively floor(B r)+1). At z=s/r the polynomial (1-e)(z-u)-wz-z²/2 is positive by the corresponding strict guard at A and its positive derivative through A+e. The nonmaximum case substitutes h,v,B. Contradiction. Thus x_0<=Ar, x_i<=Br for i!=0. A vertex in its own row has at most (w+A)r holes for row 0 and (v+B)r holes otherwise. Summing lower and upper internal nonedge bounds on all rows except row 0 gives (r-1)(m-x_0+1)<=(v+B/2)r(b-x_0). As b<=r, this yields x_0/r >= x* (if m<x_0 the resulting inequality holds directly).

### 3. Weighted marking and truncation
This is the second new improvement. A mark in M_0 lies in a nonmaximum row, so its hole count in its own part is <=(v+B)r<q0 r. For a mark in M_i, i!=0, the own-part count is bounded by q1 r, since q1>w+A and q1>v+B. Put q_i=q0 for row 0 and q1 otherwise. Every internal nonedge has a marked endpoint, and the sum of weighted mark counts therefore bounds all internal nonedges from above:

    sum_i f(T_i) <= r sum_i q_i |M_i|.                         (1)

Repeated marks only increase the upper bound. In particular q0 need not be at least w+A.

Let z=d_i/r, y=x_i/r, c_i=c or c', D_i=d or d'. Put L_i=floor(2(r-1-H_i-x_i-q_i r)+1). The bound H_i<=(r-d_i+W_i r)/2 gives L_i>=r(c_i+z-2y)>=0 by c+l>2A or c'>2B. For any integer k<=min(L_i,|M_i|), add k marks to T_i. At most (H_i+x_i)k+k(k-1)/2 nonedges are added. Subtracting from the hereditary floor gives

    f(T_i) >= (r-1)(x_i-d_i)+q_i r k.                        (2)

If |M_i|>L_i, take k=L_i and compare (2) to f(T_i)<=w_i r x_i+x_i²/2. Dividing by r², rearranging and using rho<=e yields

    z >= q_i(c_i+z)+D_i y-y²/2.

Because q_i<1, the right side minus z decreases in z. Because D_i exceeds its cap (d>A or d'>B), it increases in y over the relevant range. For row 0 its minimum is at z=u, y=x*, where the final guard is positive. For all other rows its minimum is at z=h,y=0, also positive. Contradiction. Consequently (2) holds for k=|M_i| in every row. Summing, using sum_i(x_i-d_i)=1, contradicts (1) by the positive term r-1. This proves the theorem.

## Consequence and new obstruction at cutoff 3807
The exact initial budget outside the two largest rows is < 1-g-1/r. At fixed epsilon=1/3807 the unmodified public Setup has a new necessary restriction a<0.0701. Write q for Setup.q, lambda for Setup.lam, and V for Setup.V (unrelated to the certificate marking thresholds). qfull, jointDense and V>2 lambda imply 4a/q+q<1+a-3epsilon. qsmall gives q<1. Suppose a>=a0=0.0701. Set q0=0.46078. Since 4a/q+q-1-a increases in a for q<1 and decreases in q for q<=q0 at a0, the first two exact barrier guards imply q>q0. qfull then gives lambda>a/q-a+epsilon+q/2 >= a0/q-a0+epsilon+q/2 > a0/q0-a0+epsilon+q0/2=lambda0 (the last function increases for q>=q0 by q0²>2a0). A1 implies a<(1-V-epsilon)^2/2 (maximize the quadratic in pad), and V+pad<1 with pad>=epsilon makes the root nonnegative. Hence V<1-epsilon-sqrt(2a) < 1-epsilon-t0, t0=0.374432, but V>2lambda>2lambda0>1-epsilon-t0, contradiction. All five rational guards are checked by verify.py.

The inherited first-band lower bound on rawU excludes N>=13 at 3807 under cap 0.038. For a reset-only path with a uniform credit g=0.2288, terminal residual at rank <=13 is >1-g-11*0.0701=0.0001. Thus even the new credit is insufficient for this simple uniform reset mechanism. This is an obstruction to the architecture, not to the underlying conjecture. The bound assumes the first-band inequalities from V31/V32 and the same Setup schema; it does not exclude other architectures.

## Finite-window alternative
For 3807<=r<=4500, use initial budget 1-g-1/4500=17347/22500. With rank N=12, terminal rank 13 and a=0.07009, the formal residual is -11/900000. Exact witnesses q=.46060, lambda=.312646, V=.6252945, pad=(1-V+epsilon)/2 pass six necessary elementary guards (qfull, jointDense, V>2lambda, A1, qsmall, jointHalf). This only shows that the new elementary obstruction can be bypassed using the exact finite-window credit. It is not a full Setup witness or a proof of any new r value. For all larger r a different schedule or smaller epsilon may be used, but none is certified here.

Next: optimize the full terminal Setup with these constraints (including raw and base moment guards), then an entire terminal plan, then the rank schedule. Retain the successful conditional Lean replay at 9500; formalize the pair theorem and independently review it. No new uniform cutoff claimed.

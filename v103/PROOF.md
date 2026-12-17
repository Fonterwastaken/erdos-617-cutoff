# V103 — owner-free anchor mass and coupled budgets

Status: partial mathematical progress, NOT a proof of cutoff 998. V102 run 50132253775 replayed all exact covers and printed standard axiom dependencies for all eight V102 declarations, but failed the strict unused-variable linter at gainMonotone. The binder was renamed _hM on the V102 branch (commit 69b57ba6a9b92032b03592175211609a1156c423), and V103 is based on that correction. Do not count the failed run as a successful combined audit.

## 1. Setting and additional exact excess caps

Use the weighted minimal core of V77–V102, with r>=998, R=r-1, D nonprivate vertices, E<=r and F=E-D. Use the actual original colour bounds, the independent support capacities, and the same owner assignment, pair weights and routing as V101. For h=20, the V102 partial-credit theorem proves the scalar envelope
    0 <= A+s*u-eta*u*max(0,u-x-epsilon)-(1-ell-y)*F/r
with eta=.98, ell=.002, beta=0, epsilon=1/998 and the notation of V102 section 4. In addition V102 gives D/r<.401, D/R>.309 and the positive quadratic tail r<=1301.

For a band [l,c] of D/R, D/r belongs to [l*997/998,min(c,.401)]. If F/R>=f0, then F/r>=f0*997/998. The coefficient 1-ell-y is positive. Consequently the exact V102 upper-envelope checker may substitute this lower bound for F/r, without assuming that any scalar profile is realized as a graph. Its strict negative upper bounds prove F/R<f0.

The independent local exact replay of nine covers succeeded:

| D/R band | f0 | accepted nonempty boxes | empty | depth |
|---|---:|---:|---:|---:|
| .309–.320 | .077 | 3171 | 15 | 18 |
| .320–.330 | .068 | 3188 | 20 | 18 |
| .330–.340 | .060 | 3315 | 9 | 17 |
| .340–.350 | .052 | 3227 | 8 | 17 |
| .350–.360 | .044 | 3208 | 8 | 17 |
| .360–.370 | .036 | 3236 | 6 | 17 |
| .370–.380 | .028 | 3320 | 6 | 17 |
| .380–.390 | .020 | 3598 | 6 | 18 |
| .390–.402 | .012 | 4082 | 6 | 18 |

Total 30345 nonempty boxes. The exact maxima are asserted in excess_caps.py. The last band covers the entire remaining high range because .401*998/997<.402. These are improved necessary constraints, not nine complete exclusions.

## 2. Owner-free anchor mass lemma, valid at arbitrary rank

For receiver j write C_j for its private clique of order r-b_j, and p_x for its exterior endpoint probabilities from V101's single pair weights. Write Z for the total incoming pair mass, so sum p_x=2Z. Let Psum be the weighted sum of the unnormalized routing thresholds over incoming pairs. The expected number of G-contacts from the sample to C_j is at least (r-b_j)Z-Psum. Scale every p_x by xi in [0,1] and independently sample. The expected missing cross pairs from C_j to the sample are at most
    2*(r-b_j)*xi*Z - xi*((r-b_j)*Z-Psum).
The expected missing pairs within the sample are at most 2*k*xi^2*Z^2, k=1-1/h, by weighted Turan. There are no missing pairs within C_j. Apply the hereditary linear quota to C_j union the sample (it holds also at orders below r since the right side is then nonpositive). This yields
    R*b_j >= xi*((R-1+b_j)*Z-Psum)-2*k*xi^2*Z^2.
In normalized variables b=b_j/R, z=Z/R, the refined V101 contact accounting in a deficit box [bl,bh] and fraction box [xl,xh] gives
    ((R-1+b_j)*Z-Psum)/R^2 >= aa*z-pen,
    aa=1-epsilon+bl*(1-xh)-delta*xh, pen=rho*f>=0.
Hence for EVERY xi in [0,1],
    b>=xi*(aa*z-pen)-2*k*(xi*z)^2.
If a candidate Z0>0 satisfies aa*Z0-pen-2*k*Z0^2>bh, then no actual z>=Z0 can exist: choose xi=Z0/z, which lies in (0,1], and use pen>=0. This proves an additional safe mass cutoff independent of the V86 actual-colour moment. It does not pay any second reserve; it only restricts the allowed incoming mass of the same sample. It uses no rank-specific cap on support sizes.

## 3. Further coupled-budget lemmas (not used in the numerical exclusion)

These are general deductions that can strengthen future certificates.

First, let Fown_j be the unnormalized excess sum (s-2) over owners of j, and Q_j the excess-weighted incoming mass. Every sampled nonprivate vertex is outside A_j, and p_x<=1. Thus Fown_j+Q_j<=F. With the V101 owner quota Lo<=b+H*(Fown_j/R), this proves
    Lo+H*(Q_j/R)<=b+H*f.
One must not grant both the owner and the sample their own independent full excess budget. The present numerical replay does not yet optimize this constraint.

Second, for each owner x in sender i write m_x for its actual assigned private missed count, and u_x for the sum of incoming-to-j weights of its private-owner pairs. There are at most m_x such pairs, and their denominator is exactly o_i+m_x (the private endpoint has assigned miss zero). Thus
    (o_i+m_x)*u_x<=m_x,
    o_i*u_x<=m_x*(1-u_x).
Summing over eligible owners outside the receiver bounds the actual mass-weighted sender price for private-owner pairs. In normalized notation, with z1=Z1_j/R and Xdj the receiver-specific exact-double bound, H_j=max_(s>=3)(X_s-Xdj)/(s-2), every eligible owner has m_x/R<=Xdj+H_j*(s-2). Therefore
    sum_(private-owner incoming pairs) (o_i/R)*(w/R)
        <= Xdj*(c-o-z1)+H_j*f.
The number of eligible owners is at most D-o_j, and sum u_x=Z1_j; using f instead of the smaller residual excess is safe. Owner-owner sender price still admits the V101 upper bound C_j*z2. This removes an incompatibility of the old relaxation: a large sender price cannot coexist with almost complete consumption of private-owner endpoint mass. Exploratory tests combining this bound with the V101 hull did NOT close the remaining rank-20 interval; one adaptive test timed out. No untested coverage is claimed.

## 4. Exact lower rank-20 extension

Use the V101 two-endpoint hull and V102 J_h polynomial at h=20, with the original fcap(l) or the sharper certified .077 cap from section 1. The anchor cutoff in section 2 is checked in addition to the V101 moment cutoff. A candidate is used only if one of the two strict cutoff tests passes. A peak aa/(4k) is also tested before searching for a smaller cutoff, so a nonmonotone raw quadratic is not treated as a monotone necessary constraint. The final candidate is verified by exact comparison. The same convex endpoint score proof from V101 applies on the resulting smaller mass interval.

Four adjacent bands passed the independent exact local replay:

| D/R band | f | upper r | combined boxes | endpoints checked | strict score margin |
|---|---:|---:|---:|---:|---|
| .309–.310 | .0865 | 1301 | 600 | 13135 | 22311070390061/3487748271000000 |
| .310–.312 | .0857 | 1297 | 600 | 10836 | 2739014865459/1449003908000000 |
| .312–.314 | .077 | 1291 | 2400 | 49130 | 18299601017211816603413/1100557198739430315000000 |
| .314–.316 | .077 | 1284 | 2400 | 44364 | 1375817284070727284411/1277487606471419265000000 |

Every global scaled excess price (rmax-1)*lambda*f is strictly below 1. The exact replay in anchor_cover.py asserts the margins and endpoint counts. This covers .309–.316 with no gap; V102 covers all smaller budgets.

Substitute D0=.316(r-1), F0=0 into V102 J_20. Its coefficients are A=33259/125000, B=-21243759/62500, C=-9920741/125000. At r=1278 the derivative is positive and the value is 12423811/125000>0. Since A>0, the positive tail excludes all r>=1278 at rank 20. The remaining necessary domain is
    998<=r<=1277, .316<D/R, D/r<.401.
At r=998, 316<=D<=400. Rank 21 and 22 bounds remain those of V102. No entire additional rank is excluded for all r>=998.

## 5. Verification and release

V103 adds five scalar declarations checking the scaled-anchor cutoff, disjoint excess, individual sender inequality and tail constants. The expected combined audit count is 360, but must be verified before claiming success. The exact local arithmetic replays do not constitute an integrated graph-to-original-statement Lean proof. The previous confirmed fully successful audit remains V101 (347 declarations); V102's failed linter run is not counted as successful. The corrected V102 run and V103 combined CI must be checked.

The residual range at r=998 remains h=20..712 in the written class. The new general lemmas restrict that domain but do not prove a universal contradiction. Full graph formalization, the unconditional uniform cutoff 998, independent Comparator and any breakthrough announcement remain open. No submission is made.

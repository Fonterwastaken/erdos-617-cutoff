# V81 — rank-two weighted handshaking and arbitrary-support cheap transversals

Status: partial mathematical progress, NOT a global cutoff 998. Builds on V65–V68, V75–V78. The confirmed V78 CI [49899770143](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49899770143) checked 153 declarations and replayed all six exact rational covers. The new V81 graph and scalar kernel audit is separate. No priority claim, no Comparator certificate, no submission.

## 1. Setting

Use the weighted minimum-rank, minimum-degree-pivot class of V77–V78: r>=998, order hr+1, 3<=h<r, maximum independent pivots p_i minimizing their total degree, no r-clique, all original colour independence caps. The D nonprivate vertices have at least two supports; E=sum(supp cardinality minus 1)<=r, F=E-D. For private clique C_i, write b_i=r-|C_i|>=1, a_i=number of nonprivate vertices supporting i, B=sum b_i=D-1. Let w_i=deg_G(p_i)=r-b_i-1+a_i>=r. The private vertex degree lower bound w_i follows from V77's singleton exchange, regardless of high supports. The total graph degree upper bound is
    U=h*r*(r-1)+r*h*(h-1)+2*h
by the exact inherited Turan quota.

## 2. Weighted handshaking on a two-support block

Fix two distinct labels i,j. Let X contain every vertex supported entirely on {i,j}, so X consists of C_i,C_j and the exact doubles with precisely these supports. Let m_ij count those doubles, t=b_i+b_j, s=t-m_ij. Then |X|=2r-s. The complement H of G restricted to X is triangle-free, since any independent triple replaces two pivots and exceeds maximum independence. Each H-neighbourhood is a G-clique and has size at most R=r-1. The hereditary quota gives
    e(H)>=(r-1)(|X|-r)=R*(r-s).
Consequently s>=0 by degree counting; also s<=t<=B<=r-1. In fact V68's rank-two balanced argument gives s>=1, which we do not need.

Write q=w_i+w_j. Every edge xy of H represents a tight independent pair. It can replace the two pivots with all others untouched, even when both endpoints are doubles or both are private. Minimum total pivot degree therefore implies
    deg_G(x)+deg_G(y)>=q.
Summing over H-edges and using maximum H-degree R gives
    R*sum_(x in X) deg_G(x) >= q*e(H)>=q*R*(r-s).
This already gives the lower bound q*(r-s).

We can strengthen it without another graph assumption. For x in X, deg_G(x)>=|X|-1-R=r-s=:k. Set f(x)=deg_G(x)-k>=0. Then every H-edge has f(x)+f(y)>=q-2k>=0 because q>=2r. Weighted handshaking gives
    R*sum_(x in X) f(x)>=sum_(xy in E(H))(f(x)+f(y))
                          >=(q-2k)*e(H)>=(q-2k)*R*k.
Divide by R>0 and restore the common floor k:
    sum_(x in X) deg_G(x)>=(q-2k)*k+|X|*k=(q+s)*(r-s).  (V81a)

The result is valid with arbitrary larger supports outside X. Only the vertices actually in X have support sizes <=2. The Lean module proves the actual tight pair exchange, the finite symmetric weighted sum, the floor, and the block degree conclusion from the explicit ordered-nonedge quota and the pivot-degree lower bounds.

## 3. Global consequence and a uniform concentrated-pair exclusion

Private cliques on labels outside {i,j} are disjoint from X and have total size (h-2)*r-(B-t). Every one of their vertices has degree at least r. Ignoring all other exterior vertices, V81a and the global degree quota imply
    (q+s)*(r-s)<=2*r*r+r*h*(h-2)+r*(B-t)+2*h.            (V81b)
Since a_i,a_j>=m_ij=t-s,
    q>=2*r-t-2+2*(t-s)=2*r+t-2-2*s.

In particular no such core exists whenever
    10*t>=9*r, 40*s<=r, 2*h<=r, 10*h*(h-2)<=7*r.
Indeed the left side in V81b is at least (23*r/8-2)*(39*r/40), while the right side is at most 2.1*r*r+r*h*(h-2)+2*h. Multiply by 320:
    897*r*r-624*r <= 672*r*r+320*r*h*(h-2)+640*h
                 <= 896*r*r+944*r.
Hence r<=944, contradicting r>=998. The conditions on h hold for all 3<=h<=27 and every r>=998; the growing-rank form can apply to larger h as r grows. These are sufficient conditions on a PAIR block, not a proof such a pair exists in every core.

### V78 rank-22 residual is eliminated

For the specific V78 diagnostic support multigraph r=998,h=22,D=E=998, b=(578,399,1 repeated 20 times), a=(998,958,2 repeated 20 times), m_12=958, t=977, s=19 and q=1417+1556=2973. V81a gives
    block degree lower = (2973+19)*979 = 2929168.
The other twenty private cliques contribute >=19900120. Thus total degree >=22829288, while U=22351252. Contradiction by 478036. Even the weaker unshifted bound q*(r-s) gives a contradiction by 459435. Therefore this support multigraph cannot be realized in the normalized class. We do not claim that every rank-22 profile is excluded.

## 4. Simultaneous disjoint-block budget

Let d2 count the exact doubles and C=ceil(r*(h-1)/(r-h+1)). For each vertex use the V77 baseline degree lower bound:
    private vertex in row i: w_i;
    exact double with supports i,j: r+1-b_i-b_j;
    higher support vertex v: r-sum_(i in supp(v))b_i-C*(|supp(v)|-2).
The last expression may be negative; the actual degree minus the baseline is still a nonnegative integer. The sum of baselines is
    L0=h*r*(r-1)+r*E+D+2*r-1+Q-2*P-C*F+d2,
where P=sum b_i*a_i and Q=sum b_i^2. The total surplus is at most U-L0.

For each pair define
    delta_ij=(w_i+w_j+s)*(r-s)
       -[(r-b_i)*w_i+(r-b_j)*w_j+m_ij*(r+1-t)].
V81a says the surplus on X_ij is >=max(0,delta_ij). If the chosen label pairs form a matching, their actual support blocks are disjoint, since no vertex has empty support. Therefore EVERY label matching M satisfies the new necessary condition
    sum_({i,j} in M) max(0,delta_ij)<=U-L0.             (V81c)
This is stronger than testing each pair separately, and the largest left side can be found by maximum-weight matching on the h labels. Higher supports outside pair blocks do not cause double counting. The finite nonnegative surplus aggregation is formalized; the graph-to-baseline identity remains written.

## 5. Low-budget exclusion for arbitrary supports

This is a different argument, which does not use a near-saturated pair or minimum pivot degree.

Let R=r-1, h>=3, B=D-1. For a nonprivate vertex v with support set S, put M_i=C_i minus N_G(v), x_i=|M_i| for i in S. Call an endpoint i cheap if
    (b_i+1)*x_i+binom(b_i+1,2)<R.
If every nonprivate vertex has at least one cheap supported endpoint, assign each to one of them. A row i receiving b_i+1 or more assigned vertices contains r+1 vertices formed from C_i and b_i+1 such vertices. Its nonedges number at most
    sum of their private missed counts + binom(b_i+1,2)<R
by the definition of cheap (take the maximum of the b_i+1 individual miss counts). This contradicts the hereditary quota. Thus every row receives <=b_i and D<=B, impossible. No Hall assignment or upper support-size bound is required.

Suppose then v has no cheap endpoint. Define a=B-h>=0, m=a+1=D-h, c_i=b_i+1, A=R-m*(m+1)/2. Since b_i<=m, the failed cheap inequality gives c_i*x_i>=A for every i in S. Assume A>0. All M_i are nonempty. Choose independently a uniform representative in every M_i. If no pair is adjacent in G, these |S| vertices together with v and the pivots outside S give an independent h+1-set. Thus at least one chosen pair is adjacent, and the union bound gives
    1<=sum_(i<j in S) e_G(M_i,M_j)/(x_i*x_j).
For private cliques, the quota on C_i union C_j bounds their cross G-edges by R+(b_i-1)*(b_j-1) (expand the count of potential cross pairs; the bound is also valid when the basic quota is nonpositive). Since sum_i(b_i-1)=a, the product is at most a*a/4. Moreover
    2*sum_(i<j in S)c_i*c_j <= (B+h)^2-4*h,
by extending to all labels and using c_i>=2. Consequently
    A^2 <= (R+a*a/4)*((B+h)^2-4*h)/2.                 (V81d)
This proves a necessary scalar condition for every actual core, including arbitrary support sizes. The union bound is over actual representatives, not an independence assumption about pair events.

### Uniform analytic contradiction at square-root budget

Suppose R>=2*B^2. Then A>0. Set z=h-3>=0, so B=a+z+3. Write c=(a+1)*(a+2) and n=(a+2*z+6)^2-4*(z+3). Clearing denominators, (V81d) requires
    2*(2R-c)^2-(4R+a*a)*n <=0.
At R0=2*(a+z+3)^2, expansion gives
    32*z^3*a +32*z^3 +68*z^2*a^2 +304*z^2*a +256*z^2
    +44*z*a^3 +348*z*a^2 +896*z*a +672*z
    +9*a^4 +96*a^3 +426*a^2 +840*a +584 >0.
The difference at R versus R0 is
    (R-R0)*(8*(R+R0)-8*c-4*n).
This is nonnegative because R>=R0 and
    4R0-2*c-n = 4*z^2+12*z*a+28*z+5*a^2+30*a+44>=0.
Hence (V81d) is impossible. In every core,
    2*(D-1)^2>r-1.                                    (V81e)
In particular D>=24 at r=998, uniformly without the two-support condition. The polynomial positivity proof is in Lean; the actual representative probability count and cheap assignment are written arguments. A separate exact integer check of all 210 combinations 4<=D<=23,3<=h<D at r=998 gives minimum margin 70788 and verifies monotonicity in r.

## 6. Residual and limits

A dispersed support-count diagnostic surviving V78 and V81 is r=998,h=40,D=E=998 with deficits (180,95,90,18 repeated three times,17 repeated 34 times). The first label has one extra outgoing double; every other label sends exactly its deficit count, cycling through the next 39 distinct labels in cyclic order repeatedly. Every proper nonempty subset has an outgoing crossing edge, so D_J<=B_J. The incidence counts are 41..202. P=84440,Q=60323, top-three deficit sum 365. The global degree reserve U-L0=665522. All 780 pair corrections are strictly negative (largest -1792), so even the maximum disjoint-block budget is satisfied. V78's scalar left-minus-right is negative for every tested pair (largest -2326534320). This diagnostic is not known to meet every earlier graph/cost constraint, let alone to be a graph realization; no such claim is made. It shows the new budgets alone cannot imply the universal exclusion.

The remaining V79 ranges must now additionally respect V81b/c/d/e; these new conditions do not eliminate every point of the scalar relaxation. In particular budgets between square-root size and the existing V79 lower endpoints, and higher ranks, remain open. No original-statement Lean theorem, independent Comparator run or unconditional cutoff 998 exists from these results. The new branch does not justify a breakthrough announcement.

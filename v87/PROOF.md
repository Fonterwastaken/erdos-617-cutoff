# V87 research — joint actual-colour contact deficiency

Status: partial mathematical progress, NOT a global cutoff 998 or the completion of the roadmap's independent Comparator stage. The previous corrected V86 run [49922314445](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49922314445), commit f1ff2536307786a1e369e7c2e5e3c393230604c2, succeeded with 218 audited declarations and the exact diagnostic replay. No priority claim or submission.

## 1. A weighted independent-set lemma

For a finite simple graph F with nonnegative weights w_x, there is an independent set of total weight at least sum_x w_x/(deg_F(x)+1).
Proof by induction: choose a vertex v maximizing w_v/(deg_F(v)+1). The sum of the ratios over its closed neighbourhood is at most w_v, since it has deg_F(v)+1 vertices and no ratio exceeds that of v. Delete that closed neighbourhood; degrees of surviving vertices can only decrease, so their ratios can only increase. Apply induction to the residual graph and adjoin v. This proves the claimed bound without any probability or independence-of-events assumption.

In particular for every integer q>=1 and degree d>=0,
    1/(d+1) >= (2q-d)/(q(q+1)),
because (d-q+1)*(d-q)>=0. Taking all weights one and summing gives the exact linear Turan tangent
    e(F) >= q*|V(F)| - binom(q+1,2)*alpha(F).              (87.1)
The inequality is valid for all sizes and ranks; the right hand side is allowed to be negative.

## 2. A joint actual-colour inequality for arbitrary anchors

Let A be any anchor subset of an actual r-coloured counterexample restricted to a weighted minimal core G (selected colour), and T any disjoint exterior vertex set. For a foreign colour k let c_k(x) be the number of k-edges from x into A and define the nonnegative tangent excess
    L_k=e_k(A)-q*|A|+binom(q+1,2)*r >=0
by (87.1) and the original alpha_k<=r.

Put W_k={x in T : c_k(x)<(q+1)/2}, and give each x in W_k the positive weight
    w_k(x)=binom(q+1,2)-q*c_k(x).
For ANY k-independent U subset W_k, remove from A the union of all k-neighbours of U. The remaining set has at least |A|-sum_(x in U)c_k(x) vertices and its k-independence is <=r-|U|, since it can be joined to U. By (87.1), the number of k-edges in A is at least
    q*(|A|-sum_(x in U)c_k(x))-binom(q+1,2)*(r-|U|).
Therefore
    sum_(x in U) w_k(x)<=L_k.                           (87.2)
This constrains every independent subset of the deficient-contact vertices in the actual k-colour graph on W_k. The earlier absence-only moment arguments use q=1; this permits additional deficient-contact levels.

The weighted independent-set lemma gives
    sum_(x in W_k) w_k(x)/(deg_k(x,W_k)+1)<=L_k.
Sum over all foreign colours and apply Cauchy-Schwarz over the pairs (k,x) with x in W_k:
    [sum_(k,x) sqrt(w_k(x))]^2
      <= (sum_k L_k)*(sum_(k,x)(deg_k(x,W_k)+1))
      <= L*(2*m_G(T)+N),                               (87.3)
where N=sum_k |W_k|, L=sum_k L_k=m_G(A)-R*(q*|A|-binom(q+1,2)*r), and R=r-1. The final inequality uses the disjointness of actual foreign colour edge classes; no pair in T can contribute to two different foreign-colour degree sums. This is a new joint weighted-contact condition, not an assertion that all cores have small L.

## 3. Balanced two-anchor case in the weighted minimal core

Assume h>=3 and let A have exactly 2r vertices and contain at most two of the original pivots. Retain h-2 original pivots outside A (if A contains fewer than two, discard extra pivots arbitrarily). If G minus A has no independent set of size h-1, the retained h-2 pivots are maximum there, and every remaining vertex has nonempty support among them. Weighted support excess cannot increase, as each support shrinks. The residual has exactly (h-2)r+1 vertices, and inherits the actual original colour bounds and no-r-clique property. This contradicts minimum weighted-core rank. Thus an exterior independent set T of size t=h-1 exists. The new general Lean multiAnchorAlternative proves the finite deletion-or-independent-set alternative for an arbitrary retained pivot set, and can also trim a larger residual to the required size.

The vertices of A with no G-neighbour in T form a G-clique: otherwise an independent pair there would extend T to an independent h+1-set. There is no r-clique, so at most R such vertices exist. Hence total G-contacts between A and T are at least 2r-R=r+1.

Use q=2 in section 2. For each k, W_k consists of the vertices with zero or one k-contact into A, weighted 3 or 1 respectively. Write z for the total zero-contact incidences over k,x, n1 for the one-contact incidences, and d=n1+2*z. Since each x has sum_k c_k(x)=2r-deg_G(x,A),
    sum_k (2-c_k(x))_+ >= deg_G(x,A)-2.
Summing gives d>=d0=max(0,r+1-2*t). We have N=d-z, 0<=2*z<=d. Since T is G-independent, 2*m_G(T)=H=t*(t-1). The excess in (87.3) is exactly L=m_G(A)-rR. Using sqrt(3)>=19/11, because 19^2<3*11^2, yields
    (11*d-3*z)^2 <= 121*L*(H+d-z).                      (87.4)

This is the desired actual-colour bound on a balanced anchor containing any two private rows, if the anchor is formed to have exactly 2r vertices and at most two pivots. It does NOT apply unmodified to an arbitrary smaller rank-two block of size 2r-s.

## 4. Eliminate the unknown contact counts exactly

When d0>0, fix x=z/d in [0,1/2]. The expression d^2/(H+d*(1-x)) is increasing in positive d, since cross multiplication shows its value at d>=d0 is at least its value at d0. Equation (87.4) implies
    L >= (d0^2/121) * min_(0<=x<=1/2) (11-3*x)^2/(H+d0*(1-x)).
The derivative has the sign of 5*d0-6*H+3*d0*x (all other factors positive). Hence the exact minimizer is
    x*=min(1/2,max(0,(6*H-5*d0)/(3*d0))).
If 13*d0<=12*H then x*=1/2, giving the simple bound
    361*d0^2 <= 242*L*(2*H+d0).                         (87.5)
For clarity, the following polynomial proves the endpoint case directly in integers. Put v=d-d0>=0, u=d-2*z>=0, A0=2*H+d0. Then
    (19*d+3*u)^2*A0 - 361*d0^2*(2*H+d+u)
      = 361*v*d0*(4*H+d0)+361*v^2*A0
        +19*u*d0*(12*H-13*d0)+114*v*u*A0+9*u^2*A0 >=0.
Equation (87.4) gives (19*d+3*u)^2 <=242*L*(2*H+d+u). Multiply by A0, combine, and cancel the positive 2*H+d+u. This proves (87.5) without real optimization. JointAnchor.lean checks this scalar argument from the explicit moment premise.

For comparison, the old hereditary quota on A union T (size 2r+t, each foreign colour has at least r+2t edges by the tangent) gives
    rR+L+2r*t-c_G(A,T)+binom(t,2) >= R*(r+2t),
so L>=d0-binomial(t,2) if d0>0. The strongest of these two lower bounds can be used, not their sum.

At r=998:
    h=40: d0=921, H=1482, joint L>=326 versus old L>=180;
    h=50: d0=901, H=2352, joint L>=217 versus old L>=0;
    h=100: joint L>=48 versus old L>=0.
All are necessary conditions. If h is sufficiently large, d0=0 and the argument gives no positive lower bound. anchor_bound.py computes the exact rational minima and verifies endpoint conditions. It does not enumerate graphs or certify universal parameter coverage.

## 5. Terminal limitation and decision

For the modified V85 support diagnostic (r=998,h=40,D=E=998; deficits 250,200,100,three 13s,34 12s), the support multigraph alone does not determine the foreign edge excess L(A) of an actual balanced anchor. No certified upper bound below 326 on an appropriate A has been established for all its potential graph realizations. Thus we cannot count this diagnostic as eliminated by V87. The joint theorem supplies a graph-level necessary constraint, not a cheap-saturated-selector theorem or an exhaustive exclusion.

The remaining mathematical obligation is to derive a universal upper bound on the same joint excesses, or another contradiction using actual original colours and the global support structure. The high-rank and heavy-concentrated branches are still not covered. No unconditional original-statement Lean theorem exists at 998, so an independent terminal Comparator run and a breakthrough announcement are not possible on this evidence.

The new seven Lean declarations concern the general finite anchor reduction and scalar inequalities. The weighted independent-set lemma, colour-to-weight reduction, aggregated Cauchy argument and use of actual minimality are written graph deductions, not an end-to-end kernel proof. Check the V87 CI before counting 225 declarations as verified. This is research V87, not the roadmap's completed publication gate.

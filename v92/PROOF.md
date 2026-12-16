# V92 — coupled receiver moments and the complete rank-14 branch

Status: partial mathematical progress, NOT a global cutoff 998 or completed release gate. This branch is intentionally based on V88 (confirmed 234-declaration audit), rather than making its correctness depend on the still-pending V90/V91 modules. It uses V82 independent transversals, V83 shared occupancy, V86 weighted actual-colour moment, and V88 Brouwer-dependent interval coverage. The new graph argument is written below; the scalar inequalities are formalized separately. No novelty or priority claim.

## 1. Setting and result

Use the weighted minimum-rank, minimum-degree-pivot core class from V77–V88, r>=998, h independent pivots, hr+1 vertices, no r-clique, all inherited original colour independence bounds <=r. Write R=r-1, D nonprivate vertices, E<=r their weighted excess, B=sum b_i=D-1, b_i>=1. Let d=D/R and e=1/R<=epsilon=1/997.

We prove the entire h=14 branch is impossible uniformly for r>=998, including arbitrary higher supports. The high-budget part relies on the classical Brouwer theorem and the V78/V88 written exchange envelope. This is a whole-rank exclusion within the weighted class, not an original-statement Lean theorem.

## 2. Sharper common transversal threshold

Suppose d<=c for a fixed rational c>0. For every label set J, the sum of private cross-edge quotas incident to i in J is bounded by
    (h-1)*R+(b_i-1)*sum_(j!=i)(b_j-1)
      <=(h-1)*R+(B-h)^2/4.
Here the mandatory one-unit deficit of EVERY label is subtracted before applying the product bound. Since B-h>=0, the normalized row sum is at most
    (h-1)*e+(d-(h+1)*e)^2/4.
If 2*c*(h+1)<=4*(h-1), then
    (d-(h+1)*e)^2+4*(h-1)*e
       <=(c-(h+1)*epsilon)^2+4*(h-1)*epsilon.
First use 0<=d-(h+1)*e<=c-(h+1)*e. The remaining difference between the expression at epsilon and e equals
    (epsilon-e)*(4*(h-1)-2*c*(h+1)+(h+1)^2*(e+epsilon))>=0.
Choose X>=0 with X^2 at least the last upper bound.

For completeness, whenever each private list in J has size >XR, the independent uniform choices have pair-conflict probabilities p_ij with every row sum strictly below 1/4. The V82 recurrence proves positive probability of an independent transversal: for any finite label subset T, if P(T) denotes the probability of no conflict, then
    P(T)>=P(T minus {i})-sum_(j in T minus {i})p_ij*P(T minus {i,j}).
Inductively P(T minus {i,j})<=2*P(T minus {i}); hence P(T)>=P(T minus {i})/2>0. Singleton sets are immediate. Independence of a specified pair event from choices outside its two labels justifies each subtracted probability bound. Thus X*R is a safe upper bound on the minimum assigned private miss, since otherwise representatives from all supported missed lists plus the vertex violate support capacity. It is also a safe common-list routing threshold P_j<=XR for the missing pairs inside the owner rows: a transversal from the union of their alternate supports would extend that independent pair past support capacity. This is exactly the V82 routing argument and has no support-size-two assumption.

## 3. Couple ownership, occupancy and colour moment

Use V82's minimum-miss assignment and routing of each missing pair to one alternate label. A receiver row j has actual owner count o_j and surplus S_j=m_j-R*(o_j-b_j)>=0. For every sender i use a safe denominator beta_ij<=R*(c+X) in the V82 sampling construction, since its actual owner count is <=D<=cR and each assigned miss <=XR. One may simply choose the common denominator R*(c+X)>0 for every sender. Set Z_j=sum_i c_ij/beta_ij, where c_ij counts actual missing pairs routed from i to j. Shared occupancy gives Z_j+o_j<=a_j<=D. Normalize b=b_j/R, o=o_j/R, z=Z_j/R. Hence
    o,z,b>=0, o+z<=c.

The actual quota in row j, with m_j<=XR*o_j+binom(o_j,2), gives
    L*o<=b, L=1-X-c/2.
This follows by dividing the quota R*(o_j-b_j)<=m_j by R^2 and using o<=c. No independent worst-case cap on receiver ownership is assumed.

Write k=1-1/h. The rank-sensitive receiver sampling at xi=1 (V86) gives
    S_j/R^2 >= (1-e+b-X-2o)*z-2*k*z^2.
The actual-colour moment from V86 gives a second, independent restriction. Its derivation uses the weighted missing-colour mass M and the bound on the G-missing weighted pairs by Motzkin-Straus. In particular
    M^2<=b_j*R*(M+4*k*Z_j^2).
Since each routed pair has at least r-b_j-P_j contacts into C_j, the same sample gives
    M >= (R+b_j-1-P_j)*Z_j >= R*(a+b)*Z_j,
    a=1-X-epsilon.
We can use this LOWER coefficient R*(a+b) directly, rather than approximating the actual moment denominator: by the monotonicity and cancellation argument of V86.momentCap (or cross multiplication), for a>=0,
    [(a+b)^2-4*k*b]*z <= b*(a+b).                    (92.1)
For z=0 this is immediate; for z>0 it follows by eliminating M and dividing the original inequality by R^3. This normalized inequality remains valid even when its left coefficient is nonpositive.

It suffices for every receiver to prove
    c+2*X+epsilon+2*o+2*k*z-b<1.                     (92.2)
Indeed the rank-sensitive sampling then gives S_j>=R^2*(c+X)*z>=sum_i c_ij. This includes z=0 via S_j>=0. Summing over j contradicts sum S_j=sum m_j-R and sum_(i,j)c_ij=sum m_j. The proof couples three constraints on the SAME receiver, instead of treating the largest o, largest z, and smallest b as independently possible.

## 4. A two-branch scalar certificate

Choose rational constants B0,U,Z,J satisfying
    0<L<=2, k>=0, a>=0,
    B0<=L*U, 0<=J<=1, 2-2*k<=J*L,
    2*a+2*B0<=4*k,
    den0=(a+B0)^2-4*k*B0>0,
    B0*(a+B0)<=den0*Z,
    c+2*X+epsilon+(2-L)*U+2*k*Z<1,
    c+2*X+epsilon+2*k*c+(J-1)*B0<1.
All constants used below are positive except that J-1 is nonpositive.

If b<=B0, then o<=U. Also the denominator in (92.1) is at least den0, since its difference from den0 is (B0-b)*(4*k-2*a-B0-b)>=0. Its numerator b*(a+b)<=B0*(a+B0). Therefore z<=Z. Using L*o<=b,
    2*o-b<= (2-L)*o <= (2-L)*U.
The first strict certificate inequality now proves (92.2).

If b>=B0, shared occupancy gives
    2*o+2*k*z-b<=2*k*c+(2-2*k)*o-b
                    <=2*k*c+(J-1)*b
                    <=2*k*c+(J-1)*B0.
Here the second inequality uses (2-2*k)<=J*L and o>=0, followed by L*o<=b and J>=0; the last uses J<=1. The second strict certificate inequality proves (92.2). No interval subdivision in b and no assumed support-count realization is needed.

At h=14 choose
    c=.169, X=.275425, B0=.049, U=.077, Z=.092, J=.224.
All decimals are exact rationals. The two margins are both positive (about .003576 and .003314). The companion joint_cover.py checks the exact inequalities and records their exact margins; rank14Constants in Lean checks the same constants. Thus every weighted minimal core of rank 14 has D/R>.169.

## 5. High-budget overlap closes rank 14

V88's Brouwer-enhanced weighted degree-exchange envelope was already certified for h<=14 and D/r>=.18 (using the adjacent H14–H22 and earlier V79 intervals). Run its unchanged exact rational checker on H=14, D/r in [.168,.18]. The local exact replay yielded 434 accepted nonempty boxes, 7 empty boxes, maximal depth 13, largest accepted upper bound -29285361/79680320000000. Thus this entire additional closed interval is excluded, not just its endpoints.

For r>=998, the low-budget conclusion D/R>.169 implies
    D/r>.169*(1-1/r)>=.169*997/998>.168.
Therefore the two exclusions overlap and there is no rank-14 core. This is conditional only on the already written graph reductions and the classical Brouwer theorem, not on V90/V91 or on a two-support assumption. It does NOT prove that the original counterexample must have rank <=14.

Also replayed H=15 on [.196,.205]: 2301 accepted nonempty boxes, 10 empty, depth 17, largest upper -22621043841/407963238400000000. Combined with V88, rank 15 has D/r<.196. The new low-budget branch at h=15 forces D/R>.165, leaving a nonempty gap. This is an explicit remaining mathematical branch, not merely a Lean task.

## 6. Other exact low-budget branches

The same two-branch certificate was verified locally using rational arithmetic for the following fixed ranks and thresholds c. Each proves D/R>c for the corresponding rank, independent of maximum support size:
    h=15: c=.165
    h=16: c=.161
    h=18: c=.154
    h=20: c=.146
    h=22: c=.139
    h=30: c=.110
    h=40: c=.074
The exact constants appear in joint_cover.py and otherConstants. These are lower bounds on budgets, not entire rank exclusions. The rank-40 diagnostic with D=998 is not excluded by its new lower bound.

## 7. Verification and terminal gap

The new seven declarations in JointLowRank.lean check small-mass monotonicity, the coupled two-branch scalar inequality, normalization, exact rational constants and the overlapping scale. The full graph-to-moment proof, routing, Brouwer theorem and interval proof remain written dependencies, not all integrated Lean. This independent branch starts from V88's confirmed 234 declarations; a successful CI would check 241 declarations on this branch, not add seven to the unconfirmed V91 count. The local exact Python replay verifies the new intervals. The CI status must be checked before claiming a completed combined audit.

The project still lacks a universal graph contradiction for the remaining ranks and budgets, in particular the concentrated high-budget middle-rank cases. No unconditional theorem for cutoff 998, original-statement Lean proof, independent Comparator, or announcement is justified. The numerical interval certificates certify exclusions only within their proven mathematical domains. They are not a complete graph feasibility solver.

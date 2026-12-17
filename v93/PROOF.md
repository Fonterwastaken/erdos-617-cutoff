# V93 — finite-transversal recurrence closes rank 15

Status: partial mathematical progress, NOT a global cutoff 998 or completed release gate. The corrected V92 audit [49935727671](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49935727671) succeeded with 241 declarations and its exact rational coverage replay, including the complete rank-14 budget overlap. V93 is based on this independently verified branch. V90 and V91 failed because of a syntax ambiguity in V90.nearAttachmentCap; all other listed V90/V91 proof bodies were checked without sorryAx. The implication spacing was corrected on both branches, and the V91 trigger now includes its V90 dependency. A new successful workflow is required before claiming a completed combined audit.

## 1. Setting

Use the weighted minimal core of V77–V92 on hr+1 vertices with r>=998, h independent pivots, private cliques C_i of size r-b_i, b_i>=1, D nonprivate vertices, sum_i b_i=D-1, weighted excess E<=r, no r-clique, all inherited original colour independence caps and quotas. All nonprivate supports have size at least two; no upper bound of two is imposed.

Write R=r-1, d=D/R, e=1/R<=epsilon=1/997, and suppose d<=c. Every pair of private cliques satisfies
    e_G(C_i,C_j)<=R+(b_i-1)(b_j-1).
All calculations below are conditional only on this actual weighted core and the previously written V82/V83/V86 graph deductions.

## 2. Finite-size probability recurrence

For any m-label subset T of the h labels and fixed i in T, the sum of private cross-edge quotas incident to i within T is at most
    (m-1)*R+(B-h)^2/4, B=D-1.
Indeed the product of b_i-1 and the sum of all other b_j-1 is at most (B-h)^2/4. The normalized bound is
    (m-1)*e+(d-(h+1)*e)^2/4
    <= rho_m := max(c*c/4,(m-1)*epsilon+(c-(h+1)*epsilon)^2/4).
To verify this without a monotonicity assumption in e, first use 0<=d-(h+1)*e<=c-(h+1)*e. The quadratic in e with d replaced by c is convex on [0,epsilon], so its maximum is at an endpoint. Equivalently, the difference between epsilon times its linear interpolation and epsilon times its value is epsilon*(h+1)^2*e*(epsilon-e)/4>=0.

Let each label in an arbitrary collection have a private list of size >X*R. Choose a uniformly random element from each list independently. Write P(T) for the probability of no G-edge between chosen representatives within T, and p_ij for the pair-conflict probabilities. Then sum_(j in T minus i) p_ij<=rho_m/X^2. The elementary V82 probability identity gives
    P(T)>=P(T minus {i})-sum_j p_ij*P(T minus {i,j}).
To justify it, on the event of no conflict on T minus i, a failure must involve i. For a fixed j, that bad pair is independent of all choices outside i,j, and no conflict on T minus i implies no conflict on T minus {i,j}.

Instead of using the same factor 1/2 for all m, choose positive rational factors q_1=1 and q_m satisfying
    rho_m <= X^2*q_(m-1)*(1-q_m).
Inductively P(T minus {i,j})<=P(T minus {i})/q_(m-1). Substitution gives
    P(T)>=q_m*P(T minus {i})>0
for every m up to the number of positive certified ratios. This proves an independent transversal. In exact arithmetic we choose downward-rounded positive q_m <= 1-rho_m/(X^2*q_(m-1)). The rounding is conservative; the verifier checks the cross-multiplied inequality explicitly.

For assigned minimum-miss bounds we require the ratios through m=h, yielding X*R as a bound on every assigned private miss, as in V82. For the common missed lists of a missing pair inside an owner row i, all alternate labels belong to the complement of i. Thus only m<=h-1 is required. A separate certificate at threshold P*R can be smaller than X*R. If there is exactly one alternate label the common missed list must be empty by tight support capacity. For two or more labels, if every common missed list were larger than P*R, the independent transversal just proved, together with the original missing pair, would violate support capacity. Therefore all missing pairs can be routed once to an alternate receiver j with combined G-contact into C_j at least r-b_j-P*R. This is the actual graph-routing step, with no restriction on support sizes.

## 3. Receiver-specific sender denominator

Take the minimum-miss assignment, missing-pair routing, and row surplus S_j=m_j-R*(o_j-b_j)>=0 of V82. Normalize the actual owner count at receiver j as o=o_j/R. Every OTHER row i owns at most D-o_j<=R*(c-o) vertices: owner sets are disjoint and their total size is D.

For all incoming groups i->j, choose the SAME safe denominator
    beta_j=R*(c-o+X).
It is positive because c>=o and X>0. Every endpoint in a routed class has incident missing-pair count <= beta_j, since the V82 bound uses only the actual sender owner count and the maximum assigned private miss. Every such pair touches at least one eligible owner with support j. Thus the scaled mass Z_j=sum_i c_ij/beta_j is at most the total number of these distinct eligible owners. They exclude the actual owners of row j and belong to the a_j supported vertices. Consequently Z_j+o_j<=a_j<=D. Put z=Z_j/R and b=b_j/R. Then o,z,b>=0, o+z<=c.

Use the independent endpoint sampling of V82 with xi=1 and this smaller denominator. The probabilities are in [0,1] and their sum is 2Z_j. The expected contact is >= (r-b_j-P*R)*Z_j. By V86's weighted Turan inequality the expected number of missing pairs is at most 2*k*Z_j^2, k=1-1/h. The inherited quota therefore gives
    S_j/R^2 >= (1-e+b-P-2*o)*z - 2*k*z^2.
The actual-colour weighted moment of V86 also applies to the very same sample. With a=1-P-epsilon>=0, its missing-colour mass is >=R*(a+b)*Z_j. The monotonicity and cancellation argument in V86/V92 gives
    [(a+b)^2-4*k*b]*z <= b*(a+b).                   (93.1)
If z=0 this holds trivially. The inequality is valid regardless of the sign of the coefficient.

The incoming cost is exactly beta_j*Z_j = R^2*(c-o+X)*z. Comparing to the reserve, it suffices to prove
    c+X+P+epsilon+o+2*k*z-b<1.                      (93.2)
The coefficient of o is now ONE, not TWO as in V92. A receiver with z=0 has zero incoming cost and nonnegative surplus. If every receiver satisfies the comparison, summing gives sum m_j-R=sum S_j>=sum_(i,j)c_ij=sum m_j, contradiction. This is a global graph argument; the scalar certificate below does not assume any additional owner orientation.

## 4. Exact two-branch polynomial bound

Let C=1-2*c-X-P-epsilon. For a rational split B0>=0 write
    p2=C+2*a-6*k+1,
    p1=a*a+C*(2*a-4*k)-(2*k-1)*a,
    p0=C*a*a.
Assume k>=1/2, 2*a+2*B0<=4*k, den0=(a+B0)^2-4*k*B0>0, p2<=0, p1<=0, and
    p0+p2*B0^2+p1*B0>0,                            (93.3)
    c+X+P+epsilon+2*k*c-B0<1.                     (93.4)

If 0<=b<=B0, the moment denominator den(b)=(a+b)^2-4*k*b is >=den0>0, because den(b)-den0=(B0-b)*(4*k-2*a-B0-b)>=0. The polynomial identity
    (C+b)*den(b)-(2*k-1)*b*(a+b)
      = b^3+p2*b^2+p1*b+p0
      >=p0+p2*B0^2+p1*B0>0
uses only the signs of p2,p1 and b>=0. Combine with (93.1) and divide by den(b)>0:
    (2*k-1)*z<C+b.
Shared occupancy gives
    o+2*k*z <= c+(2*k-1)*z < c+C+b.
This is exactly (93.2).

If b>B0, occupancy and 2*k>=1 imply o+2*k*z<=2*k*c. Thus (93.4) proves (93.2) immediately. There is no floating-point search or interval enumeration in b. Note this version no longer needs V92's separate receiver ownership inequality L*o<=b; it uses only the stronger sender denominator, occupancy and weighted moment.

## 5. Complete rank-15 exclusion

Use h=15 and the following exact rational constants:
    c=393/2000=.1965
    X=13173/50000=.26346
    P=12827/50000=.25654
    B0=17/200=.085
    k=14/15.
The lower probability ratios for X, in units of 1/1000000, are
    1000000,860929,830203,806513,782912,757911,730860,
    701127,667842,629650,584237,527186,448609,319817,722.
For P they are
    1000000,853325,819323,793224,767207,739448,709057,
    675093,636171,589955,532000,452370,322282,1434.
All are positive, and each cross-multiplied recurrence inequality holds exactly. The two polynomial conditions have exact positive margins:
    (93.3): 96463978837314757/77423982265625000000
    (93.4): 6949/9970000.
The denominator at B0 is 2738632007331083/7455067500000000>0. Thus no weighted rank-15 core has D/R<=.1965.

The already successfully replayed V92 high-budget interval H=15,D/r in [.196,.205], together with V88/V79, excludes every D/r>=.196 for this rank. Since
    .1965*997/998-.196 = 121/399200>0,
the remaining branch D/R>.1965 implies D/r>.196. Therefore there are NO weighted cores of rank 15 for any r>=998. The two sides overlap, so the closed boundary is covered. This is a written mathematical result within the actual weighted class, dependent on V82/V83/V86 written graph steps and V88's classical Brouwer application; it is not an end-to-end Lean theorem from the original statement.

## 6. Additional exact budget branches

The same finite-ratio and polynomial checks succeed for these fixed ranks with the following c values, giving D/R>c:
    h=16: .191
    h=17: .187
    h=18: .183
    h=19: .179
    h=20: .175
    h=21: .172
    h=22: .168
    h=23: .164
    h=30: .139
    h=40: .104
The thresholds X,P,B0 are in finite_cover.py. The exact rational arithmetic was run locally, and the companion script reproduces it. These exclusions improve the earlier low-budget bounds but do NOT close the remaining high-budget middle ranks. In particular the V85 rank-40 diagnostic D=E=r is not excluded by D/R>.104.

## 7. Verification and release

The seven new Lean declarations check the finite probability step, convex endpoint arithmetic, scalar polynomial payment, rational constants, rounded recurrence certificates and overlap. They do not formalize all probability/graph deductions or the terminal original statement. Check the V93 workflow before counting 248 declarations as verified on this independent V92 branch.

No exhaustive exclusion of all weighted cores with h>=16 has been obtained. No unconditional cutoff 998, terminal Lean theorem, independent Comparator or breakthrough submission is justified. The numerical labels V90–V93 denote research iterations, not completed release gates. The user-requested full proof remains open; no future completion time is asserted.

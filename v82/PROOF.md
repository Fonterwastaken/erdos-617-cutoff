# V82 — exact incidence payment, arbitrary supports and a finite receiver envelope

Status: partial mathematical progress, NOT a global cutoff 998. Builds on Tilley/Sneiderman's private-clique reduction and the written V42, V49, V62 routing/sampling arguments, V65 graph exchange, and V77–V81 weighted minimal-core class. The new scalar envelope and uniform tests are separate from the graph derivation. No novelty or priority claim. No Comparator on an unconditional theorem.

V81 corrected CI [49902922009](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49902922009) at b7a260d653ee792f7d1a9d6966471a00d12498ef succeeded with 169 declarations. It reproduced the arithmetic diagnostics, including the 478036 strengthened rank-two contradiction. The new V82 workflow must pass separately.

## 1. Setting and objective

Fix r>=998, R=r-1, and a weighted minimal core as in V77–V81. Its private cliques C_i have size r-b_i, b_i>=1. Every vertex outside these cliques has a support set S_v of size >=2. There are D such vertices, B=sum b_i=D-1, E=sum_v(|S_v|-1)<=r. Define a_i=number of nonprivate vertices supporting i, a_ij=number supporting both i,j. Thus a_i>=b_i+1. The certificate below in fact only needs the original pivot exchange, quota, clique and support conditions, not minimum degree.

For each i,j, the hereditary quota on C_i union C_j gives
    e_G(C_i,C_j)<=K_ij=R+(b_i-1)*(b_j-1).
Use actual support sets (a multiset of subsets of the label set), not an assumed owner orientation or a graph-realizability assumption. Every certificate condition must hold for ALL assignments compatible with the minimum-miss rule.

## 2. Individual minimum-miss and common-list bounds

For J with at least two labels set
    L(J)=min(sum_(i<j in J) K_ij, 4*max_(i in J) sum_(j in J,j!=i) K_ij).
If a nonempty list in each C_i for i in J has size >sqrt(L(J)), there is an independent transversal. For the first bound use independent uniform choices and the union bound. For the second let p_ij be the probability of a crossing G-edge. The row sum of p_ij is strictly <1/4. For a finite index subset T write P(T) for the probability of no bad pair. Independence from all choices outside a specified pair gives
    P(T)>=P(T minus {i})-sum_(j in T minus {i}) p_ij*P(T minus {i,j}).
Inductively P(T minus {i,j})<=2*P(T minus {i}); hence P(T)>=P(T minus {i})/2>0. This is the V42 elementary recurrence, not an independence assumption for overlapping events.

Choose each nonprivate vertex's owner from its supports to minimize its missed count (ties arbitrary). For v, if each supported private missed list admitted the above transversal, the representatives plus v and untouched pivots give an independent h+1-set. Therefore its assigned miss is <=floor(sqrt(L(S_v))). For an exact double on i,j, use the sharper V65 shifted product bound
    X_v=1+floor(sqrt((b_i-1)*(b_j-1)+1)).
For any support set also cap X_v by the smallest supported private clique size. These are safe upper bounds in INTEGER vertices, including zero misses.

For any missing pair inside the enlarged row G_i=C_i union owners, the union J of its endpoints' other supports is nonempty. If a simultaneous independent transversal of their common missed lists in the alternate cliques existed, the pair plus these representatives and untouched pivots would be independent of size h+1. For |J|=1 the common missed list must be empty. For |J|=2, choose initial thresholds P_j=ceil(sqrt(R+(b_j-1)^2)); their pairwise product is >=K_ij by Cauchy-Schwarz, so one common list has size <=its P_j. For |J|>=3, increase each P_j on J to at least floor(sqrt(L(J))). This is enough by the transversal argument. The checker enumerates every possible union J for every common owner label, including a private endpoint (empty alternate set), without presupposing which pairs are missing.

Route each missing pair exactly once to an alternate j with common missed list <=P_j. Then the sum of its endpoints' G-contacts into C_j is at least r-b_j-P_j.

## 3. Exact owner caps and incoming-pair caps

Let o_i be the actual number of owners, m_i the actual unordered missing pairs in G_i, S_i=m_i-R*(o_i-b_i)>=0 by quota. Sum S_i=sum m_i-R.

The simple cap U_i on o_i is obtained by testing all integer o in [0,a_i]: an owned set of o has private misses <=sum of the largest o values of X_v over candidates supporting i, and at most binom(o,2) internal missing pairs. Hence only counts satisfying
    R*(o-b_i)<=sum_top_o X_v+binom(o,2)
can occur. Take the largest admissible count. No monotonicity of the feasible count set is assumed.

For the enhanced cap, group candidates by their EXACT support set T, of size q. Their missing graph is K_(q+1)-free, because an independent q+1-set in G supported on q labels would contradict pivot exchange. Among k selected from this group, at least binom(k,2)-ex(k,K_(q+1)) pairs are G-edges by Turan's theorem. The increment of this minimum when k is increased to k+1 is floor(k/q). Since all candidates in the group have the same safe bound X_T, their maximum private misses minus forced within-group G-edges is the sum of the first k marginal values X_T-floor(l/q), l=0,...,k-1. Thus the sum of the largest o marginal values across all groups is a safe upper bound on this contribution for ANY owned set. Add binom(o,2) and apply the same quota test to sharpen U_i.

Fix a receiver j and sender i!=j. Let c_ij be the number of missing pairs routed from i to j. Each such pair has at least one owned nonprivate endpoint whose support contains j. Put X_ij=max X_v over candidates with i,j in S_v and beta_ij=U_i+X_ij. Ignore empty groups or U_i=0. For every endpoint, its incidence in this routed class is <=beta_ij: an endpoint with j alternate has at most X_v private misses plus U_i-1 other owners, and an endpoint without j alternate has partners among the eligible owned vertices only. Let q be the actual number of eligible owners, so q<=n_ij=min(a_ij,U_i).
    c_ij<=beta_ij*q<=beta_ij*n_ij.
This yields the simple capacity z_ij=c_ij/beta_ij<=n_ij.

For a sharper cap count each missing pair touching the q eligible owners ONCE:
    c_ij<=q*X_ij+q*(U_i-q)+binom(q,2)
          =q*beta_ij-q*(q+1)/2.
This expression is nondecreasing for integers 0<=q<=U_i. If every candidate with i,j supported is an exact double, the last binomial can be replaced by floor(q*q/4) using Mantel:
    c_ij<=q*beta_ij-q*q+floor(q*q/4).
This expression need NOT be monotone, so take its exact maximum over every q=0,...,n_ij. Denote the resulting count upper bound by C_ij, and let cap_ij=C_ij/beta_ij. The simple certificate uses cap_ij=n_ij instead.

In either case, independently of support sizes,
    sum_(i!=j) z_ij<=a_j.
Indeed z_ij<=q, and actual eligible owner sets from different senders are disjoint: every vertex has exactly one owner even if it is eligible at several labels. This justifies truncating the total capacity by a_j without assuming every vertex has only two supports.

## 4. Simultaneous sampling, the key finite prefix certificate

Write Z_j=sum z_ij. Independently include each exterior endpoint x from sender row i with probability xi times its number of routed pairs incident at x divided by beta_ij, for 0<=xi<=1. All probabilities lie in [0,1] by section 3; distinct sender rows are disjoint. The expected number of selected vertices is 2*xi*Z_j. The expected total contacts into C_j are >=xi*(r-b_j-P_j)*Z_j. Independence gives expected internal unordered pairs <=(2*xi*Z_j)^2/2.

For any selected exterior set W the hereditary quota applied to G_j union W gives
    S_j>=e_G(W,C_j)-(1-b_j+o_j)*|W|-binom(|W|,2).
Taking expectations and using o_j<=U_j gives
    S_j>=xi*T_j*Z_j-2*xi^2*Z_j^2,
    T_j=R-1+b_j-P_j-2*U_j.
For T_j>=0 optimize xi:
    S_j>=F_j(Z_j),
    F_j(Z)=(T_j*T_j-max(0,T_j-4*Z)^2)/8.
This is the capped concave quadratic reserve from V62, in integer-pair units. It is the SAME sampled reserve for all sender groups, not a sum of separately optimized reserves.

We must prove sum beta_ij*z_ij<=F_j(sum z_ij) throughout
    0<=z_ij<=cap_ij, sum z_ij<=a_j.
For the simple version we may omit the last constraint.

Sort the beta_ij in descending order. For fixed Z, the largest possible linear cost is obtained by filling the capacities greedily in that order, stopping when total Z is reached. Proof: if some higher-beta group has unused capacity while a lower-beta group has positive allocation, move the smaller of those quantities from the latter to the former; the objective cannot decrease. Equivalently, on the segment with marginal beta=lambda,
    sum beta_i*z_i <= lambda*Z + sum max(0,beta_i-lambda)*cap_i,
and equality is attained by the greedy allocation. This is an exact fractional-knapsack envelope. On each segment F_j minus the greedy linear cost is concave, hence it suffices to check its two endpoints. The zero endpoint is equality. For each nonzero prefix (including a possible partial last group at a_j), check exactly
    8*cost<=T_j*T_j-max(0,T_j-4*Z)^2.
There are at most h-1 prefix checks per receiver, not exponentially many subset corners. All comparisons use integers or exact fractions.

If every receiver passes, S_j>=sum_i c_ij for every j. Summing gives sum m_j-R=sum S_j>=sum c_ij=sum m_j, contradiction. Thus the certificate eliminates ANY actual core with the specified support multiset and deficits, independent of all unknown private misses, owner choices and routed-pair choices. The graph-to-sampling argument is written; Lean proves the finite affine bound, concavity and segment implication.

## 5. Uniform dispersion exclusions for arbitrary ranks

If all supports have size <=q (q>=3) and all actual incidences a_i<=c*R, then also b_i<=c*R. Set e0=1/997 and K=c*c+e0. For every j-element label set, the normalized pair quota is <=K, and each row sum is <=min((j-1)*K,c+(j-1)*e0), since sum b_i<=R. Thus safe normalized thresholds are X,P with
    X^2>=min(binomial(q,2)*K,4*min((q-1)*K,c+(q-1)*e0)),
    P^2>=min(binomial(2*q-2,2)*K,4*min((2*q-3)*K,c+(2*q-3)*e0)).
The first bounds every assigned miss, the second every routed common missed list (using the same uniform P at all recipients). The expressions are nondecreasing in the number of labels, so they also cover smaller supports and alternate unions.

Use U_i<=c*R, beta_ij<= (c+X)*R, Z_j<=a_j<=c*R. The xi=1 sampling inequality alone pays each receiver provided
    5*c+X+P+e0<=1.
Indeed T_j/R>=1-e0-P-2*c and T_j*Z_j-2*Z_j^2 >= (c+X)*R*Z_j. This avoids every assumption about h. The exact rational root bounds are rounded upward to multiples of 1e-6 and checked; selected families:
    q      c         X         P
    3     .106     .191617   .270988
    4     .085     .222190   .351313
    10    .044     .325276   .447049
    20    .026     .357218   .498492
    40    .006     .402599   .565699
These imply that a hypothetical core of any rank with max support size <=q must have some a_i>c*R. The full exact table for q=3,...,40 is computed by receiver.py. These are sufficient exclusion families, not a proof a_i is below the corresponding cap.

For q=2 use the sharper shifted product: X_v<=c*R+1. Set P_j=b_j+R/30; the product condition follows from R>=997>900 and the original pair quota. If all a_i<=4*R/25, then T_j>=R-1-R/30-8*R/25, Z_j<=4*R/25, beta_ij<=8*R/25+1. Since R/150>=2, the xi=1 inequality pays all receivers. Hence any two-support core must have max a_i>4*R/25, uniformly for r>=998, irrespective of rank.

## 6. Reproduced diagnostics and the remaining mathematical gap

The V81 rank-40 profile with b=(180,95,90,three 18s,34 17s), D=E=998 and its cyclic support multigraph is eliminated: the simple checker verifies 1396 nonzero prefixes, minimum integer scaled margin 19096. The enhanced checker also passes all 1396, minimum scaled rational margin 1031808576/55225. This holds regardless of unknown graph edge costs.

The checker also passes an illustrative support hypergraph of r=998,h=30,D=300,E=500 (200 triples and 100 doubles) with b=(29 copies of 10,9). This is a demonstration of the arbitrary-support certificate, not a new graph realization.

A different support-count diagnostic fails V82: r=998,h=40,D=E=998, b=(250,200,100,three 13s,34 12s), top-three sum 550. Give each label outgoing b_i units (one extra at first); the first two units go to its cyclic successor, ordinary units cycle through other labels, and half of each top-three label's units go to the other two top labels. Hence for any proper nonempty subset at least two outgoing units are lost and D_J<=B_J-1. All 780 rank-two blocks have positive slack. The V78 and V81 budgets pass (maximum V78 left-minus-right -2490021040; total positive V81 corrections zero; reserve 804252). But the enhanced V82 receiver test fails at the three largest labels; its minimum scaled margin is -516767. The diagnostic is NOT claimed to satisfy every previous structural or cost inequality, or to be a graph. It proves only that these specific support-count and sufficient payment tests do not supply a universal contradiction.

Consequently V79 coverage is enlarged by explicit incidence conditions, but no exhaustive proof eliminates the profiles failing V82 (including possible concentrated high-rank cores and arbitrary high support sizes). We do not have a proof that every actual support multiset passes the certificate, or another universal exclusion. The remaining V80 obligation is unchanged logically. No unconditional cutoff 998, integrated original-colouring Lean theorem, independent Comparator certificate, or justified record announcement.

## 7. Verification scope

IncidencePayment.lean checks the abstract finite envelope and its concavity, touching-pair bound, integer scaling, uniform payment implication and selected rational families. receiver.py is an exact arithmetic replay, not an exhaustive graph feasibility solver. The finite graph routing, sampling, Turan group owner cap and all support-profile coverage are not a complete Lean original-statement proof. The corrected V82 run [49905794739](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49905794739) at 70c69a49a10dc34710c05fde3a9a4b0bb79b7d5f passed all 179 combined declarations (ten new V82), with only propext, Classical.choice and Quot.sound, and replayed the exact Python certificates. The initial runs failed on a strict unused-argument warning and default rational decide reduction; these were corrected by naming the unused argument and using decide +kernel. V82B adds one more scalar declaration; check its own workflow before claiming the 180-declaration audit passed.

## 8. V82B — a linear lower budget for every support size

The earlier V81e gave only a square-root lower bound for arbitrary supports. The incidence argument improves it to
    D > (499/10000)*(r-1)
uniformly for r>=998, with no restriction on the maximum support size or rank.

Suppose d=D/R<=c=499/10000, and write t=h/R<=d because B=D-1>=h. For any label subset J, each normalized cross-quota row sum is at most
    (B/R)^2/4+(h-1)/R <= c*c/4+t.
Indeed the deficit product row sum is at most (b_i/R)*(B/R-b_i/R), bounded by the square of the total normalized deficit divided by four. Thus the independent-transversal recurrence of section 2 gives the safe COMMON normalized thresholds
    X=P=sqrt(c*c+4*t)
for every supported missed-list collection, and every common alternate missed-list collection. This is valid for unrestricted support size, as both collections involve at most h labels.

Put L=8991/20000=.44955. Exact arithmetic gives L*L>=c*c+4*c, so X<=L. If o_i is normalized owner count, the quota and the upper cost X*o_i+o_i*o_i/2 imply
    o_i*(1-X-o_i/2)<=b_i/R.
Since o_i<=d<=c, and b_i<=D-h (all other deficits at least one), this implies
    o_i*(1-L-c/2)<=c-t.
Let U=max_i o_i, then the same bound holds for U.

We have 3*L<=4*(1-L-c/2), and
    2*L*(L-X) >= (L-X)*(L+X)
                  >=4*(c-t)
                  >=4*(1-L-c/2)*U
                  >=3*L*U.
Divide by L>0: 3*U+2*X<=2*L.

For any receiver, choose all sampling denominators beta_ij at most (U+X)*R (and at least the corresponding incidence bounds). Because every nonprivate vertex has exactly one owner, Z_j/R<=a_j/R<=d<=c. The contact coefficient obeys T_j/R>=1-e-P-2U. The xi=1 sampling inequality therefore pays every receiver if
    3*U+X+P+2*c+e<=1.
But X=P, e<=1/997, and
    3*U+2*X+2*c+e <= 2*L+2*c+1/997 < 1.
Contradiction by summing the reserves. The analytic inequality is the Lean theorem linearLowBudget; the preceding graph bounds and sampling are written derivations. At r=998, the conclusion is D>=50. This improves the arbitrary-support lower bound D>=24 from V81. The higher-support branch with D>=50 is not thereby excluded.

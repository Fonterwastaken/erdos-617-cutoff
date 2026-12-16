# V83 — deletion credit and shared receiver capacity

Status: partial mathematical progress, NOT a global cutoff 998. Builds on V65–V66 weighted support exchange, V77 weighted minimality and degree normalization, V81 and V82 receiver sampling. No novelty or priority claim. Do not infer proof completion from successful arithmetic or individual Lean declarations.

## 1. Deleting a low-degree member of ANY maximum independent set

Use the weighted minimal-core class: the induced graph of the selected original colour has order hr+1, alpha=h, no r-clique, all inherited original colour independence bounds and quotas, and admits maximum independent pivots of weighted excess E<=r. The rank is minimum among such induced cores. The original chosen pivots minimize their total degree within the graph. Every maximum independent set T (not necessarily minimizing) has a nonempty support at every vertex; its weighted excess is
    E(T)=sum_x (|supp_T(x)|-1)=sum_(p in T) deg(p)-(hr+1-h).
This is an actual support incidence identity (V77.supportMass).

Let v in T have degree d<r. Delete its closed neighbourhood and retain T minus {v}. The residual R has order hr-d >= (h-1)r+1 and independence at most h-1, exactly h-1 because the retained pivots are independent. Every residual vertex has a nonempty support among them; all such supports are unchanged (no residual vertex is adjacent to v or equals v). Thus the support excess in the residual equals E(T) minus the sum of the excess of the removed vertices. In particular if a set Z of deleted vertices each has at least two T-supports, the residual excess is <=E(T)-|Z|. Trim to order (h-1)r+1 retaining the h-1 pivots: this does not increase weighted excess. The original colouring, quota and no-full-clique conditions are inherited by the induced subset. For h>=2 this is a smaller candidate core if E(T)-|Z|<=r, contrary to minimality. At rank zero the residual independent bound zero on at least one vertex is already impossible.

Consequently
    E(T)>r+|Z|                                       (83.1)
for every such T,v,Z. A sharper exact count takes the total excess on the deleted neighbourhood, or equivalently the total common-neighbour count between v and the other pivots:
    E(residual,T minus {v})
        = E(T)-sum_(p in T minus {v}) |N(v) intersect N(p)|.
This follows by subtracting the removed support incidences. In particular a deleted vertex with three or more supports can pay more than one unit; the simpler Z bound suffices below.

The Lean weightedDeletion theorem constructs the exactly sized residual with the retained labels, rank bound, nonempty support and weighted-excess cap from an explicit loss set Z. The theorem does not impose E(T)<=r before deletion. This is important: a pivot exchange can increase excess, yet the subsequent deletion can still reduce it sufficiently.

## 2. A new strengthened degree-exchange inequality

Let v be an exact double on labels i,j in the original normalized core with E<=r. Let y in C_j be nonadjacent to v. Then T=(P minus {p_i,p_j}) union {v,y} is a maximum independent set by the support-tight exchange. Its excess is
    E(T)=E+deg(v)+deg(y)-w_i-w_j,
where w_i=deg(p_i).

If deg(v)<r, take Z=N(v) intersect C_j. Every z in Z is distinct from y and adjacent to y because C_j is a clique. Thus z has at least two new supports v,y, and is deleted along with v. Applying (83.1) gives
    deg(v)+deg(y) >= w_i+w_j+(r-E)+1+|N(v) intersect C_j|.    (83.2)
The +1 is from strict integer inequality. The analogous inequality holds on C_i. This genuinely strengthens the ordinary V77 double/private exchange, which used only minimum degree sum and had no deletion credit.

Write n_i=|C_i|, x_i=|C_i minus N(v)|, d=deg(v)<r, and S_i=sum_(x in C_i)(deg(x)-w_i). The private surplus is nonnegative by original pivot minimization. Summing (83.2) over the missed lists yields
    S_i >= x_i*(w_j-d+r-E+1+n_i-x_i),
    S_j >= x_j*(w_i-d+r-E+1+n_j-x_j).                 (83.3)
This also holds for empty missed lists (both sides zero for that row). Since v supports both pivots, n_i-x_i>=1 and n_j-x_j>=1, and w_i,w_j>=r by minimality. If t=r-d>0, L=r-b_i-b_j, then x_i+x_j>=L+t from the contact count. Hence
    S_i+S_j >= (t+r-E+2)*(L+t).                      (83.4)
These are necessary constraints on actual low-degree doubles. Unlike the older degree exchange, they exploit the lost incidence budget after a deletion. We have not proved they exclude every remaining concentrated core, or integrated the swap and all sums into the kernel. For higher-support vertices one would need a tight replacement containing the vertex, which is not guaranteed by support count alone.

## 3. Shared receiver occupancy — stronger than V82

Use V82's minimum-miss assignment, routed pairs and sender-specific denominators beta_ij. Let o_j be the actual number of owners at receiver j, a_j the total number of nonprivate vertices whose support contains j, q_ij the number of eligible owners in sender i that also support j. For every j, the eligible owner sets from senders i!=j are disjoint, and their union is disjoint from the o_j owners at j. Thus
    sum_(i!=j) q_ij + o_j <= a_j.
V82 bounds each scaled incoming pair mass z_ij=c_ij/beta_ij by q_ij. Therefore the ACTUAL strengthened capacity is
    Z_j+o_j<=a_j, Z_j=sum_(i!=j) z_ij.                (83.5)
This holds for arbitrary support sizes and arbitrary minimum-miss tie choices. It is not the weaker independent pair of bounds Z_j<=a_j and o_j<=U_j.

Set T0_j=R-1+b_j-P_j, R=r-1, with P_j the safe common-missed-list threshold of V82. The sampling proof gives, at xi=1,
    S_j >= (T0_j-2*o_j)*Z_j-2*Z_j^2
        >= (T0_j-2*a_j)*Z_j,
using (83.5) and Z_j>=0. Let beta_j=max_i beta_ij over nonempty sender classes. Then every receiver pays all its incoming pairs if
    beta_j+2*a_j+P_j <= R-1+b_j.                    (83.6)
Summing the receiver inequalities contradicts sum S_j=sum m_j-R. The exact finite shared capacity count and scalar payment are in Lean occupancyCount and occupancyPay. The graph routing and probabilistic sampling are the written V82 arguments.

### Owner-sensitive exact prefix certificate

If (83.6) does not hold, use the sharper full concave reserve
    F_o(Z)=((T0_j-2*o)^2-max(0,T0_j-2*o-4*Z)^2)/8
when T0_j-2*o>=0. For every integer o from 0 to U_j test the V82 fractional-knapsack envelope with the same sender-group upper bounds, truncated at a_j-o instead of a_j. Each possible actual owner count is covered. Concavity on each affine prefix segment proves the reserve dominates the incoming cost if every prefix comparison passes. If a_j-o=0, incoming mass is zero and S_j>=0 suffices. For T0_j-2*o<0 with possible positive incoming mass the checker conservatively records a failure.

The companion occupancy.py uses exact fractions; it does not search for or assert a graph realization. This checker strictly improves the earlier use of the largest U_j simultaneously with the full a_j, though failure is still only failure of a sufficient proof criterion.

The V81 dispersed profile (180,95,90,three 18s,34 17s), rank 40, cyclic support graph, passes all 26,616 owner-sensitive prefixes. The V82 concentrated residual (250,200,100,three 13s,34 12s), rank 40, heavy support graph, has 18,774 tested prefixes. The previous three unpaid receiver labels become two (0 and 1); label 2 passes all possible owner counts. The worst exact margin for label 2 is 45456. Labels 0 and 1 have 224 and 167 owner counts respectively with a failed test, with worst exact margins -72345976/497 and -20321498/141. These are certificate failures, NOT graphs or counterexamples. A passing test at a single receiver does not exclude the whole support profile. Exact Python replay in GitHub Actions run 49909609994 produced these results; its Lean compilation had separate errors, later corrected.

## 4. Stronger uniform exclusions across every rank

Suppose all support sizes are at most q>=3, all a_i<=c*R, and X,P are the common V82 normalized upper thresholds for assigned miss and common missed list. Then b_i<=c*R, U_i<=c*R, beta_ij<=R*(c+X). Apply (83.6): it suffices that
    3*c+X+P+1/997 <= 1,                              (83.7)
in place of V82's 5*c+X+P+1/997<=1. Root bounds from V82:
    K=c^2+1/997,
    X^2>=min(binomial(q,2)*K,4*min((q-1)*K,c+(q-1)/997)),
    P^2>=min(binomial(2*q-2,2)*K,4*min((2*q-3)*K,c+(2*q-3)/997)).
The checker rounds roots upward to multiples of 1e-6 and verifies them exactly. Selected sufficient exclusions:
    q      c         X         P        necessary max a_i at r=998
    3     .137     .243549   .344431              >=137
    4     .103     .263955   .417349              >=103
    5     .082     .277975   .465142               >=82
   10     .050     .355118   .488063               >=50
   20     .030     .380301   .518118               >=30
   40     .007     .405110   .569227                >=7
These use no rank restriction. They are necessary concentration in incidences, not deficit concentration.

For q=2 use the sharper integer pair estimate X<=c+1/R and asymmetric receiver threshold P_j=b_j+R/30 (in vertex units). This threshold is safe since
    (b_i+R/30)*(b_j+R/30) >= R+(b_i-1)*(b_j-1)
for R>=997 (R^2/900>=R). Then T0_j>=R-1-R/30 and beta_ij<=2*c*R+1. The condition (83.6) follows if 4*c+1/30+2/R<=1. At c=241/1000 this is strict for all R>=997. Consequently every actual two-support core satisfies
    max_i a_i > .241*(r-1)
and hence D>.241*(r-1), since a_i<=D. At r=998, max a_i>=241 and D>=241, compared with V82's incidence requirement >=160. This is not a claim of improvement over EVERY earlier written two-support-only budget lemma (e.g. V49's distinct routing argument). The new result applies directly to the shared-capacity certificate and provides a useful necessary condition without restricting h.

## 5. Formalization and remaining terminal gate

V82's first 179 audited declarations passed in run 49905794739. V82B's extra rational linearLowBudget proof previously failed; explicit ordered algebra and correct addition order were committed in V82 and this branch. Check the latest CI before treating the 180-declaration audit as passed. V83 adds nine declarations; initial compilation verified seven but found errors in the weighted residual and occupancy-count proof. The crucial corrected syntax explicitly sums (support cardinality minus 1) per vertex; the initial unparenthesized term was parsed as subtracting 1 after the entire sum. The corrected graph declaration and occupancy count require successful CI, not a claim based on the previous failed run.

No proof establishes that every actual weighted core violates V78/V81, passes V82/V83, or violates the new deletion inequalities. Higher supports, lower/mid budgets and concentrated high-rank cores remain open. The 998 theorem cannot yet be derived unconditionally. See ROADMAP.md for prioritized acceptance gates. No Comparator on the original unconditional theorem or record announcement is justified.

## 6. V83C — new uniform degree budget and extra rank-22 band

Let T be the sum of degree deficits t_v=(r-deg(v))_+ over exact doubles, and S=sum S_i the total private degree surplus. Suppose 5E<=4r. For a low-degree exact double v, (83.4) gives
    S_i+S_j >= (t_v+delta)*(L+t_v),
    delta=r-E+2, L=r-b_i-b_j>=r-D+1>=r-E.
Put g=r-E>=0. Both factors are >=t_v+g. Since (t_v-g)^2>=0,
    S_i+S_j >= (t_v+g)^2 >= 4*g*t_v >= D*t_v,
where 4g>=E>=D by 5E<=4r. Sum over all low-degree exact doubles. Each S_i is counted at most D times, so D*S>=D*T and S>=T. Thus the private surplus pays the entire aggregate low-degree deficit of the exact doubles; no negative remainder from the completion-of-square estimate in V77C is needed here.

For high-support vertices the V77 lower degree bound is unchanged. Let P_H be the sum of their supported private deficits, C=ceil(r*(h-1)/(r-h+1)), F=E-D. Then P_H<=D*F and the total nonprivate degree is >=D*r-T-P_H-C*F. Adding private surplus S>=T, the private baseline degree sum and global quota gives
    C0+Q-P+(r-D-C)*F<=0,
    C0=r*D+D+2*r-1-r*h*(h-1)-2*h.
Moreover 4*b_i*(a_i-b_i)<=a_i^2<=D*a_i for each i (complete the square, then use 0<=a_i<=D). Summing yields 4*(P-Q)<=D*(2D+F), because sum a_i=2D+F. Combining:
    4*C0-2*D^2+(4*r-5*D-4*C)*F<=0.                 (83.8)

**Uniform extra exclusion:** no weighted normalized core exists with
    r>=998, h<=22, .728*r<=D<=E<=.8*r.
Indeed C<=22 for h<=22 and r>=998. Since D<=r and 1000D>=728r,
    1000000*(2rD-D^2)-926016*r^2
       =(1000D-728r)*(1272r-1000D)>=0.
Using h(h-1)<=462, r>=998 and D>=0 gives 4C0-2D^2>0 (the quadratic coefficient 1.852032*r^2 already exceeds 1848*r at r>=998). If 100D<=78r, the coefficient of F in (83.8) is >=.1r-88>0, contradiction.

Otherwise D>.78r and F<=.8r-D<.02r. The stronger quadratic lower bound
    10000*(2rD-D^2)>=9516*r^2
follows from the analogous factorization at .78r. Thus 4C0-2D^2 is at least 1.9032*r^2-1848*r+4D+8r-4-8h, which is >1.76r for r>=998 and h<=22. The coefficient of F is >=-88 (since 5D<=4r and C<=22), so its contribution is >=-88F>=-1.76r. Again contradiction. No floating-point approximation is used (all decimal thresholds are exact rational numbers).

At r=998 this removes the rank-22 budget interval 727<=D<=798 when E<=798, including every exact-double core in that interval. Higher E>D in this interval is covered only if E<=798. This is a new range beyond V79's .66-.70 interval, not a proof of all rank-22 cases. The graph-to-budget summation is written and the three scalar declarations in DegreeBand.lean require their own CI check.

## 7. Confirmed kernel audit and final roadmap

Corrected CI [49910462445](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49910462445) at ba058299604ce19fe6a4e7a9822c4d536eb48ec1 passed all 189 declarations including V82.linearLowBudget and the actual V83.weightedDeletion / occupancyCount. It also reproduced the exact owner-sensitive prefix checks. The final prior failure was solely a strict unused-variable warning after all proof bodies had checked without sorryAx; the warning was corrected. The V83C extension was committed separately; its successful verification must be checked before counting 192 declarations. The universal mathematical contradiction and integrated original-statement Lean theorem remain absent. The gated roadmap in ROADMAP.md describes the remaining work, not a guaranteed number of iterations.

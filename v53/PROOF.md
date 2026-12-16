# V53 — asymmetric concentration and adaptive two-list selector at 998

**Status: partial mathematical results, not a global cutoff.** This note uses the original balanced-colouring two-support frame, the hereditary foreign-colour quota, and the written V41–V50 graph lemmas. Sources: Tilley (DOI 10.5281/zenodo.25251931), Sneiderman cutoff 1760 (catalogue PR #921), especially their private-clique/routing framework; V44 Hall-compression and V49 receiver rebate. No priority claim. Full graph formalization remains outstanding.

## V53B.1 — sharper minimum miss and the exact rounding rebate

Let r>=998, e=1/(r-1)<=E=1/997. Use the normalization of V49. For a double with two positive deficits d_i<=a, d_j<=b, the shifted estimate is
 (x_i-e)(x_j-e)<=(d_i-e)(d_j-e)+e².
Write t=min(a,b,E), and choose
 X(a,b)=max(sqrt(a*b), t+sqrt((a-t)(b-t)+t²)).
All square roots in the checker are rounded upwards. We have X>=t and
 (X-e)²-(a-e)(b-e)-e²
   =X²-ab+(a+b-2X)e-e²>=0
on [0,t] by concavity and the two endpoint checks. Thus min(x_i,x_j)<=X(a,b). For full supports the previous complete-attachment argument gives zero assigned miss; the bound therefore also holds if a or b is zero. This removes the old unconditional additive E error.

For a fixed receiver deficit d and an active sender class of total deficit <=L, let v=e*n where n is the number of active positive-deficit senders. (A full row owns no doubles.) If d=0 the minimum assigned miss is zero; otherwise e<=d. By Cauchy-Schwarz the exact shifted estimate gives
 e sum_i X_ij <= e*v+sqrt(e*(d-e)*v*(L-v)+e²*v²).
Here X_ij denotes the maximum actual assigned miss among doubles at i with alternate j; v<=L. Set A=E*d and u=v/L in [0,1] if L>0. The normalized bound is
 E*u+sqrt(A*u*(1-u)+E²*u²).
It is at most R(d), where for any S>=sqrt(A):
 - if S<=2E, take R=2E;
 - otherwise take R=S²/(2*(S-E)).
Indeed for the first case subtract the square of the root term from (2E-Eu)²; the result is (1-u)(4E²-S²*u)>=0 after replacing A by S². In the second case R>=2E, and the analogous difference is
 R²-(2RE+S²)u+S²u²=(S*u-R)²>=0.
The L=0 case is trivial. Therefore e sum_i X_ij<=L R(d). This improves the old separate rounding envelope E+sqrt(E²+dE/4).

## V53B.2 — asymmetric destination thresholds and independent sender weights

Let d1>=d2>=d3>=... be the normalized private deficits in the two-support frame. Assume sum_i d_i<=C0 and hence total owned mass<=C0+E. Fix 0<kappa<=1. Use
 P_1=kappa*sqrt(d1*d2+E),
 P_j=sqrt(d1*d_j+E)/kappa for j!=1.
For every two distinct destinations i,j, P_i*P_j>=d_i*d_j+E: if i=1 then d2>=d_j, and otherwise d1>=max(d_i,d_j) and kappa<=1. The V49 pair routing therefore works with these thresholds. The both-full-destination exception is handled as in V49: such pairs are not missing, by full-clique absorption. Unique destinations still have empty common missed lists.

Use the V50 individual classes for sender 1, sender 2, and all other senders. In each class bound the assigned miss by X(a,b), and the owned mass by six iterations of
 U <- min(U, a/(1-X-U/2))
starting at C0+E, with positive denominators and upward rational rounding. The class cost coefficient is c=(X+U/2)/(1-X-U/2). At receiver j with deficit d, take
 x=min(X(a,b), X(a,d)), theta=U/(1-d-E-P_j)+x/(1-d).
The V50 contact bound gives each individual sender an incoming mass upper bound
 C_i=min(c*a,theta*(max(d,c*(1-d))*a+E*(1+U+E))).
For the rest class with total deficit <=L (excluding receiver), replace it by
 C_i=min(c*L,theta*max(d,c*(1-d))*L+
 (1+U+E)*L*(E/(1-d-E-P_j)+R(d)/(1-d))).
This uses the sharpened rounding sum of section 1. The actual incoming mass from each class is c_i<=C_i. Its endpoint incidence is <=beta_i=U+x: if an endpoint is a double with alternate j, its assigned miss is <=x; otherwise every routed pair incident with it has an owned double endpoint with alternate j.

For a fixed receiver let z_i=c_i/beta_i. Distinct sender classes are disjoint, so independently sampling endpoints with probability xi times incidence mass divided by their own beta_i is legitimate. In particular with z=sum z_i and tau=(1+d-E-P_j)/2-Uown, the same subset quota proves
 s_j >= 2*xi*tau*z-2*xi²*z², 0<=xi<=1.
For tau>0 optimize xi to obtain F_tau(z)=2*tau*y-2*y², y=min(z,tau/2). This function is concave in z>=0, and increasing in tau. To show s_j>=sum c_i it suffices to check
 F_tau(sum_{i in J} C_i/beta_i) >= sum_{i in J} C_i
for every subset J of the (at most three) exterior sender classes: the concave function F_tau(sum z_i)-sum beta_i*z_i is nonnegative on every vertex of the box 0<=z_i<=C_i/beta_i, hence throughout. For an empty or zero-mass vertex the inequality is equality. This avoids charging all classes at the worst beta. All interval comparisons use a lower tau and upper C_i,beta_i; those upper beta_i are used as the actual sampling denominators throughout the interval, not substituted into z_i after the sampling step.

The adaptive rational cover starts with d1 in [0,seed], d2 in [0,seed/2], d3 in [0,seed/3], and receiver d in [0,seed/3] for a rest receiver. It retains d1>=d2>=d3>=d>=0 and d1+d2+d3<=seed. All upper parameters use upper endpoints, total rest deficit excludes the lower endpoints of the first two and (when applicable) the receiver. The asymmetric P uses an upward root at the upper endpoints with the specified kappa. The rebate uses upper receiver endpoint. Positivity and every nonzero box-vertex comparison are checked exactly in fractions.

Certified instances:
 - C0=1, seed=.2975, kappa=.6: 808+1384+70=2262 leaves. Hence d1+d2+d3>.2975 when D<=r.
 - C0=1.275, seed=.275, kappa=.6: 613+88+52=753 leaves. Hence d1+d2+d3>.275 when sum deficits<=1.275.
The acceptance is arithmetic; the proof above is written, not a full kernel-checked graph theorem. Attempts at .30 with fixed kappa=.55 and .65 fail the envelope; this is not a mathematical impossibility result.

Using the all-colour argument from V50B.2, take b=floor(.275(r-1))-1. For a foreign full-component anchor, f>=r+b-D, including when D-1>1.275(r-1) by the trivial f>=0. Combining the V49B minimum double budget .315 with the critical-component reduction gives
 (g-1)*(r+b-2-d0)>=(b-2)*(r-1)-1, d0=floor(.315(r-1))+1.
At r=998, b=273,d0=315, so 954(g-1)>=270186, hence g>=285 and at least 270755 full components. The colour count is conditional on the inherited graph arguments; it still does not force any one colour to have 706 full components.

## V53A/C — adaptive genuine-graph selector and two-list costs

Work in the original residual two-support frame with D<=r, h pivots and alpha<=h. Choose any heavy label set I. Assign all doubles to a minimum-miss supported row. The light-owned rows B_j have private clique C_j of size r-b_j, owned count o_j<=b_j, internal missing-pair count m_j, and t_j=b_j-o_j. Assume every light row has o_j<=b_j. Let Y be the complement of the enlarged light rows. Every point in Y has a nonempty heavy support; partition Y by the connected components of the heavy-heavy support multigraph as in V44. Its total size is |I|r+1+sum t_j.

Delete at most t_j points of Y on behalf of each light j. In particular, if its demand count (points of Y supported by j) is <=t_j, delete every demand. This costs no extra budget. Write Y' for the remainder. For a heavy component A of rank K<=17, suppose an independent set of K+1 exists in Y'_A. An inclusion-minimal Hall-deficient family T of heavy supports has |T|<=K+1, support union of size |T|-1, and at most two singleton supports (V41/V44). Every represented light label comes from a singleton heavy support; thus at most two light labels are represented.

For a light row, use the actual list C_j\N(T). It suffices that each represented row has a nonempty list and for every pair of represented rows i,j the product of their list sizes exceeds E_G(C_i,C_j). This is a genuine two-list transversal condition, proved by counting all potential pairs. The chosen representatives and T, together with the untouched original pivots, give h+1 independent vertices in the original graph. Consequently if every such T admits this extension, alpha(G[Y'_A])<=K. Whenever |Y'_A|>Kr, the V47 local theorem gives a contradiction. No artificial edge is added.

This is an adaptive certificate: list bounds can be different for different rows, and only pairs that can actually be represented together in a heavy component need to be tested. For t_j=0 and |T|<=s, V44's exact quota gives the missed-list lower bound L_j=r-b_j-m_j-s(s+1)/2. For t_j=1, delete a vertex of maximum degree into B_j and use
 L_j=r-b_j-s/(s+1)*(m_j+r-1+s(s+1)/2).
The monotonicity in |T| follows from nonnegativity of m_j and the increasing terms. If there are multiple components, one may take s_j equal to the maximum relevant K+1 over components represented by j; for a particular component its own smaller s may be used. To check a pair, the exact cross bound is
 E_G(C_i,C_j)<=(b_i-1)(b_j-1)+r-1.
This permits asymmetric list products rather than the old requirement of a common square-root lower bound for every row.

### New uniform saturated-row families at rank 17

Let all light deficits be <=b0, b0>=2, and suppose each light row owns at most k mixed doubles (alternate heavy label). For light-light doubles the shifted integer bound gives minimum assigned miss <=b0: otherwise both misses are >=b0+1 and (x_i-1)(x_j-1)>=b0²>(b0-1)²+1. For a mixed double assigned to a light row use X=1+sqrt((b0-1)(r-2)+1). Thus a set of n owned doubles has missing pairs with the row and among themselves at most
 n*b0+k*max(0,X-b0)+binom(n,2).
If the bound for n=b0+1 is <r-1, every light row owns at most its own b_j: choose b_j+1 owned doubles and apply the quota on the resulting r+1 vertices. The same estimate for n=b0 bounds m_j of a saturated row. For s=18, let
 L=r-b0-[b0²+k*max(0,X-b0)+binom(b0,2)]-171.
The exact rational checks below show L>0 and L²>r-1+(b0-1)² uniformly for r>=998 for the pairs (b0,k):
 (22,0), (20,1), (19,2), (17,3), (15,4), (13,5).
Thus the selector works for each entire family if every light row is saturated or has demand count <=t_j, and every heavy component has rank <=17. Unlike V44, the saturated rows may have much larger deficits. The premise about mixed ownership is explicit and has not been proved for every counterexample.

### Asymmetric unsaturated rows

If all light deficits <=2 and no light row owns a mixed double, then o_j<=b_j and m_j<=2o_j+binom(o_j,2). For heavy components of rank <=11, s=12. A saturated row has list >=r-2-5-78=r-85. An unsaturated row of t=1 has m_j<=2 and list >=r-2-12/13*(r-1+2+78)=(r-974)/13 (the exact expression is (r-974)/13). Rows with demand count <=t_j can be deleted without list checks. If in each heavy component at most one remaining unsaturated light label can be represented, all relevant list products exceed r-1+1=r for r>=998: saturated-saturated uses (r-85)² and saturated-unsaturated uses (r-85)*(r-974)/13. Both are positive and satisfy the bound at 998 and thereafter by the positive derivatives. This excludes the stated rank-11 family. It does NOT allow two distinct unsaturated t=1 rows in the same deficient family, or a t>=2 row with more demands than its budget.

## V53D/V54/V55 — coverage and verification gate

For a precise residual count diagnostic at r=998, take 20 labels of deficits (180,95,90, sixteen 37s,40). Sum is 997, three largest sum is 365, and all deficits exceed .037*(r-1). Put at least one outgoing double from each label to every other label; distribute its remaining b_i-19 outgoing doubles to its cyclic successor. Add one extra double between two labels. This yields D=998. For any nonempty proper subset of labels, at least one outgoing double from each label in the subset is lost; in fact |I|(20-|I|)>=19 are lost. Thus every proper subset is strictly below deficit capacity, even with the extra double. There is no small tight or positive-excess subset from these counts; all labels form one heavy component of rank 20. The profile meets the new concentration and minimum-budget conditions but does not satisfy the V53 selector's rank bound or V46 heavy budgets. It is a support-count diagnostic ONLY, not a graph realization or counterexample. No claim is made that it satisfies every existing graph inequality.

The missing step is an exhaustive graph theorem eliminating such genuinely dense heavy cores (or a new universal selector). V54A's unconditional theorem is absent. V54B includes a small actual graph-theoretic two-list lemma in Lean, plus scalar checks, but not the complete graph proof. V54C independently replays the generated arithmetic certificates if its workflow completes; no Comparator check for a nonexistent uniform 998 theorem can be performed. V55: no new global cutoff claim is justified, so do not send one to Tao.

## V53D.2 — rank bridge: only the light-selector coverage remains in this route

The new seed gives a useful unconditional arithmetic bridge within the bounded-double frame. If D<=r, then sum d_i<=1. If at least 18 labels have d_i>.047, the three largest have sum>.2975 by V53B, and the next fifteen have sum>15*.047=.705. This totals >1.0025, contradiction. Thus there are at most 17 heavy labels when the light threshold is .047. More precisely, d_18 < (1-.2975)/15 = 281/6000, if there are at least 18 labels.

For an original balanced colouring with a full monochromatic r-clique P, the foreign-colour double counts sum to <=r(r-1)+1; for r>=3 at least one of the r-1 foreign colours therefore has D<=r (otherwise the sum is >=(r-1)(r+1)>r(r-1)+1). The corresponding frame has the required two-support property and hereditary quota. This conditional argument does not require the least-colour edge bound in the same graph. Existence of the initial full clique is inherited from the earlier literature; its precise cutoff must be verified before an unconditional statement at 998.

Consequently, a universal genuine-graph selector for the light threshold .047, with rank cap 17, would close this route using V47. At r=998 these light deficits are at most 46 in integer units; V53A's largest uniform saturated family only reaches 22 and has additional mixed-ownership and saturation premises. For larger r the allowed integer deficit grows, so a finite check just at r=998 would not suffice. The missing selector must prove capacity-controlled assignment and budgeted simultaneous extension for every light row and all residual configurations, rather than assuming them.

V54C partial: seed_kernel.py generates independent Lean scalar checks of all 3015 accepted leaves in six shards, including the two-endpoint shifted-miss witnesses, ownership chains, asymmetric routing thresholds, rounding rebate and every vertex of the resource box. Python checks the adaptive coverage; the coverage and graph deductions remain outside the kernel proof. These are not Comparator certificates of a global cutoff.

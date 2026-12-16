# V77 — minimum-degree pivots and weighted support normalization

Status: partial mathematical progress, NOT a global cutoff 998. Builds on the Tilley/Sneiderman frame (upstream reduction pinned in V70), V65 support exchange, V66–V72 induced minimality, V75 exact audit, and V76 replacement chains. This route deliberately changes the minimal-core class: do not assume earlier two-support-only lemmas survive a pivot change. No novelty or priority claim.

## 1. Weighted support excess is invariantly bounded

Fix r>=998. The earlier induced reduction supplies a graph with |V|=hr+1, 0<h<r, maximum independent pivot set of size h, no r-clique, all actual original foreign colours and their independence caps, and at most r doubles, with every support of size 1 or 2.

For ANY maximum independent pivot set, let s(v) be its support cardinality (including self for pivots), and
    E=sum_v (s(v)-1).
All s(v)>=1 since the set is maximum. By double counting support incidences,
    sum_i deg_G(p_i) = |V|-h+E.
Thus a minimum-degree-sum maximum independent set cannot increase E. In the original frame E is exactly the number of doubles and E<=r. After minimizing, some vertices may have three or more supports, so the double count alone is no longer the correct invariant.

One can choose minimum rank among all induced frames satisfying the above conditions with the weaker weighted cap E<=r and no restriction on individual support sizes. This class is nonempty by V71–72. After choosing such a graph, minimize the pivot degree sum within that same graph. The rank remains minimum and E<=r. Every deletion of V66 (closed neighborhood of a tight independent set, with untouched pivots retained, and optional trimming) still preserves the weighted cap, because surviving supports only shrink and remain nonempty by pivot exchange. The arbitrary r-set deletion in V75 also preserves this cap. In particular every pivot has degree >=r by singleton tight expansion. This justifies using induced minimality and minimum degree simultaneously, not combining incompatible hypotheses.

Write W for vertices with s(v)>=2, D=|W|, C_i for private cliques, n_i=|C_i|=r-b_i, b_i>=1, B=sum b_i. The cliques follow from V65 without any upper support-size premise. Then
    D=B+1<=E<=r.
For each i let a_i count members of W supported on i. Then sum a_i=D+E, and a_i>=b_i+1 by the pivot degree bound. Define Q=sum b_i^2, P=sum b_i*a_i. For any private vertex x in C_i, replacing p_i by x preserves the maximum independent set, so
    deg_G(x)>=deg_G(p_i)=r-b_i-1+a_i.
More generally, any independent support-tight set replaces its support pivots, so its total degree is at least their total degree. This yields a whole family of weighted exchange inequalities.

## 2. Bound the total degree of nonprivate vertices, including higher supports

Take v in W with s(v)=s>=2, support set U. Let M_v be the set of its missed vertices in the union of the private cliques indexed by U. If M_v contained s independent vertices of G, adding v and the pivots outside U would give an independent h+1-set. Thus alpha_G(M_v)<=q=s-1. In particular q<=h-1<r.

Put N=|M_v|. For N>0, the continuous Turan lower bound on each foreign colour's edge count gives N*(N-r)/(2*r), and the complement of G on M_v is K_(q+1)-free, with at most (q-1)*N^2/(2*q) edges. The foreign edges partition that complement in the original complete colouring restricted to the core. Summing and comparing yields
    N*(r-q)<=q*r*(r-1).
The same inequality is immediate for N=0. When q=1 we have the stronger N<=r-1 because there is no r-clique.

Let C=ceil(r*(h-1)/(r-h+1)); h>=2 (rank one would be a clique of r+1 vertices). For q>=1, C*(r-q)>=r*q. Consequently
    N<=q*r+C*(q-1).
Indeed multiply the right side by r-q>0 and subtract q*r*(r-1); the difference is (C*(r-q)-r*q)*(q-1)>=0.

The number of G-neighbours of v in its supported private cliques is at least
    r-sum_(i in supp(v)) b_i - C*(s-2) + 1_{s=2}.
For s=2 this uses N<=r-1; for larger s it uses the bound just proved. Let d2 be the number of vertices of support size exactly two. Sum over W to obtain
    sum_(v in W) deg_G(v)>=D*r-P-C*(E-D)+d2.
Since each higher support consumes at least one unit of E-D, d2>=2*D-E. No graph lemma restricted to two-supported vertices has been used for the high-support case.

## 3. Exact global degree budget

Sum the private-degree lower bounds from section 1:
    sum_(x private) deg_G(x)
    >= sum_i (r-b_i)*(r-b_i-1+a_i)
    = h*r*(r-1)-(2*r-1)*B+Q+r*(D+E)-P.

On all hr+1 vertices, each of the R=r-1 foreign colours has independence <=r. The exact integer Turan lower bound on each such colour is
    r*binom(h,2)+h
(the balanced union of r cliques, one of size h+1 and r-1 of size h). Thus the total G-degree is at most
    (hr+1)*hr - 2*(r-1)*(r*binom(h,2)+h)
    = h*r*(r-1)+r*h*(h-1)+2*h.
Combining with the two degree lower bounds and B=D-1 yields
    r*E+D+2*r-1+Q-2*P-C*(E-D)+d2 <= r*h*(h-1)+2*h.      (V77)

This is a global necessary constraint in the normalized weighted class. It uses actual foreign-colour caps on all of the core, not the least-colour degree bound on a different graph.

Let b1>=b2 be the two largest deficits. Because a1<=D and sum a_i=D+E, P<=b1*D+b2*E. Use d2>=2D-E and E>=D. Whenever r-2*b2-C-1>=0, V77 implies
    (r+2-2*(b1+b2))*D+2*r-1+Q <= r*h*(h-1)+2*h.          (V77b)
If D=E this implication needs no coefficient condition (substitute E=D directly). In particular when D=r, E=r and every nonprivate vertex has support two, so V77b is unconditional within that branch.

## 4. Exact concentration at 998 and the two dense diagnostics

For r=998, h=20, D=998 in the degree-normalized class, B=997. If T=b1+b2, the sum of squares is at least sqmin(T,2)+sqmin(997-T,18), where sqmin(a,n) is the square sum of the most evenly distributed n nonnegative integers of total a. This lower bound follows by transferring one unit from an entry at least two greater than another. Ignoring ordering can only weaken it.

Evaluate V77b with this lower bound for each T=0,...,997. The least T not excluded is 354. Then b3>=ceil((997-T)/18), so b1+b2+b3>=390 (the function T+ceil((997-T)/18) is nondecreasing). The corresponding necessary top-three bound is 438 for h=18 and D=998, 414 for h=19, 366 for h=21, and 341 for h=22. This is a finite integer calculation, not a proof of feasibility at its first surviving point. The bound 390 improves the older written seed 297 in this particular normalized branch, but does not reach the optimistic public gate threshold 435. The arithmetic rows at 998 also remain invalid independently of gate coverage.

For the V69/V75 dispersed profile (180,95,90,40, sixteen 37s), Q=73029, T=275. V77b would require
    524124 <= 379280,
a violation of 144844. Therefore NO minimum-degree normalized core with this deficit profile and D=998 exists. This does NOT exclude a core having this profile relative to other pivots.

More concretely, take the V69 support count diagnostic with its exact evenly distributed outgoing units. Regardless of actual graph edges consistent with that support multigraph, the total-degree upper bound is 20279400, the private-degree sum that would be needed if every private vertex had degree >=its pivot is 19853973, and the nonprivate-degree lower bound is 874833. Thus the sum of private pivot-degree minus actual-degree differences is at least 449406. There are 18963 private vertices. Some private vertex would therefore improve the pivot degree by at least ceil(449406/18963)=24. One actual swap reduces E to at most 974. The diagnostic is not known to be graph-realizable; this is a conditional deduction if it were, and the replacement need not preserve its original deficit profile or two-support property.

The other dense profile (362,36,36,36,fifteen 33s,32) has Q=152291, T=398 and satisfies V77b (357878<=379280). It survives this scalar test. No claim is made that it satisfies every existing graph constraint.

## 5. Preserve the rank cap and generalize replacement closures

V76's unit-unit exact-double star forest remains valid in the weighted class. Its proof uses only exact support-two vertices on the unit-unit edges, the shifted-product inequality for their two support rows, no full clique, and the two-label tight replacement. The existence of other high-support vertices does not affect that exchange.

Let l be the number of unit labels, k=h-l, t the number of vertices of support size >=3, F=E-D. Then t<=F, d2=D-t, and the total incidence of high-support vertices is I=2*t+F. Every unit label has at least two incidences in W. Count isolated unit vertices z, isolated unit edges p, nontrivial unit stars c and their leaves d, so l=z+2p+d+c, d>=2c. Each isolated unit vertex needs two external incidences; each endpoint of an isolated unit edge and each star leaf needs at least one. Each mixed exact double supplies at most one external unit incidence, and all high-support incidences can be counted conservatively. Counting the p+d exact unit-unit edges too gives
    2z+3p+2d <= d2+I = E+t <= 2E-D.
Thus 4*l<=3*(2E-D). With B>=l+2k and D=B+1, obtain
    8h+4<=4D+4l<=D+6E<=7r.
The uniform rank cap h<=floor((7r-4)/8), hence h<=872 at 998, persists despite possible higher supports.

For a cheap anchor A=C_i union Z, |A|=r, Z nonpivot extras, weighted minimality ensures a maximum independent set outside A. V76's Hall bijection works for all support sizes (it only uses the support exchange bound). Draw directed edges from each label j to all other supports of its assigned representative. Let U be all labels reachable from i. The assigned representatives of U form a tight replacement disjoint from A. Take a directed spanning tree of the reachable graph rooted at i.

Call a vertex of the tree exceptional if it is nonunit or assigned a support of size >=3. At most k+F labels are exceptional. The sum of their outdegrees in the tree is at most k+2F, since each assigned high-support representative has outdegree at most 1+(s-2), and the sum of these excesses is <=F. The remaining ordinary unit labels form chains of at most three consecutive labels (exact unit-unit doubles form stars). The number of chains is at most 1+k+2F, because each starts at the root or at a child of an exceptional vertex. Therefore
    |U|<=4k+7F+3.
Apply V76's replacement bound to the anchor of an exact unit-unit double, with b_i=1, m<=2. This gives
    r<=12k+21F+10.
If there is no exact unit-unit double, 2l<=d2+I<=2E-D. Hence the generalized necessary alternative is
    2l<=2E-D OR r<=12k+21(E-D)+10.
It specializes to V76 when E=D. This is not a complete exclusion of the high-support cases.

## 6. Stronger tight replacement bound independent of the degree normalization

In the V76 setting, take a tight independent replacement S disjoint from A=C_i union Z with u vertices. Padding by untouched pivots dominates C_i through S, so the total contacts c from S to A are >=r-b_i. The original quota on A union S gives, with m the missing count on A,
    m+r*u-c+binom(u,2) >= (r-1)*u.
Thus
    m+binom(u+1,2)>=r-b_i.
In particular if an outside double v supported on i,j misses even one y in C_j, the replacement {v,y} requires m>=r-b_i-3, provided y is outside A. Hence a row anchor with m<r-b_i-3 forces every such outside double to be complete to the alternate private row. This improves the older sufficient condition 2*(m+1)+b_i<r, and holds without a min-miss assignment. It has not been shown to force a contradiction for every dense profile.

## 7. Verification scope and remaining gate

The V76 final corrected CI [49891575984](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49891575984) passed 125 declarations. V77 adds finite weight minimization, actual tight exchange, support incidence identity, high-support penalty arithmetic, global degree budget and top-two elimination, aggregate anchor cost, and weighted rank/closure scalar checks. Check the V77 workflow before claiming successful verification. The graph-to-Turan estimates, finite weighted-minimality reduction, star classification and closure-tree counting are written arguments, not a fully integrated Lean proof. The code diagnostic is exact integer arithmetic, not an exhaustive graph feasibility solver.

The weighted route avoids assuming a pivot swap preserves two supports. It improves concentration in dense branches, but does not establish a universal contradiction. In particular low D relative to r, ranks above the range where the degree budget is strong, and the surviving concentrated dense profiles are not all eliminated. The unchanged upstream 1760 arithmetic fails at 998. There is no unconditional cutoff 998, no full original-statement Lean proof, and no Comparator certificate. No new record announcement or submission to Tao is justified.

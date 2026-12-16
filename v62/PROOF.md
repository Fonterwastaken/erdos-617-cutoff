# V62 — a common payment theorem for arbitrary combinations of support types

**Status: new conditional exclusion for arbitrary mixtures of LL, LH and HH doubles; no global cutoff 998.** We remove the high-miss assumption from the payment mechanism. This note uses the original hereditary nonedge quota and pivot exchanges (Tilley, DOI 10.5281/zenodo.25251931), V49/V53 endpoint sampling, and V61 sampled contacts. The original graph deductions remain written proofs, not a fully kernel-formalized Erdős 617 theorem. No priority claim.

## 1. Frame, routing and all-case coverage

Take a two-support frame with r>=998, R=r-1, all integer private deficits b_i>=1, total B=sum b_i<=R, D=B+1<=r, no full r-clique, and the original graph quota and pivot exchanges. Let e=1/R<=E=1/997, d_i=b_i/R. Normalize vertex counts by R and unordered pair counts by R². Assign each double to the support it misses least, breaking ties arbitrarily. Write o_i for normalized owned count, m_i for normalized missing-pair count of its enlarged row G_i, and s_i=m_i+d_i-o_i>=0. Then
  sum s_i = sum m_i - e.

Let a=.047, light labels d_i<=a, heavy labels d_i>a. Define P_j=sqrt(d_j²+E). For every two distinct alternate labels, P_j P_k>=d_j d_k+E, by squaring or Cauchy-Schwarz, while the original quota bounds the cross edges between their private cliques by that product in normalized units. A missing pair in G_i has one or two alternate labels: at least one endpoint is a double. For a unique alternate the common missed list is empty by pivot exchange. For two alternates their common missed lists are completely joined, so at least one has mass <=P_j. Route the pair once to such a recipient j. Thus every pair is routed exactly once, irrespective of whether the owners or alternates are light or heavy, and irrespective of either miss cost. This is the same routing as V49, not a new exhaustive selector theorem.

For each routed pair, at least one endpoint has alternate j. The sum of its endpoints' contact masses into C_j is at least 1+e-d_j-P_j. For light j we have P_j<.057, since .057²>.047²+E. Thus some endpoint has contact mass at least q=.448. For heavy j we have P_j<=d_j+.01 since 2*.047*.01+.01²>E.

## 2. Light recipients: pay all mixed costs without a high threshold

Assume a maximum deficit bound d_i<=A for every i, with A one of the values in the table below. Let X>=E+sqrt(a*A). If either support of a double is light, its assigned miss is <=X, by the original shifted product inequality: (x_i-e)(x_j-e)<=(d_i-e)(d_j-e)+e²<=d_i*d_j for positive deficits. If both misses exceed X this is impossible.

For a light owner i, m_i<=(X+o_i/2)o_i. From s_i>=0 it follows that o_i(1-X-o_i/2)<=d_i<=a. The global ownership mass is <=1.002. If
  O(1-X-O/2)>a,  1.002*(1-X-1.002/2)>a,
then by concavity o_i<=O. Put den=1-X-O/2 and c0=(1-den)/den; then o_i<=d_i/den and o_i-d_i<=c0*d_i.

Now assume every heavy owner has o_i<=U, with U>=O. For a fixed light recipient j, charge every pair routed to it to an endpoint w with at least qR neighbors in C_j. If w is a double with alternate j, then it can be incident to at most (U+X)R missing pairs in its row (owned doubles plus its assigned private misses). If it does not have alternate j, every charged pair at w must have a partner with alternate j, giving at most UR partners. This reasoning applies to ALL routed pairs, including low-miss mixed doubles, pairs involving heavy-heavy doubles, and light-light doubles. No restrictions on the composition of the owner rows are used.

Let W_j be the distinct contact endpoints used. They are outside G_j; put w=|W_j|. V61's sampled-contact bound at a=.047, q=.448, lambda=2.28 applies to C_j and W_j, since
  (lambda*q-1+min(0,lambda-lambda²/2)*a)*997>lambda/2,
  (q-(lambda-1)*a)*997>1.
Hence w<lambda*b_j. The hereditary quota on G_j union W_j gives, in integer pair units S_j=R² s_j,
  S_j >= (qR+b_j-Ro_j-1)w-w(w-1)/2
      >= K R w,
  K=q-a(c0+lambda/2)-E/2.
The integer incoming pair count is <=(U+X)R w. If U+X<=K, every light recipient is paid, including all low-miss and high-miss cases. This is a new unified sufficient criterion; it does not assume that mixed doubles own heavy rows.

## 3. Heavy recipients: separate light-origin and heavy-origin pairs

Fix a heavy recipient j. Partition the routed pairs by the type of the sender (owner of their row). These are disjoint classes and their endpoint vertex sets are disjoint. Let incoming pair masses be c_L and c_H.

A light sender has o_i<=O and assigned misses <=X. Every pair routed to j from a light row has at least one owned mixed double with alternate j. Let L_j be the total ownership mass of light rows containing any such double, and Q_L,j the mass of these owned mixed doubles. Then
  c_L <= min((X+O/2)*L_j, (O+X)*Q_L,j).
The first bound sums internal missing pairs of active light rows; the second counts all pairs incident to their relevant doubles. The per-vertex incident mass within this routed class is <=beta_L=O+X.

A heavy sender can send a pair to a heavy receiver only if one endpoint is a heavy-heavy double with alternate j. Let Q_H,j be the total mass of such doubles (in all heavy rows distinct from j). If Y>=A satisfies (Y-E)²>=(A-E)²+E², then the shifted estimate gives assigned misses <=Y uniformly for e<=E. Indeed the difference of the two squared expressions is decreasing in e. Thus
  c_H <= (U+Y)*Q_H,j,
and per-vertex incidence is <=beta_H=U+Y. This is true even if the other endpoint is a low or high mixed double. In particular a pair containing one HH and one LH double is not omitted; it is either routed to a light recipient in section 2 or to a heavy recipient in this section.

For a given table row put
  C_L=(X+O/2)*L, C_H=beta_H*Q,
and assume, for every heavy recipient, the two local conditions
  (L_j<=L OR Q_L,j<=C_L/beta_L),   Q_H,j<=Q.
They imply c_L<=C_L,c_H<=C_H. Notice that Q is a **per recipient** bound, NOT a global bound on heavy-heavy double count. Likewise L is a bound only on active light senders (or replace it with the mixed-alternate count test).

## 4. Simultaneous endpoint sampling pays both classes

For heavy j, normalize incidence at each endpoint of the two disjoint sender classes by the corresponding beta_L or beta_H. In each class independently select each endpoint with probability xi times its incidence mass divided by that class denominator, 0<=xi<=1. Write Z=c_L/beta_L+c_H/beta_H. The same quota expectation as V49/V53 yields
  s_j >= 2*xi*tau*Z-2*xi²*Z²,
  tau=(1+d_j-E-P_j)/2-o_j >= .494-U = t>0.
For clarity: expected selected exterior mass is 2xi Z; each pair routed to j has endpoint sum of weights 1-miss(C_j) at least 1+d_j-E-P_j; independence bounds the expected unordered pairs within the selected set by half the square of its expected mass. The hereditary quota on the enlarged receiving row and this sampled set gives the displayed inequality. All the quantities use the same normalized units. We do NOT add two independently optimized reserves.

Optimizing xi gives F_t(Z)=2t*y-2y² with y=min(Z,t/2), equivalently F_t(Z)=t²/2-2*max(0,t/2-Z)² for Z>=0. It is concave as a function of Z (positive part is convex, and squaring is convex increasing on nonnegative arguments). It is therefore enough to check
  F_t(C_L/beta_L)>=C_L,
  F_t(Q)>=C_H,
  F_t(C_L/beta_L+Q)>=C_L+C_H.
At the fourth vertex, (0,0), equality holds. Concavity of F_t(x+y)-beta_L*x-beta_H*y on the rectangle proves s_j>=c_L+c_H throughout the rectangle. The Lean module proves this rectangle implication separately from the graph sampling lemma.

Combining sections 2 and 4 pays EVERY receiver. But sum incoming masses equals sum m_i, whereas sum s_i=sum m_i-e, a contradiction. This is a single proof for all three support types, under the following explicit quantitative conditions.

## 5. Seven exact uniform families

Each line gives maximum normalized deficit A, light-pair assigned-miss bound X, light-row owner cap O (a consequence, not an extra assumption), maximum heavy ownership U, active light budget L, and per-heavy-receiver HH alternate mass cap Q.

    A      X      O      U      L      Q
   .20    .098   .054   .230   .20    .022
   .25    .110   .055   .235   .20    .012
   .30    .120   .056   .200   .20    .027
   .35    .130   .056   .180   .20    .031
   .40    .139   .057   .170   .20    .032
   .45    .147   .058   .140   .20    .035
   .50    .155   .058   .120   .20    .037

Use Y=A+.00001. All root majorants, concave ownership comparisons, sampled-contact comparisons, light reserve comparisons and heavy rectangle corners are checked with rational arithmetic; no float is used to accept a row. All seven sets satisfy them for every R>=997. There is no assumption of uniform or high mixed cost, absence of HH groups, or pure mixed support. These are conditional exclusion families, NOT a proven cover of the parameter space of actual frames.

Example necessary disjunction at r=998 from A=.25: in any remaining frame either b_max>=250, or a heavy row owns at least 235 doubles, or a heavy recipient has at least 12 HH doubles assigned elsewhere with its alternate label, or a heavy recipient has BOTH active-light ownership count >=200 and mixed-alternate count >=167. The last condition is a conjunction because C_L/beta_L=1/6, and the active-sender alternative is L=.2. This is an exact disjunction, not an empirical estimate of remaining probability.

## 6. Exhaustiveness gap and submission gate

This framework covers every routed pair combinatorially, not every possible collection of their counts quantitatively. The existing V53 concentration lower bound, V58 saturation and V61 degree-budget bounds do not imply that one of these seven parameter rows applies. In particular a large heavy-owned row with many HH alternates, or a heavy receiver with high active-light and HH budgets, can violate the sufficient comparisons. The heavy group caps here are per recipient, but still explicit extra conditions.

Do not confuse a complete case partition with a proof that every case is paid. The original selector and local-rank graph lemmas also remain incompletely formalized. V61C's corrected Lean run 49787136553 completed successfully. V62 checks the uniform scalar constants and the abstract rectangle and contact-payment implications. It does NOT assert Erdos617.uniform at 998 or Comparator equivalence. There is no new cutoff to submit to Tao.

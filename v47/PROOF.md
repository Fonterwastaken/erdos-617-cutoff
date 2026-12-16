# V47 — support-class charging of local obstructions at 998

**Status:** written proof extending V42/V46, exact scalar certificates, not a global cutoff. Uses Tilley (2026), DOI 10.5281/zenodo.25251931, the potential, greedy support and quota methods from prior work. Full graph formalization remains outstanding. No priority claim.

## 1. The local conclusion

For r>=998, in the original balanced colouring, no induced set X of kr+1 vertices can have independence <=k in a colour graph for k<=17. For k=18 the same holds if the maximum support count Q of the greedy minimum-full-degree pivot construction in V42 is <=7. These are local statements, not the global uniform theorem.

Use V42 sections 1–3 and V46 section 6. Write e=1/(r-1)<=E=1/997, ep=E+E². The greedy integer support surplus is <=A=254 for rank 17 and <=A=291 for rank 18 (V46 surplus comparisons). Let Q be its maximum support count. If there are no multi-support vertices, the private cliques give the contradiction. Otherwise 2<=Q<=k, B=(A-Q+2)E bounds their total mass and the sum of private deficits. We use K=17 or 18 for the conservative rank in the scalar checks. All pair masses are in e² units. Let q(x) be support count.

For 2<=q<=Q define
  L(q)=min((q-1)B²/(2q)+ep*q(q-1)/2, B²+4(q-1)ep),
  X_q=upward_rounded_sqrt(L(q)),
  P_q=upward_rounded_sqrt(L(min(K-1,2q-2))),
  p=upward_rounded_sqrt(B²/4+ep),
  p3=upward_rounded_sqrt(B²/12+3ep/4).
The two independent-transversal estimates of V42 section 2 give these assigned-miss and common-miss bounds. X_q is increasing in q. All roots are rounded upward to multiples of 1e-9 and their squares are checked exactly.

## 2. Weight each routed pair by the maximum support count of its endpoints

Assign each multi-support vertex to a support of minimum missed mass and define the rows G_i, owned mass o_i, missing-pair mass m_i and reserve s_i=m_i+d_i-o_i as in V42. Again sum(m_i-s_i)=e>0.

A missing pair has at least one multi-support endpoint. Its class q is the maximum of the two support counts. Its alternate-support set has size <=min(K-1,2q-2). By V42's pivot-exchange and transversal argument it has a possible destination j with common missed mass <=P_q (a unique alternate has empty common missed list). Route once to such a recipient. For this pair the sum of w_j(x)=1-missedMass(x,C_j) at the two endpoints is >=1+d_j-E-P_q.

Fix receiver j, put o=o_j, S=B-o, H=A E-o. Define c_q to be mass of pairs of class q routed to j, beta_q=S+X_q, and z_q=c_q/beta_q. Every endpoint in a sender has missing incidence mass <=o_i+X_{q(x)} for a multi-support endpoint and <=o_i for a private endpoint. Since o_i<=S and X_q is increasing, the probability
  f_x = e * sum_{pairs routed to j incident to x} 1/beta_{class(pair)}
is in [0,1], even when a vertex is incident to pairs of several classes. Independently include each exterior endpoint x with probability f_x. The expected added mass is 2z, z=sum_q z_q. Applying the subset quota as in V42 gives
  s_j >= sum_q (1+d_j-E-P_q-2o) z_q - 2z².
Unlike the single-beta bound, a rare high-support vertex does not raise the weight of all other pairs.

## 3. Five simultaneous resource constraints

Let v_q be the mass of all exterior multi-support vertices of support count q (not owned by j). For each routed pair of class q choose one endpoint with that support count. Each selected endpoint has total incidence <=beta_q. Consequently z_q<=v_q, and
  sum z_q<=S,  sum (q-1) z_q<=H.
V42's missing-cost bounds for all senders outside j are
  M1=(X_Q+S/2)S,
  M2=p H+S²/2,
  M3=p3 H+S²/2+max(0,E+B/2-p3)².
The first two imply sum beta_q z_q=sum c_q<=M1,M2. We sharpen the third. For q>=3 its proof charges each private/multi-support missing pair at rate (q-1)p3. The actual assigned miss is <=X_q as well. Hence for each such vertex we may subtract gain_q=max(0,(q-1)p3-X_q) from its rate. Set gain_2=0 because the double-vertex groups are already accounted for separately by the Mantel/Cauchy argument. That argument is unchanged: the cost bound in V42 section 3 becomes
  total missing mass outside j <= M3 - sum gain_q v_q.
Thus
  sum (beta_q+gain_q) z_q<=M3.
These five constraints hold for the same assignment and routing.

## 4. A sharper receiver bound and a scalar dual certificate

The missing cost of receiver j itself is at most
  mBound(o)=min((X_Q+o/2)o, p A E+o²/2, p3 A E+o²/2+max(0,E+B/2-p3)²).
Indeed the V42 cost estimates apply to the single receiver, using the full surplus upper bound A E rather than the smaller exterior bound. Every term is nondecreasing in o. The quota yields d_j>=o-m_j. Therefore
  s_j-c_j >= sum a_q z_q -2z²,
  a_q=1-E-P_q-o-mBound(o)-beta_q.

For each of 128 equal intervals [lo,hi] covering [0,B], use
  a_q^-=1-E-P_q-hi-mBound(hi)-(B-lo+X_q)
and the five resource coefficients
  R0_q=(B-hi+X_q)/M1(lo),
  R1_q=(B-hi+X_q)/M2(lo),
  R2_q=(B-hi+X_q+gain_q)/M3(lo),
  R3_q=(q-1)/(A E-lo),
  R4_q=1/(B-lo).
All denominators are positive, and each resource has sum R_iq z_q<=1 throughout that interval: take lower endpoint for the capacities and upper endpoint for the decreasing beta. For each interval the verifier finds two resource indices i,j and a weight t in {0,.1,...,1} such that
  a_q^->0,  a_q^-*(t R_iq+(1-t)R_jq)>2
for every q. The search uses floats only to choose the rational witness; exact rational comparisons are the acceptance criterion. Lean independently checks the emitted witness for the whole interval.

To conclude, write R_q for the mixed resource. If z>0 put lambda_q=z_q/z. Cauchy-Schwarz gives
  (sum lambda_q a_q^-)(sum lambda_q R_q)
     >= (sum lambda_q sqrt(a_q^- R_q))² > 2.
Since sum R_q z_q<=1, this implies sum lambda_q a_q^- > 2z, and hence s_j>=c_j. For z=0 use s_j>=0. Every receiver is paid; summing contradicts sum(c_j-s_j)=e. This proves the claimed local obstruction, subject to the inherited written graph lemmas.

## 5. Global audit and remaining gap

The new argument uses all support classes, rather than a single worst-case threshold. It rules out rank 17 without the former Q<=6 restriction, and extends conditional rank 18 from Q<=3 to Q<=7. It does NOT force an arbitrary minimal positive-surplus region to have rank <=17. Rank 18 with Q>=8 and larger ranks are not covered by this certificate.

The component-deletion idea has also appeared in the public research notes at https://erdosproblems.ai/wiki/research/erdos_617/critical_component_reduction and https://erdosproblems.ai/wiki/research/erdos_617/budgeted_independent_partners. We distinguish our new arithmetic/routing refinement from those earlier structural results. In particular critical edge pruning preserves the subset quotas but makes a partial colouring, and does not justify combining the least-colour degree budget and D<=r in the same critical residue without an additional argument.

A global theorem Erdos617.uniform at 998/999 is absent. No submission of a new cutoff is justified. The catalogue still lists 1900*, an author-reported proof pending independent replay, as the best upper bound.

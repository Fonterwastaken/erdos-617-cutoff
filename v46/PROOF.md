# V46A–B — pooled heavy budgets and two-class receiver weights at 998

Status: written graph argument and exact scalar checks; not a global cutoff. Uses the original balanced-colouring two-support frame and subset quota of Tilley (DOI 10.5281/zenodo.25251931), and V41/V45 routing. No priority claim. Full graph formalization remains outstanding.

## Theorem (conditional exclusion, uniform for r>=998)

Let the residual two-support frame have h pivots, independence <=h, hr+1 vertices, positive private deficits b_i, and D=1+sum b_i<=r doubles. Use e=1/(r-1), E=1/997, pair mass e², d_i=e*b_i. Split light labels (d_i<=a=.034) from heavy labels (d_i>a). Suppose:
* total heavy deficit <=H=.36;
* total mass of distinct doubles having at least one heavy support <=U=.39;
* total mass of doubles having two heavy supports <=W=.025.

Then this frame cannot occur. There are no restrictions on total rank, the number of components, the number of heavy neighbours of a light label, or light-light multiplicities. The budgets count a double with two heavy supports once, not twice.

## 1. Assignment and routing

Assign each double to a supported clique it misses least, and let o_i,m_i,s_i be its row's owned mass, missing pair mass and reserve m_i+d_i-o_i. The quota yields s_i>=0 and sum(m_i-s_i)=e>0.

Set X=.112, Xh=.181, xll=.035, O=.04, B=1.002. The shifted double inequality from V41/V45 gives assigned miss <=X when there is a light endpoint, <=xll when both endpoints are light, and <=Xh when both endpoints are heavy. For the last bound use d_i+d_j<=H and (d_i-e)(d_j-e)<=(H/2-e)^2, since both deficits exceed a>E; the comparisons at e=0,E suffice as the differences are decreasing or concave on that interval. Let w_i denote the owned mass of heavy-heavy doubles. Then
 m_i <= X o_i+(Xh-X)w_i+o_i²/2,
 sum_heavy o_i<=U, sum_heavy w_i<=W.
For light i, w_i=0. As in V45, the two strict endpoint checks at O and B imply o_i<=O, and m_i<=c0*d_i with c0=(X+O/2)/(1-X-O/2).

Use common-miss routing thresholds PL=.06 for light destinations and PH=.222 for heavy destinations. The three product inequalities PL²>=a²+E+E², PL*PH>=aH+E+E², PH²>=H²/4+E+E² cover every pair of alternate supports. The same pivot-exchange proof as V45 routes each missing pair exactly once to some j, with endpoint sum of w_j(v)=1-missedMass(v,C_j) at least 1+d_j-E-P_j. If there is only one possible destination its common missed list is empty. Let c_j be total incoming pair mass. Then sum(c_j-s_j)=e.

## 2. Pool all heavy senders at a light receiver

Fix light receiver j. For every sender i use the two-type weighting of V45, with A=1-a-E-PL, Z=1-a and theta_i=o_i/A+X_ij/Z, where X_ij bounds the assigned miss of a double at i with alternate j. Thus X_ij<=X for heavy i and <=xll for light i. This gives
 c_ij <=theta_i [B_ij+e(1+o_i+e)], B_ij=m_i+d_j(d_i-o_i)>=0.
Nonnegativity follows also from B_ij=(1-d_j)m_i+d_j*s_i. The light-sender bound CL is unchanged from V45B:
 CL=(O/A+xll/Z)*(c0+a)*B+(1+O+E)*B*(E/A+(E+S0)/Z),
 with S0=.0031 and S0²>=E²+aE/4.

For heavy senders use sum o_i<=U, sum d_i<=H<=U, sum w_i<=W and X+U/2>=a. Therefore
 sum B_ij <=(X+U/2-d_j)*U+(Xh-X)*W+d_j*H
           <=(X+U/2)*U+(Xh-X)*W.
There are at most 10 heavy labels since 11a>H. Thus max theta_i<=U/A+X/Z and sum theta_i<=U/A+10X/Z. The pooled bound is
 CH=(U/A+X/Z)*((X+U/2)*U+(Xh-X)*W)
       +E*(1+U+E)*(U/A+10X/Z).
No separate full U charge for each heavy sender is needed.

At this light receiver the routed-pair incidence mass per endpoint is <=U+X, not U+Xh. Indeed if the endpoint is a double with alternate j, its assigned miss is <=X and at most o_i other owned doubles contribute. Otherwise every incident pair routed to j has another endpoint that is an owned double with alternate j, so incidence mass is <=o_i. This also covers private endpoints. The V45 reserve estimate gives s_j>=c_j since c_j<=CH+CL<N(TL,U+X), with TL=(1-E-PL)/2-O and N(t,b)=(t²-max(0,b-t)²)/2.

## 3. Two-class receiver weights at a heavy receiver

Fix heavy j owning mass o in [0,U]. Split incoming pair mass by its sender's class into cL,cH. Write betaL=O+X and betaH=max(betaL,U-o+Xh). Each endpoint incidence in a light sender is <=betaL; in a heavy sender i!=j it is <=o_i+Xh<=U-o+Xh. Let l=cL/betaL, h'=cH/betaH. Every pair routed to j has an owned double endpoint in its sender with alternate j. The number/mass of such endpoints bounds the corresponding c/beta, since each has incidence <=beta in its class (a pair with two such endpoints is counted at most twice in this upper bound, which is safe). Their sets in the two classes are disjoint, and exclude all doubles owned by j. Thus
  l>=0, h'>=0, l+h'<=U-o, h'<=W.
The last inequality uses that a heavy sender and heavy alternate form a heavy-heavy double.

Apply the subset quota to G_j with each external endpoint selected independently with probability xi times its routed incidence mass divided by its own sender-class beta. These probabilities are in [0,1] and their total normalized mass is 2xi(l+h'). As in V41B/V45, the weighted sum of w_j over the two endpoints of each routed pair is at least 1+d_j-E-PH. We get
 s_j >= 2xi*tau*(l+h')-2xi²*(l+h')², 0<=xi<=1,
 tau=(1+d_j-E-PH)/2-o.
The row quota implies d_j>=o(1-X)-o²/2-(Xh-X)*min(W,o). Hence tau>=T(o), where
 T(o)=(1-E-PH)/2-o+(o(1-X)-o²/2-(Xh-X)*min(W,o))/2.
T is decreasing. Optimize xi: for z=l+h', define F_t(z)=2t*min(z,t/2)-2min(z,t/2)². This is concave in z>=0 (quadratic up to t/2, then constant), and increasing in t>=0. We must prove F_T(l+h')>=betaL*l+betaH*h'.

For an interval o in [lo,hi], put t=T(hi), v=U-lo, w=min(v,W), b=max(betaL,U-lo+Xh). This encloses the polygon l,h'>=0,l+h'<=v,h'<=w and bounds betaH<=b. The concave function F_t(l+h')-betaL*l-b*h' has minimum at a vertex. Besides the origin, the vertices are (v,0),(0,w),(v-w,w), allowing duplicates. It suffices to check
 F_t(w)>b*w,
 F_t(v)>betaL*(v-w)+b*w,
 since b>=betaL. These two strict checks hold on each of 128 equal o-intervals, with t>0. Thus s_j>=cL+cH=c_j. The origin only requires s_j>=0.

Every receiver is paid; summing contradicts sum(c_j-s_j)=e. This proves the conditional graph theorem.

## 4. Limits and gate

This permits nonzero heavy-heavy interaction and multiple heavy neighbours, as requested in V46A–B. It uses total heavy deficit and incident mass bounds, unlike V45's per-label bounds, so it is a different sufficient family, not a logical superset of every V45 case. In particular it excludes the V44 cyclic example, with substantial flexibility to add heavy neighbours when the total budgets permit.

It does NOT prove that every counterexample admits a split satisfying H,U,W. The complete global theorem and the formalization of the graph arguments remain open. No new cutoff claim should be submitted to Tao. This branch uses E=1/997 throughout its new certificate, so its conditional statement applies for r>=998, not merely r>=999. All constants are rational; no floating search result is asserted as a theorem.

## 5. V46C: component-local budgets (no total heavy budget)

Form the induced heavy support graph (vertices d_i>a, edges the heavy-heavy doubles). For every heavy component A let its budget triple be:
  H(A)=sum_{i in A} d_i;
  U(A)=mass of distinct doubles having a support in A;
  W(A)=mass of doubles with both supports in A.
For a light vertex j let A(j) be the union of all heavy components containing at least one heavy neighbour of j, and define the same three budgets on A(j). The heavy components in such a union are disjoint, and the budget U counts each double once.

It suffices that EACH individual heavy component A and EACH light neighbourhood union A(j) satisfy H<=.36, U<=.39, W<=.025. There is NO bound on the total heavy deficit, total heavy incident mass or total heavy-heavy mass over all components.

Proof: each heavy-heavy edge belongs to one component, so the assigned-miss bound Xh follows from H(A)<=H. Each mixed edge has a heavy endpoint of deficit <=H, giving X as before. If two heavy alternate destinations occur for a missing pair, its sender is either heavy (both destinations belong to its own component) or light (both components belong to A(sender)), so the sum of their deficits is <=H and the same PH² certificate applies. All light ownership and light-sender estimates depend only on the overall D<=r. At a light receiver j, all its heavy senders belong to A(j). Their combined owned mass, deficits, and heavy-heavy owned mass are bounded by the local U,H,W; the upper bound on the count of such senders is still 10. Consequently section 2 applies without any changes in the estimates. At a heavy receiver j, all heavy senders belong to its own component A; its owned mass and the mass of external double endpoints with alternate j lie in the incident budget U(A), and those with heavy senders lie in W(A). Thus the polygon constraints and beta bounds of section 3 also apply unchanged. Every row is paid. This proves the claimed extension.

As a necessary condition at r=998, any residual frame must have a heavy component or a light neighbourhood union with at least one of:
  integer deficit sum >=359;
  incident double count >=389;
  internal heavy-heavy double count >=25.
The thresholds follow from multiplying H,U,W by 997. They are necessary, not sufficient, for a graph realization.

## 6. Re-certification of the local rank theorem at 998

The V42 graph argument and exact scalar conditions were replayed with E=1/997 instead of 1/998. The same integer surplus budgets 220 (positive rank<=16) and 222 (balanced rank<=15) remain valid uniformly for r>=998. The new scalar certificates also establish conditional positive-rank 17 when the greedy pivot support count is at most 6 (surplus budget 254), and rank 18 when that support count is at most 3 (surplus budget 291). These extra two statements are conditional on that bound for the selected minimum-full-degree greedy pivots, not on the original two-support frame; the greedy pivot set in V42 can be different. The proofs inherit all of V42's graph hypotheses and its outstanding formalization obligation.

## 7. The remaining coverage obstruction

At r=998 consider a pure count profile of 19 retained labels with deficits 350, seventeen 36's, and one 35. These sum to 997 and the three largest sum to 422. Put b_i parallel doubles from label i to its cyclic successor (undirected support edges) and add one extra edge to the first block. The total double count is 998. Every proper nonempty label subset loses at least one outgoing block of >=35, hence is strictly below its deficit capacity (even if it includes the extra edge). Every label exceeds the fixed light threshold .034, so the whole cycle is one heavy component violating the V46 budgets. The local positive-surplus region has rank 19. This shows why V46's coverage cannot be inferred merely from the counts, even with a large three-deficit sum. It is not a colouring, nor a counterexample to the conjecture. Actual edge geometry or a different universal terminal argument is still necessary. In particular no complete cutoff at 998 or 999 has been established.

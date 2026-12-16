# V47B — multi-colour critical component budgets and sparse rank-19 witness

Status: written deductions with exact arithmetic, not a global cutoff. The critical partial-colouring normalization and full-component promotion already appear in the research notes https://erdosproblems.ai/wiki/research/erdos_617/critical_component_reduction (updated Oct 14); we do not claim these reductions as new. Our additional step is combining the two V41B routing certificates with the critical component structure. Full graph formalization remains open.

## 1. Two routing certificates at 998

In the two-support frame with subset quotas, V41B's proof works with arbitrary bound B on normalized D, not just D<=r. It also works in a critical partial colouring: every r+1-set still contains each colour, hence the r-1 foreign edge sets provide their quotas. A full r-clique forces every outsider to see each foreign colour at least once and its own colour at most once, even when some pairs are uncoloured. The original pivot exchange and quota proofs use only these properties.

Use E=1/997. The exact verifier checks the V41B inequalities for
- B=1.107, a=.105, X=.105006, O=.126221, t=.4836, S=.00523;
- B=a=.195, X=.195004, O=.195, t=.4836, S=.00707.

The first gives max integer deficit >= b0=floor(.105(r-1))+1 when D<=1.107(r-1). The second says a positive-surplus frame with D<=.195(r-1) is impossible: all its normalized deficits sum to e(D-1)<.195. This applies to every such frame at r>=998. No bound D<=r is used in the proof of either conditional certificate.

## 2. Simultaneous critical pruning

In a hypothetical balanced colouring, delete edges of each colour while preserving its independence number <=r until edge-critical. Deleted pairs remain uncoloured. The critical component reduction cited above proves that each critical colour has alpha=r and that some least colour contains a full r-clique which is a component. Call a colour good if it has such a component, and let c_i be its number of full components. For any good colour all full r-cliques are components.

For completeness, the promotion step also follows directly from V41C: relative to a foreign full clique P, if a critical colour has f>=3 full private rows, deleting them leaves independence <=r-f. Any one selected row can then be removed with independence <=r-1. A critical edge leaving it would yield an independent r-set outside it by removing the row endpoint from the critical witness, contradiction. After one component has been removed the independence bound is <r, so any disjoint full r-clique can be removed with an additional independence drop (each outsider forbids at most one clique vertex). A critical edge leaving a remaining full clique would contradict that drop. Thus all full cliques in this colour are components. This argument keeps the partial colouring, not a re-completion.

Fix a full component P in any good colour i. Every other good colour j has exactly c_j full private rows relative to P: P is an independent r-set of that colour and intersects each component once, and there are no edges leaving its components. A nongood colour has at most two full private rows by promotion.

For j!=i let D_j count vertices doubly supported by P. Each outsider sees all r-1 foreign colours in its r pairs to P. Therefore at most one foreign colour is doubled, and
  sum_{j!=i} D_j <= r(r-1)+1.
Uncoloured pairs only decrease this upper bound. With f_j the full private row count, the exact identity D_j-1=sum deficits shows
  f_j>=r+b0-D_j.
Indeed the first routing certificate gives a maximal deficit >=b0 when D_j<=1.107(r-1); each other positive deficit is at least one. For larger D_j the displayed inequality is automatic: 1.107(r-1)>=r+b0-1 since .002(r-1)>=1, and D_j is integral.

For a good j, deleting all c_j full components gives a two-support frame on (r-c_j)r+1 vertices, with maximum independent pivot set P intersected with this residue. All its support counts are one or two and its double count is still D_j: a component vertex sees exactly its own component's pivot in P, and no residual vertex has a support in that component. Thus the second routing certificate applies to the residue and forces
  D_j>=d0=floor(.195(r-1))+1.
For a nongood j, f_j<=2 forces D_j>=r+b0-2.

Let g be the total number of good colours, including i. Summing these bounds for the r-1 foreign colours yields the new incidence inequality
  (g-1)(r+b0-2-d0) >= (b0-2)(r-1)-1.
At r=998, b0=105,d0=195. Hence
  906(g-1)>=102690,
  g>=115.
This improves the previous 104-colour count (at the nearby threshold 999); the bound holds for every hypothetical counterexample at r=998 subject to the inherited written routing arguments. Furthermore V47's local theorem forces c_j<=r-18, since otherwise the residue of rank <=17 contradicts it. Summing f_j as before gives
  sum_{j good} c_j >= b0(r-1)-1 - 2(r-g)+c_i.
At 998 this is at least 102918+c_i>=102919. It is not a contradiction: these inequalities alone permit substantially more than 115 good colours, and residual ranks larger than 17.

## 3. Sparse witness from V46 is also excluded

The V46 rank-19 count witness (350, seventeen 36's, one 35) with cyclic blocks of doubles lies outside the dense pooled certificate. It can be ruled out by the V45 sparse theorem with adapted constants at E=1/997:
  a=.037,H=.36,X=.116,O=.043,U=.39,PL=.065,PH=.221,B=1.002,S=.075.
Assume no heavy-heavy edges, at most one heavy neighbour of each light label, sum of neighbouring light deficits <=S for every label, and incident double mass <=U for each heavy label. As in V45, all assigned misses <=X, light owned mass <=O, light senders have combined incoming mass <=ML=c0*S, c0=(X+O/2)/(1-X-O/2). The routing product inequalities for PL,PH hold. The heavy contribution to a light receiver is bounded by the refined V45B expression CH=(U/A+X/Z)*((X+U/2)*U+E*(1+U+E)), where A=1-a-E-PL,Z=1-a, because H<=U and X+U/2>=a. The light reserve comparison is N(TL,U+X)>CH+ML. For a heavy receiver owning o, its incoming mass is <=min(ML,(O+X)*(U-o)), and T(o) from V45B bounds its reserve. Check N(T(hi),O+X)>min(ML,(O+X)*(U-lo)) on 128 equal intervals. Every receiver is paid, contradiction.

The cyclic witness has light deficit <=36/997, heavy deficit 350/997, neighbouring light deficit sum <=72/997, and heavy incident count <=387 (350+36+1). All fit. As before, eliminating this sparse count profile is not an exhaustive coverage theorem.

## 4. Submission gate

The improved incidence inequality and sparse extension do not prove a global cutoff. The global blocker is still the existence of a genuine low-rank excess region or a universal budget condition for some critical residue. The latest local certificates cannot be used to assume that condition. Do not send a new global record claim.

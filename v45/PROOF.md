# V45 — asymmetric sparse-support routing and stronger all-colour incidence

Status: written proofs with exact arithmetic. No uniform cutoff of 999. Full graph arguments have not been kernel-checked. No priority claim. Uses the original balanced-colouring frame and quota of Tilley (2026), DOI 10.5281/zenodo.25251931, section 3, and our V41 routing and Hall-deletion lemmas.

## 1. Uniform sparse-support theorem

Take r>=999, a residual two-support frame with positive integer deficits b_i, h pivots, alpha<=h, D=1+sum b_i<=r doubles, and the original balanced-colouring subset quota. Put e=1/(r-1), E=1/998, d_i=e*b_i, and use e² as unordered pair mass. The support multigraph has an edge for each double. A neighbour means a distinct adjacent label, without multiplicity.

Split the labels into light and heavy. Assume:
- d_i<=a=.034 for light labels and d_i<=H=.36 for heavy labels;
- no heavy-heavy edge; each light label has at most one heavy neighbour;
- for every label, the sum of d_i over its distinct light neighbours is <=S=.075;
- each heavy label has incident double mass <=U=.39.

Then the frame is impossible. There is no bound on its rank or the number of heavy labels.

### Proof

Assign each double to a supported clique it misses least. Define o_i as the mass of its assigned doubles, G_i as its private clique plus those doubles, m_i as its missing pair mass, and s_i=m_i+d_i-o_i. The quota yields s_i>=0 and sum(m_i-s_i)=e>0.

Every assigned miss is <=X=.112. Indeed for any double with positive deficits on both sides the shifted inequality of Tilley (3.3) yields (x_i-e)(x_j-e)<=(d_i-e)(d_j-e)+e². Every support edge has one light endpoint, so it suffices to show (X-e)²>=(a-e)(H-e)+e²; the difference is concave in e, and the endpoints 0,E suffice. X>=E and a,H>=E. Thus m_i<=(X+o_i/2)o_i. For a light label, o_i(1-X-o_i/2)<=d_i<=a. Since total assigned mass <=B=1.002, concavity on [O,B] with O=.04 shows o_i<O from the strict endpoint comparisons. For a heavy label o_i<=U by hypothesis. For light i,
  m_i <= (X+O/2)/(1-X-O/2)*d_i = (33/217)*d_i.
Thus the combined missing-pair mass of all light senders adjacent to any receiver is at most M_L=(33/217)S=99/8680. For a heavy sender m_i<=M_H=(X+U/2)U=.11973.

Set P_L=.075 and P_H=.18. For each missing pair of G_i choose one of the alternate supports of its double endpoints. A unique alternate has empty common missed list; for two distinct alternatives j,k, their common missed lists are completely joined by the pivot exchange. Their crossing mass is <=d_j*d_k+e+e² by the subset quota. Both alternatives cannot be heavy, because every sender has at most one heavy neighbour (and a heavy sender has none). The scalar checks P_L²>=a²+E+E² and P_L*P_H>=aH+E+E² imply that at least one of the common lists has mass <=P_j. Route the pair once to such a recipient j. With w_j(v)=1-missedMass(v,C_j), the pair has endpoint sum >=1+d_j-E-P_j=2t_j. Write c_ij for sent mass, c_j=sum_i c_ij, and note sum(c_j-s_j)=e.

For a fixed receiver j, incidence mass per exterior endpoint is at most beta=max_i(o_i+X) over its possible senders. Use probability weights f_v=e*n(v)/beta where n(v) counts incident pairs routed there. Applying the subset quota to G_j with each exterior vertex selected independently with probability xi*f_v gives
  s_j >= 2*xi*tau*c_j/beta - 2*xi²*(c_j/beta)², tau=t_j-o_j, 0<=xi<=1.
This is the same reserve calculation as V41B: the linear term comes from the sum of w_j at both endpoints minus owned mass o_j, and the quadratic allowance bounds all pairs among the new vertices. For tau>0 it implies s_j>=c_j whenever
  c_j <= N(tau,beta) := (tau²-max(0,beta-tau)²)/2.
For c_j=0 this follows from s_j>=0; otherwise choose xi=1 if c_j/beta<=tau/2 and xi=tau/(2*c_j/beta) otherwise. N increases with tau>0 and decreases with beta>=0.

Heavy receiver: all senders are light, so beta<=O+X and c_j<=M_L. The receiver's own quota implies d_j>=o_j(1-X)-o_j²/2. Hence
  tau >= (1-E-P_H)/2 - o_j +(o_j(1-X)-o_j²/2)/2
      >= (1-E-P_H)/2-U+(U(1-X)-U²/2)/2 = tau_H,
since that expression decreases with o_j>=0. The certificate gives tau_H>0 and N(tau_H,O+X)>M_L.

Light receiver: beta<=U+X, tau>=tau_L=(1-E-P_L)/2-O. There is at most one heavy sender. To bound its contribution use the two-type incidence weighting of V41B. A private/double pair has unique alternate, so its contact sum into C_j is >=1-d_j; a double/double pair has contact sum >=2(t_j-d_j). With A=1-a-E-P_L>0 and Z=1-a>=A, those contact sums are at least Z and A respectively. For sender i choose theta_i=o_i/A+X/Z, and weights for the two types 1/(theta_i*Z), 1/(theta_i*A). The weighted incident mass at any endpoint is <=1 (if theta_i=0 no pairs are sent). Counting contacts gives
  c_ij <=theta_i E(G_i,C_j)
      <=theta_i [m_i+d_j(d_i-o_i)+e(1+o_i+e)].
The last inequality is the exact subset quota on G_i union C_j, dropping nonpositive terms. For heavy i the right side is at most
  C_H=(U/A+X/Z)*(M_H+aH+E(1+U+E)).
All light senders combined contribute at most M_L, so c_j<=C_H+M_L. The certificate gives tau_L>0 and N(tau_L,U+X)>C_H+M_L.

Every receiver is therefore paid, s_j>=c_j. Summing contradicts sum(c_j-s_j)=e>0. All inequalities are uniform for r>=999.

## 2. Application to the V44 cyclic count obstruction

At r=999 the count-only example has h=21, deficits 350, twelve 32's and eight 33's, and an edge block of size b_i from each i to its cyclic successor plus one extra first-second edge. Choose the 350 row as heavy. Each light deficit is <=33/998<.034, heavy deficit 350/998<.36, sum of light neighbour deficits <=66/998<.075, and incident double count at the heavy label <=350+33+1=384<.39*998. All hypotheses hold. The example is therefore excluded as an actual graph realization; this does not exclude arbitrary dense support graphs.

## 3. Stronger all-colour bound

V41B's routing lemma does not require D<=r when the normalized budget B is given explicitly. Use its scalar conditions with
 E=1/998, B=1.107, a=.105, X=.105006, O=.126221, t=.4836, S=.005227.
The exact certificate has N-C>0.0006665. Thus for any original colour-frame with eD<=1.107 the largest integer deficit exceeds .105(r-1). This includes all colours whose double count is only moderately above the average.

Fix a full monochromatic r-clique P of colour c0. For each other colour j, the original private rows based on P have at most two supports per vertex, with D_j doubles; sum_j D_j<=r(r-1)+1. Let f_j be the number of full rows. Put b0=floor(.105(r-1))+1. If D_j<=B(r-1), the bound max b>=b0 implies f_j>=r+b0-D_j (since positive deficits other than a maximum cost at least one each). If D_j>B(r-1), this inequality is automatic: B(r-1)>=r+.105(r-1)+1 follows from (.002)(r-1)>=2 for r>=1001, and direct integer checking handles r=999,1000 (for both b0=105, r+b0<=B(r-1)). Equivalently for all r>=999, .002(r-1)>=1.996 and b0<=.105(r-1)+1, while D_j is integer and D_j>B(r-1), so D_j>=r+b0. Summing gives
  sum_j f_j >= b0(r-1)-1.
With g colours having f_j>=3, sum f_j <= r*g+2(r-1-g), so
  (r-2)g >= (b0-2)(r-1)-1, implying g>=b0-1 since b0>=105.
The total F_good in those colours satisfies
  F_good >= (b0-2)(r-1)+2g-1 >= (b0-2)(r-1)+2b0-3.
At r=999: b0=105, g>=104, sum f_j>=104789, F_good>=103001. By V41C, each such full private line meets every full line of any different colour. This strengthens the V44 25-colour and 24001-line lower bounds. It is not a contradiction.

## 4. A constraint on the global family of universal lines

Call an r-clique universal if it meets every r-clique in all other colours. Different-coloured universal lines meet exactly once. Two distinct full cliques of the same colour also meet at most once: an outside vertex in one would otherwise have two neighbours in the other, impossible by the full-clique degree bound.

At any point x, at most two universal lines of the same colour can pass through x, and at most one colour can have two such lines through x. Indeed choose a different colour with at least three disjoint universal lines (section 3) and one of those avoiding x. Each universal line through x of any other colour meets that line at a distinct point, even when comparing lines of different colours: two lines through x and a second point would share an edge. On the r edges from x into the chosen line, every colour other than its own must appear. Thus there is at most one repeated colour, and it occurs at most twice. For two particular colours through x choose a third good colour to apply this argument. This is a genuine cross-colour constraint on overlap, rather than a count of one-colour support labels.

It still does not force the universal-line family to cover r²+1 vertices or form a complete affine plane. A full affine-plane configuration on r² vertices demonstrates why intersection constraints by themselves need an argument sensitive to the extra vertex.

## 5. Remaining global obstruction

A global proof would need to show that some colour frame has the sparse weighted-neighbourhood properties above, or handle frames with heavy-heavy edges, multiple heavy neighbours, or a heavy incident budget above .39 by another argument. No such exhaustiveness theorem has been established. The V44 selector and V42 local theorem are not sufficient for that step. No submission of a new uniform cutoff to Tao is justified.

## 6. V45B: remove the sparse-neighbourhood budget entirely

The theorem of section 1 holds even WITHOUT the restriction that the sum of neighbouring light deficits is at most .075. Keep the same a=.034, H=.36, X=.112, O=.04, U=.39, B=1.002; require no heavy-heavy edge and at most one heavy neighbour of each light label. All light-light edges and their multiplicities are unrestricted. In particular with one heavy label, the support graph may be arbitrarily dense, provided its incident double mass is <=.39.

Proof: retain the assignment, quota, and reserve identity of section 1. Change the routing thresholds to P_L=.06 and P_H=.222; the two required product inequalities hold. Put A=1-a-E-P_L, Z=1-a. For light-light sender/receiver edges a sharper bound on assigned miss is X_LL=.035 by the shifted inequality. The global assigned miss X=.112 still bounds all double/double incidence.

**Heavy receiver.** If the heavy receiver owns mass o, every pair routed to it has a double endpoint assigned to a light label whose alternate support is the receiver. The total mass of such endpoints is at most U-o, by the incident double budget. Each has missing incidence mass <=O+X. Therefore
  c_j <= (O+X)(U-o),
  beta <= O+X,
  tau >= T(o)=(1-E-P_H)/2-o+(o(1-X)-o²/2)/2.
Here T is decreasing on [0,U]. The exact certificate verifies
  N(T(o),O+X) > (O+X)(U-o)
on all of [0,U]. Divide it into 128 equal intervals; evaluate T at the right endpoint, and the incoming bound at the left endpoint. This proves s_j>=c_j independently of how many light senders there are.

**Light receiver, heavy sender.** The previous bound on B_ij=m_i+d_j(d_i-o_i) can be tightened: because X+U/2>=a and H<=U,
  B_ij <= (X+U/2-d_j)o_i+d_j*d_i
       <= (X+U/2)U+d_j(H-U) <= M_H.
Thus at most one heavy sender contributes no more than
  C_H=(U/A+X/Z)*(M_H+E(1+U+E)).

**Light receiver, all light senders.** The two-type weights from section 1 now use theta_i=o_i/A+X_ij/Z with X_ij the bound on assigned misses of doubles in i having alternate j. We have X_ij<=X_LL and theta_i<=O/A+X_LL/Z. With c0=(X+O/2)/(1-X-O/2), the quota and assignment give m_i<=c0*d_i, so B_ij<= (c0+a)*d_i. Sum over active light senders, whose deficits sum to <=B:
  sum theta_i B_ij <= (O/A+X_LL/Z)*(c0+a)*B.
To control the rounding terms, the shifted estimate gives X_ij<=2e+sqrt(d_j(d_i-e)) (take X_ij as the minimum of this bound and X_LL). If there are n active senders, v=en<=B, Cauchy-Schwarz gives
  e sum X_ij <= 2e*v+sqrt(a*e*v*(B-v))
             <= B*(e+sqrt(e²+a*e/4)) <= B*(E+S0),
where S0=.0031 is a certified square-root majorant. The middle inequality is Cauchy-Schwarz after writing 2v/B-1 in [-1,1]. Consequently
  e sum theta_i <= B*(E/A+(E+S0)/Z).
The sum of all light contributions is at most
  C_L=(O/A+X_LL/Z)*(c0+a)*B+(1+O+E)*B*(E/A+(E+S0)/Z).
For the light receiver beta<=U+X and tau>=(1-E-P_L)/2-O. The exact certificate verifies N(tau_L,U+X)>C_H+C_L. Again every receiver is paid, contradiction.

This is a stronger uniform structural theorem, not just a numerical optimization: it replaces the previous local neighbourhood constraint by a global incidence budget, and it allows arbitrary rank and arbitrary light-light support density. It still assumes independent heavy labels, at most one heavy neighbour per light label, the stated deficit caps, and a heavy incident budget .39. No argument is known here to force these conditions in every original counterexample. Full graph formalization remains outstanding.

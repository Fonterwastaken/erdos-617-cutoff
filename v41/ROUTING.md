# V41B — independent concentration bound with reduced double budget

Not a global cutoff. This proof generalizes the incidence routing argument in Tilley (2026), Section 3, DOI 10.5281/zenodo.25251931, and uses the full-row absorption/deletion lemma in V41. The new scalar comparisons are separate from his 326 rectangles. No priority claim is made.

## Hypotheses

r>=999; J has h independent pivots, alpha(J)<=h, h disjoint private cliques C_i of size <=r, and D doubles (each has two supports). The graph has hr+1 vertices. Every subset satisfies the other-colour missing-pair quota. Each full clique has at most one J-neighbour per outside vertex. These hold in the original reduction with h=r, or after the full-row deletion of V41 when its hypothesis holds. Normalize masses by e=1/(r-1), let E=1/998>=e, d_i=e(r-|C_i|). Then sum d_i=e(D-1). Assume eD<=B and every d_i<=a, where a>=E.

## Scalar certificate

Choose X,O,t,S>=0 with X>=a, X-E>=0, (X-E)^2>=(a-E)^2+E^2, 0<O<=B. Either O=B or both O(1-X-O/2)>a and B(1-X-B/2)>a. Require 1-E-2t>=0 and (1-E-2t)^2>=E+E^2; S^2>=E^2+aE/4. Put
 A=2(t-a), Z=1-a, beta=O+X, tau=t-O, M=(X+O/2)B, theta=O/A+X/Z,
 C=min(M, theta*M+(1+O+E)*B*(E/A+(E+S)/Z)),
 N=(tau^2-max(0,beta-tau)^2)/2.
If 0<A<=Z, tau>0, N>0 and C<=N, the graph cannot exist.

## Proof

Assign each double to a support of smaller missed mass. For a double with supports i,j, x_i x_j<=E(C_i,C_j) by the exchange of two pivots for three independent vertices. The quota on the union of both cliques and this double gives
 (x_i-e)(x_j-e)<=(d_i-e)(d_j-e)+e^2.
If either support is full, the full-clique lemma gives a complete attachment to the other, nonfull support. No double is assigned to a full row. Otherwise d_i,d_j>=e, so the assigned miss is <=e+sqrt((a-e)^2+e^2)<=X. The final inequality follows from monotonicity on [0,E] (or the decreasing difference (X-a)(X+a-2e)-e^2). For a specific alternate support j, the assigned miss is <=2e+sqrt(d_j(d_i-e)): use sqrt(u+e^2)<=sqrt(u)+e.

Write O_i for assigned doubles, o_i=mass O_i, G_i=C_i union O_i, m_i=missing pair mass in G_i, s_i=m_i+d_i-o_i. The quota gives s_i>=0, and sum(m_i-s_i)=e>0. Also m_i<=X o_i+o_i^2/2. Hence o_i(1-X-o_i/2)<=d_i<=a. Concavity on [O,B] and the two strict endpoint checks (or O=B) imply o_i<=O. Sum m_i<=M.

Route each missing pair of G_i to an alternate support j of its double endpoint(s). Define w_j(v)=1-x_j(v) for v outside C_j. There is a possible j for which w_j(v)+w_j(v')>=2t. If the alternate support is unique, its common miss list is empty by the pivot exchange, giving the stronger 1+d_j-e. Otherwise two common miss lists are completely joined by the analogous three-pivot exchange. Failure at both j,k would force their product larger than (d_j+1-E-2t)(d_k+1-E-2t)>=d_jd_k+E+E^2, contradicting the clique-crossing quota E(C_j,C_k)<=d_jd_k+e+e^2.

Let c_ij be mass sent i->j and c_j=sum_i c_ij. Some row is overloaded c_j>s_j by the exact identity. Fix receiver j. Use endpoint weights f_v=e*n(v)/beta where n(v) counts all incident missing pairs routed to j. A double has incidence mass <=o_i+X; a private vertex <=o_i; thus 0<=f_v<=1. Adding exterior vertices to G_j independently with probability xi f_v gives, by averaging the subset quota and charging all edges to O_j and within the new points as missing,
 s_j >= 2 xi tau U - 2 xi^2 U^2, U=c_j/beta, 0<=xi<=1.
Each pair contributes at least 2t to its endpoint w_j sum. If 0<c_j<=N, this implies s_j>=c_j: for U<=tau/2 use xi=1; if beta<=tau, 2tau-2U>=beta, otherwise U<=tau-beta/2 by the definition of N. For U>=tau/2 use xi=tau/(2U); this yields tau^2/2>=N>=c_j. It remains to show c_j<=C.

For each active sender i define X_ij as the maximum assigned miss in C_i among its doubles with alternate support j. Distinguish private/double pairs (P) and double/double pairs (Q). A routed P pair has sum of contact masses into C_j at least 1-d_j>=Z; a Q pair at least 2(t-d_j)>=A. Use theta_i=o_i/A+X_ij/Z, lambda=1/(theta_i A), nu=1/(theta_i Z). At a double, weighted Q/P incidence <=lambda o_i+nu X_ij=1; at a private point <=nu o_i<=1 because A<=Z. Counting contacts gives
 c_ij <=theta_i E(G_i,C_j)
      <=theta_i [B_ij+e(1+o_i+e)],
 B_ij=m_i+d_j(d_i-o_i)=(1-d_j)m_i+d_j s_i>=0.
The second inequality is the exact quota on G_i union C_j, expanded and weakened by dropping negative terms. Since d_j<=a<=X+O/2, summing over active senders gives
 sum B_ij <= (X+O/2-d_j) sum o_i +d_j sum d_i <= M.
Also theta_i<=theta. For n active senders, all have d_i>=e and sum d_i<=B, so by Cauchy-Schwarz, with v=en in [0,B],
 e sum X_ij <= 2e v + sqrt(a e v(B-v))
            <= B(e+sqrt(e^2+a e/4)) <= B(E+S).
The middle inequality is the maximum of e B+e B x+(B/2)sqrt(ae)*sqrt(1-x^2), -1<=x<=1. Thus
 e sum theta_i <= B(E/A+(E+S)/Z).
It follows that c_j <= theta M+(1+O+E)B(E/A+(E+S)/Z). The trivial bound c_j<=M also holds. This proves c_j<=C<=N and contradicts overload.

## Three explicit instances (exact rational checks)

E=1/998 and t=0.4836 throughout.
- B=1.002, a=.108, X=.108005, O=.130645, S=.005297: C=.060753122..., N=.062288616... . In every original reduced hypothetical counterexample r>=999, d_max>.108 in units of r-1.
- B=.6, a=.126, X=.126005, O=.158547, S=.005707: C=.051376282..., N=.052829726... . In a reduced core with eD<=.6, d_max>.126.
- B=a=.194, X=.194004, O=.194, S=.007043: C=.035212933..., N=.037092406... . A reduced core with eD<=.194 is impossible, since every d_i<=e(D-1)<.194.

For f>2(r+1)/5, full-row deletion is valid. In the case t>=f (here t denotes absorbed count, not the threshold above), eD'<=.6 exactly because 5f>=2r+3. This yields the second bound after absorption. Under the same deletion hypothesis, absorbing enough doubles to leave D'<=.194(r-1) is impossible by the third bound. For r=999 this eliminates D'<=193; if D<=999, at most 805 can be absorbed in that case (D'>=194). Neither the seed of three deficits nor the terminal global selector is yet proved at 999.

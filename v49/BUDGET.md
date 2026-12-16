# V49B — total-budget product and separate ownership bounds

Status: written refinement of V49, exact interval tests, not a global cutoff. Same graph hypotheses as V49. Full graph formalization remains outstanding.

Assume total normalized double mass <=B=.315. Every d_i<=B, and any two different labels satisfy d_i+d_j<=B. Use X=.157504 rather than the previous X>=a=B. For positive deficits, the shifted inequality and AM-GM give
 (x_i-e)(x_j-e)<=(d_i-e)(d_j-e)+e²<=(B/2-e)²+e².
The rational comparisons X>=B/2>E and (X-E)²>=(B/2-E)²+E² ensure the assigned miss <=X, uniformly in e<=E=1/997. For full supports the previous complete-attachment argument applies. For a fixed recipient of deficit d, the assigned miss of a double with that alternate is bounded by x(d)=min(X,E+sqrt(d(B-d))), because the other support has deficit <=B-d. The bound 2e+sqrt(d(d_i-e)) for summing rounding terms remains valid.

Every owned mass o_i<=B and o_i(1-X-o_i/2)<=d_i. For any upper bound L on d_i define
 U_0=B,
 U_{k+1}=min(U_k, ceil(10^9 L/(1-X-U_k/2))/10^9).
All denominators are positive, and by induction o_i<=U_k. Write U(L)=U_5. For a receiver of deficit d, o<=U(d); all exterior senders have o_i<=U(B-d). Put O_s=U(B-d), c_s=(X+O_s/2)/(1-X-O_s/2). Then m_i<=c_s*d_i for every exterior sender.

In the contact inequality of V49, B_ij=m_i+d(d_i-o_i) remains nonnegative. If d<=X+O_s/2, then B_ij<=c_s*(1-d)*d_i by the previous calculation. Otherwise the coefficient of o_i is negative, so B_ij<=d*d_i. Thus
 sum B_ij <= max(d,c_s*(1-d))*(B-d).
All remaining V49 inequalities hold with O_s,c_s in the sender bounds, and U(d) in the receiver bound. In particular with P(d)=sqrt(d²+E), A=1-d-E-P(d), Z=1-d, we have
 c_j<=C(d)=min(c_s*(B-d),
   (O_s/A+x(d)/Z)*max(d,c_s*(1-d))*(B-d)
   +(1+O_s+E)*(B-d)*(E/A+(E+sqrt(E²+dE/4))/Z)),
 tau >= (1+d-E-P(d))/2-U(d),
 beta <= O_s+x(d).
On [lo,hi], bound O_s by U(B-lo), own mass by U(hi), and the root for x by sqrt(hi*(B-lo)). Bound the first max factor by max(hi,c_s*(1-lo)). With the same directed interval arithmetic as V49, 256 exact tests prove tau>0, 0<A<=Z, and C<N(tau,beta) everywhere. Hence no such positive-excess frame exists.

Consequences at r=998: D>0.315*997, hence D>=315, replacing V49's 233 and V47B's 195. Combining with V49's b0=110 gives 791(g-1)>=107675, hence g>=138 good critical colours and at least 107950 full components. The all-colour intersection and packing conditions still do not force a contradiction for every configuration. No uniform cutoff has been proved.

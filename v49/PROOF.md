# V49 — receiver-dependent deficit rebates and sharper critical-colour budgets at 998

Status: written graph proof using the earlier routing lemmas, plus exact rational interval certificates. This is not a uniform cutoff. Full graph formalization remains outstanding. The receiver-exclusion principle is also used in Sneiderman's cutoff 1760 (catalogue PR #921, release https://github.com/Robby955/erdos-617-fixed-cases/releases/tag/cutoff-1760); our calculation uses the V41/V45 single-receiver weighting and the sharper shifted common-miss threshold. No priority claim.

## 1. Conditional routing theorem

Take a two-support frame with r>=998, h independent pivots, hr+1 vertices, independence <=h, private cliques of size r-b_i, full-clique outside degree cap one, and the original foreign-colour subset quota. The latter is preserved by critical partial colouring. Put e=1/(r-1), E=1/997, d_i=e*b_i, and use e² as unordered pair mass. Assume the total mass of doubles eD<=B and all d_i<=a, where E<a<1. The count identity is sum d_i=e(D-1)<B. No assumption D<=r is made. We show a contradiction for each certified pair (B,a).

Assign each double to a supported clique it misses least. Define o_i as owned mass, m_i as internal missing mass of the enlarged row G_i, and s_i=m_i+d_i-o_i. Then s_i>=0 and sum(m_i-s_i)=e>0 by the quota. If a double has a full support, the full-clique exchange argument from V41 makes its attachment to the other support complete, so it is never assigned to a full row. If both supports have positive deficits, the shifted inequality gives
  (x_i-e)(x_j-e)<=(d_i-e)(d_j-e)+e².
Consequently the assigned miss is <=X for a certified X>=a with (X-E)²>=(a-E)²+E² (the difference is decreasing in e). For a specific alternate support j, of deficit d, the assigned miss is also <=e+sqrt(a*d) when both deficits are positive: (d_i-e)(d-e)+e²<=d_i*d since d_i,d>=e. If either support is full the assigned miss is zero. Thus use x(d)=min(X,E+sqrt(a*d)). For rounding sums we also have the V41 bound 2e+sqrt(d(d_i-e)) for a positive-deficit sender; it follows by bounding sqrt((d_i-e)(d-e)+e²) by sqrt(d(d_i-e))+e for positive d, and by the full-support argument if d=0.

We have m_i<=(X+o_i/2)o_i and o_i(1-X-o_i/2)<=d_i. Either O=B or the endpoint checks O(1-X-O/2)>a and B(1-X-B/2)>a give o_i<=O by concavity. Let den=1-X-O/2>0 and c0=(X+O/2)/den. Then o_i<=d_i/den and m_i<=c0*d_i.

## 2. Destination-specific threshold

For a missing pair in G_i, its alternate support labels number one or two. In the first case its common missed list at that label is empty by the pivot exchange. In the second the two common missed lists are completely joined. For two positive-deficit destination cliques the exact quota gives crossing mass <=(d_j-e)(d_k-e)+e. The same quota formula holds if either is full; in all cases this is <=d_j*d_k+E, since if one deficit is zero and the other is positive it is <=e, and if both are zero it equals e+e². Handle the latter case directly: both double endpoints with full alternate supports are complete to their assigned clique, and any two such endpoints assigned to the same row are adjacent by the full-clique exchange lemma in V41. Hence they do not form a missing pair. For one full destination and one positive destination the bound <=e is valid. For the remaining pairs of destinations choose P(d)=sqrt(d²+E). Cauchy-Schwarz gives P(d_j)P(d_k)>=d_j*d_k+E. Thus some destination j has common missed mass <=P(d_j). Route once to such a recipient.

With w_j(v)=1-missedMass(v,C_j), every routed pair has endpoint sum >=1+d_j-E-P(d_j). Fix j, d=d_j, and o=o_j. The total incoming mass c_j and reserve satisfy
  s_j >= 2xi*tau*c_j/beta -2xi²*(c_j/beta)², 0<=xi<=1,
where tau=(1+d-E-P(d))/2-o and beta=O+x(d).
Indeed, at an external endpoint which is a double with alternate j, its missing incidence mass is <=o_i+x(d). At any other endpoint all pairs routed to j have another endpoint which is an owned double with alternate j, giving incidence <=o_i. Thus beta bounds every incidence. Apply the independent endpoint sampling of V41B to the quota. For tau>0 it gives s_j>=c_j whenever c_j<=N(tau,beta)=(tau²-max(0,beta-tau)²)/2. This elementary implication is proved in V41B.

## 3. Exact receiver rebate and contact charge

Put A=1-d-E-P(d)>0, Z=1-d>=A. A routed private/double pair has a unique alternate, so its sum of contact masses into C_j is >=Z. A double/double pair has contact sum >=A by section 2. For each active sender i let X_ij be the maximum assigned miss among its doubles with alternate j (bounded by x(d) and by 2e+sqrt(d(d_i-e))). Let theta_i=o_i/A+X_ij/Z. The two-type weights 1/(theta_i*A), 1/(theta_i*Z) bound total weighted incidence by one at every endpoint: a double with alternate j has at most o_i double-neighbours and X_ij private missing mass; all other endpoints have at most o_i incident missing mass. Counting contact degrees yields
 c_ij <=theta_i E(G_i,C_j)
      <=theta_i [B_ij+e(1+o_i+e)],
 B_ij=m_i+d(d_i-o_i)=(1-d)m_i+d*s_i>=0.
The second inequality is the exact quota on G_i union C_j with nonpositive terms dropped.

Since d<=a<=X+O/2, using o_i<=d_i/den gives
 B_ij <=(X+O/2-d)o_i+d*d_i <=c0*(1-d)*d_i.
A sender cannot be its own receiver, so sum over senders d_i<=B-d. Therefore
 sum B_ij <=c0*(1-d)*(B-d),
 theta_i<=O/A+x(d)/Z.
For n active senders let v=en<=B-d, since all have positive deficits. Cauchy-Schwarz yields
 e sum X_ij <=2e*v+sqrt(d*e*v*(B-d-v))
             <=(B-d)*(e+sqrt(e²+d*e/4)).
The last inequality follows by writing 2v/(B-d)-1 in [-1,1] and applying Cauchy-Schwarz to the two terms. Hence
 e sum theta_i <=(B-d)*(E/A+(E+sqrt(E²+d*E/4))/Z).
Together with the trivial c_j<=sum_{i!=j}m_i<=c0*(B-d), we have the exact envelope
 C(d)=min(c0*(B-d),
   (O/A+x(d)/Z)*c0*(1-d)*(B-d)
   +(1+O+E)*(B-d)*(E/A+(E+sqrt(E²+d*E/4))/Z)).
Use tau(d)=(1+d-E-P(d))/2-min(O,d/den) as a lower bound for tau. The exact certificate verifies tau(d)>0 and C(d)<N(tau(d),O+x(d)) for all d in [0,a]. Thus every receiver is paid; summing contradicts sum(m_i-s_i)=e. This proves the conditional routing theorem using the inherited graph arguments.

## 4. Exact interval checks and consequences

For d in [lo,hi], upper-bound roots at hi, use A=1-hi-E-P(hi), Z=1-hi, upper-bound x(d) at hi, use lower bound (1+lo-E-P(hi))/2-min(O,hi/den) on tau, and B-lo,1-lo for the budget factors. Root witnesses are rounded upward to 1e-9 and checked exactly. Each of three parameter sets is certified on 256 intervals:
 B=1.002,a=.1135,X=.113505,O=.1391;
 B=1.112,a=.1095,X=.109505,O=.133;
 B=.233,a=.233,X=.233003,O=.233.
The first strengthens max deficit for D<=r; the second strengthens the all-colour argument of V47B; the third rules out D<=.233(r-1), since every d_i<B. All are uniform in r>=998.

Apply V47B's critical-component normalization, in the same partial colouring. For any foreign full component anchor, b0=floor(.1095(r-1))+1 is a lower bound on max deficit when D<=1.112(r-1). The inequality f>=r+b0-D is automatic for larger D because 1.112(r-1)>=r+b0-1 for r>=998. A nongood critical colour has at most two full private rows, hence D>=r+b0-2. Every good colour's residue has D>=d0=floor(.233(r-1))+1. Summing the foreign D's over a full component of a good colour gives
 (g-1)*(r+b0-2-d0)>=(b0-2)*(r-1)-1.
At r=998, b0=110, d0=233, so 873(g-1)>=107675, i.e. g>=125. The total number of full components is at least b0*(r-1)-1-2(r-g)+c_i >=107924, where c_i>=1 for the chosen anchor colour. These improve V47B's 115 and 102919. Combined with V48, the packing inequalities still do not guarantee sufficiently many components in a single foreign colour for the required small-D least-colour normalization. No exhaustiveness theorem or global cutoff is obtained.

## 5. Submission gate

The latest catalogue claim is 1760* (PR #921), not 1900*. The exact arithmetic for this note is independently replayable. None of the Lean files in this branch asserts a full graph theorem at 998. No new global cutoff claim should be submitted to Tao.

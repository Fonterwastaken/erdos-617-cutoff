# V63 — receiver-specific two-budget payment and low-miss group capacity

**Status: strengthened conditional exclusions, not a global cutoff.** This note uses the original two-support frame, hereditary nonedge quota and pivot exchange of Tilley (DOI 10.5281/zenodo.25251931), V49's contact rebate and V53's routing, V56 balanced rank-two rigidity, V57's parallel-group quota, and V62's common payment theorem. The graph-to-inequality arguments remain written deductions, not a complete kernel proof. No priority claim.

V62's corrected combined CI passed (49788534304). The optimization ledger on 16 Dec 2026 lists the author-reported 1760* result of Sneiderman (15 Dec 2026): https://teorth.github.io/optimizationproblems/constants/101a.html . The asterisk is significant; no independent verification of the full 1760 proof is asserted here.

## 1. Pay a light receiver without requiring every heavy row to be small

Use V62's frame and normalization: R=r-1>=997, e=1/R<=E=1/997, sum d_i<=1, sum o_i<=B=1.002, positive deficits, no full r-clique, all supports of size one or two. The row missing count m_i and reserve s_i satisfy s_i=m_i+d_i-o_i>=0 and sum s_i=sum m_i-e. A fixed minimum-miss assignment and the V62 common-miss routing are used throughout.

Let a=.047, d_i<=A for every label, and let X>=E+sqrt(a*A), O be a valid light-owner bound from V62 (o_i<=O). Write den=1-X-O/2>0, c0=(X+O/2)/den. Then every light row has m_i<=c0*d_i. Every double whose support includes a light label has assigned miss <=X. For a double with both supports light, the stronger bound is x0=.047012 by the shifted product inequality.

Fix a light recipient j. Split incoming missing pairs by the type of the sender. A light sender's pair routed to j contains a light-light double with alternate j; its assigned miss is at most x0. Therefore the incident mass is at most beta_LL=O+x0 (the other endpoint, even if a mixed double, has at most o_i relevant partners unless itself has alternate j).

Use V49's two-type contact bound for the light senders only. Put P=.057, A0=1-a-E-P, Z0=1-a, Sr=.00358, so Sr^2>=E^2+aE/4. The sum of light-origin incoming masses satisfies
  c_LL <= C_LL = min(c0*B,
      (O/A0+x0/Z0)*c0*B + (1+O+E)*B*(E/A0+(E+Sr)/Z0)).
Indeed V49 gives c_ij<=theta_i[B_ij+e(1+o_i+e)], B_ij<=c0*(1-d_j)*d_i, and theta_i<=O/A0+x0/Z0. Sum only over active light senders, use their total deficit <=B, and use V49's exact rounding sum bound with d_j<=a. The inequality for B_ij is applicable because a<=X+O/2 for all certified rows. No bound on the number of light-light groups or their degree pattern is needed.

For a heavy sender let its total ownership mass be <=U. All its doubles with alternate j have assigned miss <=X, so beta_HL=U+X bounds every endpoint's incidence. Define Q_j to be the total ownership mass of heavy-owned doubles with alternate j (not all mixed doubles). Every heavy-origin pair routed to j has at least one such endpoint. Thus c_HL<=beta_HL*Q_j. This count can overcount a pair, which is safe for the upper bound. In fact for each sender with group mass q_ij the bound improves to q_ij*(o_i+X-3*q_ij/4): cross pairs with other owned doubles contribute at most q_ij*(o_i-q_ij), the group's missing graph is triangle-free and contributes at most q_ij^2/4, and private misses at most X*q_ij. The table conservatively uses the simpler linear cap.

The sender classes are disjoint, so V62's two-denominator sampling applies with
  tau_j >= (1-E-P)/2-O > .4709-O=t_L.
If Q_j<=Q_L, the following three corner checks suffice for s_j>=c_LL+c_HL:
  F(t_L,C_LL/beta_LL)>=C_LL;
  F(t_L,Q_L)>=beta_HL*Q_L;
  F(t_L,C_LL/beta_LL+Q_L)>=C_LL+beta_HL*Q_L,
where F(t,z)=2*t*min(z,t/2)-2*min(z,t/2)^2.
This removes the V62 condition U+X<=K for light recipients. Large heavy rows are allowed when their incoming groups at each light destination have controlled mass. No assumption on the low, middle or high alternate misses occurs here.

## 2. Heavy recipients and senders need not share the same ownership cap

For each heavy receiver j that has ANY exterior owned double with alternate j, require o_j<=V_r. A heavy receiver with no such double receives no routed pair at all and uses only s_j>=0, whatever its ownership.

For heavy senders with ANY owned heavy-heavy double require o_i<=V_s. This condition is NOT imposed on heavy rows that send only to light labels. For a heavy receiver every heavy-origin routed pair contains a heavy-heavy double, so beta_HH=V_s+Y with Y=A+.00001 bounds the incidence on each relevant endpoint. Here (Y-E)^2>=(A-E)^2+E^2 is checked. Light-origin incidence is bounded by beta_LH=O+X as in V62. Put
  C_LH=(X+O/2)*L, C_HH=beta_HH*Q_H.
For each heavy receiver require the active light-sender ownership mass <=L OR its light-owned mixed alternate mass <=C_LH/beta_LH; and require its heavy-owned heavy-heavy alternate mass <=Q_H. The V62 proof gives incoming bounds c_LH<=C_LH and c_HH<=C_HH.

Apply the same sampling with t_H=.494-V_r, and the three rectangle corner tests at (C_LH/beta_LH,Q_H). The heavy receiver is paid. Combining both recipient types pays every pair and contradicts sum s_i=sum m_i-e.

This uses one consistent routing and assignment. It permits arbitrary LL/LH/HH support types, arbitrary miss thresholds, and large heavy rows without incoming heavy charges; it is not an exhaustive cover theorem.

## 3. Eight exact families

All quantities normalized by R. A,X,O as above, U is the heavy-owner cap for light reception, Vr is the ownership cap for heavy receivers with incoming possibilities, Vs is the cap for heavy senders with HH ownership, QL is the per-light-receiver mass of heavy-owned mixed alternates. L,QH are per-heavy-receiver resource caps.

 A      X      O      U      Vr     Vs     L      QH     QL
 .20    .098   .054   .55    .22    .22    .20    .025   .080
 .25    .110   .055   .55    .22    .22    .20    .020   .075
 .30    .120   .056   .50    .20    .20    .20    .027   .090
 .35    .130   .056   .50    .18    .18    .20    .031   .085
 .40    .139   .057   .55    .17    .17    .20    .032   .060
 .45    .147   .058   .55    .14    .14    .20    .035   .055
 .50    .155   .058   .60    .12    .12    .20    .037   .030
 .60    .170   .060   .60    .10    .10    .15    .020   .020

Each has six strictly positive corner margins, and exact root and ownership comparisons. Note the trade-off: the larger U does NOT imply that every configuration meeting the former V62 U cap meets the new light-group caps. The two sufficient theorems are complementary. These are quantitative exclusion families, not an estimate of the fraction of all possible graphs eliminated.

## 4. Derive a group cap instead of assuming it: a new low-cost family

Suppose now that there are NO heavy-heavy doubles, and under the minimum-miss assignment every mixed double is owned heavy (ties may be settled this way if possible). Arbitrary light-light doubles are allowed. Then no heavy recipient has any incoming possibility, so section 2 is automatic.

Assume additionally that every mixed double misses at most zR points in its light private clique. For a heavy owner i and a light alternate j, let w be the count of such doubles. Their misses into i are at most min(X,z)R (minimum-miss assignment), and their misses into j at most zR. The exact V57 parallel-group quota, with E(C_i,C_j)>=0 and Mantel's upper bound floor(w²/4) for missing pairs inside the group, gives
  R*(1-z-min(X,z))*w <= (b_i-1)*(b_j-1)+R+w²/4.
By local rank-two positive excess and balanced rigidity (V47/V56), in a no-full-clique residue w<=b_i+b_j-1. Thus q_ij=w/R satisfies
  q_ij*Delta <= d_i*d_j+E,
  Delta=1-z-min(X,z)-(A+a)/4,
provided Delta>0. The same bound holds for every selected subset of low-miss doubles from a group, even if other doubles in the group have higher cost. It is not necessary to assume the group itself is small.

For a light receiver j, sum over its heavy owners i. By the V53 concentration/rank bridge there are at most 17 heavy labels when the total deficit is <=1. Consequently
  Q_j*Delta <= d_j*sum_i d_i+17*E <= a+17*E,
so Q_j <= Q_L=(a+17*E)/Delta. This is a conservative uniform bound; fewer actual heavy labels or a smaller actual d_j improves it.

In this no-HH family, ALL owned doubles have assigned miss <=X. Therefore the global ownership cap U follows from the same quota o_i*(1-X-o_i/2)<=d_i<=A and the endpoint comparisons U*(1-X-U/2)>A and B*(1-X-B/2)>A. No additional heavy-owner cap needs to be assumed.

These comparisons and the light rectangle tests certify the following four uniform exclusion theorems. All have the explicit mixed-ownership and no-HH premises above, the light threshold .047 and the inherited local graph assumptions; only A and z vary:
 A      X      O      U       maximum light miss z
 .20    .098   .054   .270    .460
 .25    .110   .055   .360    .320
 .30    .120   .056   .465    .160
 .32    .124   .056   .530    .080
Here Q_L is derived, not a premise. The proof covers arbitrary LL groups and arbitrarily many light labels. Unlike V61C, no positive lower bound on mixed alternate misses is required. It does NOT prove that all mixed doubles are owned heavy, nor handle HH ownership or arbitrary mixtures of low and high costs without additional bounds.

## 5. Formalization and scope

The exact verifier checks the eight families and the four low-cost exclusion certificates with fractions. Lean checks the scalar group-cap deduction, the aggregate cap arithmetic, ownership concavity, and the twelve sufficient parameter predicates. V62's boxPayment is reused as a proved scalar theorem. No complete graph-level proof of V49, V53, V56 or the universal terminal statement is asserted by these predicates.

The remaining fundamental gap is now quantitative: the known graph inequalities do not imply that every frame satisfies either the V62 conditions or one of these V63 conditions (including the low-cost family). Large rows with HH ownership or incoming heavy charges, large mixed groups, and arbitrary middle/high mixtures remain. We have not proved the needed exhaustive alternative. No global 998 theorem, Comparator proof or new claim to Tao is justified.

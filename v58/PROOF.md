# V58 — exact saturation in a minimal excess core and quantitative light-block rigidity

Status: partial results; no uniform cutoff of 998. Uses the original hereditary nonedge quota and the two-support frame of Tilley (DOI 10.5281/zenodo.25251931), V49's receiver-dependent routing estimate, and the V56/V57 Hall and local-rank arguments. The quantitative routing theorem and local rank remain written graph deductions, not complete kernel proofs. No priority claim.

## 1. Minimal positive-support core: eliminate the underfill obstruction

In the two-support frame with D<=r and positive excess, write B_I=sum_{i in I} b_i and D_I for the doubles supported entirely in I. Choose an inclusion-minimal nonempty I with D_I>B_I. Keep the private cliques of I and any B_I+1 such doubles. This is an induced original graph on |I|r+1 vertices with independence <=|I|, by adjoining the untouched pivots in the original frame. The hereditary quota, clique cap, and support structure are preserved. For every proper label subset J of this new core, D_J<=B_J; trimming doubles only decreases D_J. Also the new total D<=r. If the starting residue has no full r-clique, neither does this induced core.

Select any label p in the new core. Increase its capacity by one, and keep every other capacity at b_i. For any label subset J, its internal double count is at most its new capacity: for proper J use minimality, and for the entire core use D=B+1. Hall's theorem (V56) gives an injection from doubles into the slots of their supports. Because the number of slots equals the number of doubles, the injection is onto. Thus each private clique plus its owners has EXACTLY r vertices except the row p, which has r+1. This is a genuine cardinality statement, independent of edge costs. The formal theorem saturatedAllocation establishes precisely this bijection under the displayed proper-subset and total-count hypotheses.

Using the V53 concentration and rank bridge, choose the heavy labels by d_i>.047 where d_i=b_i/(r-1). There is at least one heavy label (otherwise the three largest sum to <=.141), and at most 17. Choose p heavy. Now every light row is saturated, and every double with both supports light necessarily belongs to a light row, while every vertex outside the light rows has at least one heavy support. The complement Y of the enlarged light rows has exactly Kr+1 vertices, K=number of heavy labels. No deletions are required in THIS selector route. There is no need to prove a transversal bound on all underfilled rows. This removes one obstacle of V56, but the Hall allocation is not guaranteed to have low missing-pair cost.

## 2. A concrete sufficient cost bound for the saturated route

At r>=998, if each saturated light row has at most (18/25)*(r-1) missing pairs, the selector succeeds. Indeed the quota on the row together with an independent minimal heavy-Hall-deficient family T of size <=18 gives a private missed list of size
  L_i >= r-b_i-m_i-171.
Use b_i<=.047*(r-1) and m_i<=.72*(r-1). Then L_i>=.233*(r-1)-170 > .057*(r-1), since .176*997>170. For any two light rows with positive integer deficits, the cross-edge bound is at most
  (b_i-1)(b_j-1)+r-1 <= .047²*(r-1)²+(r-1)
                         < .057²*(r-1)²
because (.057²-.047²)*997>1. Both lists are therefore nonempty and their product exceeds the cross-edge count. Hall compression requires at most two represented light labels. Choose compatible representatives and add untouched pivots, contradiction as in V56. The local positive-rank theorem V47 forces the starting independent (K+1)-set in Y. This gives a precise sufficient terminal theorem in a minimal positive core, with only the costed saturation obligation left. All graph deductions depend on the inherited local theorem. We have not proved that such a cheap saturated orientation always exists.

## 3. Quantitative rigidity for EVERY light-only block

Let J be any nonempty subset of labels with 0<d_i<=a=.047. Retain all its private cliques and all its internal doubles. Write t_J=B_J-D_J in INTEGER units, and assume as in the original bounded-double frame D_J<=r. In this block, assign each double to a supported row of minimum missed count. Define m_i to be the missing-pair count of the enlarged row multiplied by e², o_i the assigned double count multiplied by e, and s_i=m_i+d_i-o_i, where e=1/(r-1). The quota gives s_i>=0. As in V49 route each missing pair once to an alternate support, and let c_i be its incoming pair mass. We prove the strictly quantitative bound
  s_i > (123/20)*c_i if c_i>0; s_i>=0 otherwise.

The proof of V49 applies even to this block of size |J|r-t_J: positivity of the original surplus was used only in its last summation. The frame has its original independent pivots, the clique cap and hereditary quota. All deficits here are positive, so no full-support exception is needed. Use E=1/997, B=1.002, X=.047012, O=.052. The same shifted-miss and ownership endpoint comparisons hold. For a receiver of deficit d, the V49 notation is
  den=1-X-O/2, c0=(X+O/2)/den,
  P=sqrt(d²+E), Z=1-d, A=1-d-E-P,
  x=min(X,E+sqrt(a*d)),
  tau=(1+d-E-P)/2-min(O,d/den), beta=O+x,
  C=min(c0*(B-d),
       (O/A+x/Z)*c0*(1-d)*(B-d)
       +(1+O+E)*(B-d)*(E/A+(E+sqrt(E²+dE/4))/Z)).
The incoming charge is at most C, and the independent endpoint sampling inequality with xi=1 is
  s_i >= 2*tau*(c_i/beta)-2*(c_i/beta)^2.
For each of 128 equal intervals covering d in [0,a], choose upper bounds on P,x and the rounding root at its upper endpoint, lower A,Z,tau as in V49, and upper C using the lower endpoint in its remaining decreasing factors. Use the resulting fixed beta as the sampling denominator, valid for every receiver in the interval. The exact checker proves
  2*tau*beta - 2*C > (123/20)*beta².
For c_i>0, dividing by beta² and multiplying by c_i in the sampling inequality proves the claim. A zero charge uses s_i>=0.

Since sum c_i=sum m_i and sum s_i=sum m_i+e*t_J, summing gives
  sum m_i <= (20/103)*e*t_J,
with strict inequality if sum m_i>0. Equivalently, if M_J denotes the INTEGER total number of missing pairs of the enlarged rows under the minimum-miss assignment,
  103 M_J <= 20 (r-1) t_J.
In particular t_J>=0, and a zero-slack block partitions into full r-cliques. In a no-full-clique residue every nonempty light block thus has t_J>0. This quantitatively strengthens V56's strict capacity result; the proof uses the same inherited graph lemmas rather than a new independent full proof.

## 4. Consequences and limitations

If t_J<=5 then M_J <= (100/103)*(r-1)<r-1. Any overfull row would contain r+1 vertices with at least r-1 missing pairs by the quota, impossible. Therefore the minimum-miss assignment itself has no overfull rows in such a light block. This guarantees low-cost capacity for all light blocks of slack at most five, not just for isolated support pairs.

If t_J<=3, then M_J <= (60/103)*(r-1)<.72*(r-1). All saturated rows of that assignment satisfy the sufficient list bound from section 2. Unsaturated rows can still require additional work, and filling their slots with mixed doubles can increase costs. Do not infer the existence of a globally cheap saturated orientation from this result.

Further, in a residue without any full r-clique, for each row let integer deficit after assignment be t_i=b_i-owned_i and integer missing count M_i. If t_i>=1 then t_i+M_i>=1. If t_i=0 then M_i>=1, since the row is not a full clique. If t_i<0 the quota gives M_i>=(r-1)*(-t_i), again t_i+M_i>=1. Summing yields |J|<=t_J+M_J, and hence
  103 |J| <= (20(r-1)+103)t_J.
This is a new size-dependent necessary slack inequality for every light support subset.

The universal cheap saturation statement remains unproved. In particular V58 does not bound the extra cost of assigning mixed doubles to fill light rows, or of reorienting light-light doubles to reach exact saturation. The V57 alternative (block augmentation and a transversal bound) also remains open. No uniform theorem at 998 or Comparator proof is available, so no new record claim should be submitted to Tao.

## 5. Formalization scope

V57 poolCost failed because the iff was passed directly to nlinarith. The corrected module explicitly proves both directions. V58 adds the finite saturated-allocation theorem (bijective slot assignment), exact reserve multiplication and summed rigidity arithmetic, and the scalar interval checks. These are formal conditional interfaces; no theorem asserting the complete original balanced-colouring result at 998 is included.

## 6. V58B — a quantitative boundary theorem for cheap Hall cuts

This extends section 3 to a light block with selected boundary doubles. It connects capacity with actual assigned misses without claiming universal costed saturation.

Take any nonempty light label set J, with t=B_J-D_J. Include every internal double, assigned to its minimum-miss support in J. In addition choose F distinct doubles having exactly one support in J, and assign each to that support, **provided its actual missed mass into the supported private clique is <=X=.047012**. The total included double count is <=r. These are owners in rows indexed by J; no vertex is assigned twice. For every row, the same quota gives o(1-X-o/2)<=d<=a, hence o<=O=.052. The original graph supplies all pivot exchanges.

Partition missing pairs within these enlarged rows into two classes. If a pair has any selected boundary double as an endpoint, count it as an external pair (no routing condition on its outside support). Otherwise route it once to a light alternate inside J by V49. Write c_ext and c_int for the total normalized pair masses in the two classes, so sum m_i=c_ext+c_int. All internal receiver arguments of section 3 remain valid: the routing and common missed-list argument uses only internal doubles and private endpoints; the contact charge uses the full G_i and m_i, still bounded by X o_i+o_i²/2. For specific internal alternate j, the shifted estimate still bounds X_ij, since the double with that alternate is internal. The total mass and deficit budgets are unchanged upper bounds B=1.002. Thus sum s_i >= (123/20)c_int. Each selected boundary endpoint has missing incidence mass at most X+O (counting all other owned doubles as missing), so c_ext <= (X+O)eF.

The exact accounting identity is now sum s_i=c_int+c_ext+e(t-F), even when F>t. Combining gives
  (103/20)c_int <= e(t-F)+c_ext <= e(t-(1-X-O)F).
In particular, with 1-X-O=.900988, we obtain the necessary boundary constraint
  t >= .900988 F.
This holds for every light subset J and every chosen collection of its cheap boundary doubles; it does not depend on a saturated orientation. In integer units, 900988 F <= 1000000 t. Hence if t<=9, necessarily F<=t (otherwise F>=t+1 and .900988(t+1)>t). For arbitrary t, it implies F<=floor(1000000 t/900988).

Apply this to a restricted Hall cut for assignment of light-light doubles with cap X: every internal light-light double has at least one eligible support by the shifted minimum-miss bound, and every boundary double forced into J has miss <=X by eligibility. For any cut of slack t<=9, the necessary Hall inequality D_J+F<=B_J is now automatic. This proves that any actual obstruction to such a cheap allocation must have a cut with slack >=10. For cuts of larger slack the inequality is not strong enough to guarantee capacity; in particular this is not a proof of universal cheap allocation. Mixed doubles are covered only when their actual miss into the light endpoint is <=X. No assertion is made for arbitrary mixed doubles.

In the special case F=t (all aggregate slack filled by cheap boundary doubles), the same inequalities give
  c_int+c_ext <= (123/103)(X+O)e*t < .119 e*t.
If the resulting individual rows are saturated, and t<=6, this implies every row's integer missing cost is <.714(r-1), below the .72(r-1) sufficient threshold in section 2. This is a conditional low-cost saturation theorem. The hypotheses include actual saturation and cheap mixed ownership; they have not been established for all frames.

The Lean module now also certifies the boundary accounting inequalities and the integer threshold 9. These steps remove small-slack cuts as possible obstructions, but the general saturation/representative obligation remains. No global cutoff follows.

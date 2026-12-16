# V61 — sampled contacts, partner-specific charging and joint light reserves

**Status: partial graph theorems, not a global cutoff.** This note uses the original hereditary nonedge quota and the two-support pivot exchange from the Tilley framework, V58 light-only reserve factor, and V60 contact charging. The graph statements below have explicit hypotheses; the original reduction and full local rank proof are not yet kernel formalizations. No priority claim.

## 1. Sampled contact bound below the old half-size barrier

Write R=r-1>=997. Let L be light labels, each with integer deficit 1<=b_j<=a R. A private clique C_j has size r-b_j. For any exterior vertices of W with at least qR neighbors each in C_j, the quota for C_j together with ANY subset of W of size w gives
  f(w)=(qR+b_j-1)w-w(w-1)/2 <= R b_j.
There is no bound on |W| needed here.

Let lambda>=1 satisfy
 (lambda*q-1+min(0,lambda-lambda^2/2)*a)*997 > lambda/2,
 (q-(lambda-1)*a)*997 > 1.
Then |W|<lambda*b_j.

Proof: if |W|>=lambda*b_j, select a subset of size n=ceil(lambda*b_j), so lambda*b_j<=n<lambda*b_j+1. At w0=lambda*b_j,
 f(w0)-Rb_j = b_j[(lambda*q-1)R+(lambda-lambda^2/2)b_j-lambda/2]>0
by the first comparison, b_j<=aR and R>=997. For delta=n-w0 in [0,1),
 f(n)-f(w0)=delta[qR+b_j-1/2-w0-delta/2]>=0,
by the second comparison. This violates the quota for the selected subset. Unlike V60, q can be much smaller than .5. The proof is valid uniformly in r, including when W contains many private vertices and |W|>r.

## 2. Charge EVERY missing pair with high partners

Take a two-support frame with positive deficits, D<=r and original quotas and pivot exchange. Assign doubles to their minimum-miss supported rows. Choose a,p,z with
 (p^2-a^2)*997>1, z>p, (z^2-a)*997>2z, z*997>1.
Call a mixed double high if its missed count into its light support j is at least zR. The shifted product inequality implies the missed count at its heavy support is strictly below zR: otherwise (zR-1)^2>aR^2+1. Hence it is assigned heavy.

Choose ANY subset of these high doubles, keeping its owners and ignoring all other doubles. In each heavy row i form G_i'=C_i union its selected high owners. Define h_ij to be the selected count with heavy owner i and light alternate j, H_i=sum_j h_ij, H=sum_i H_i, g_j=max_i h_ij. Let M_i count missing pairs of G_i'.

Every missing pair in G_i' has at least one selected high endpoint. It can be charged to a contact endpoint w and a partner v that is a selected high double with light alternate j and missed count y_v into C_j, such that
  deg(w,C_j)>=y_v-pR.
There are three cases.
* Private/high: the common missed list in the unique alternate C_j is empty, by the original pivot exchange. Thus the private endpoint is adjacent to ALL y_v missed points of its high partner.
* High/high, same alternate: again their common missed list is empty; either choice of partner gives the required contact.
* High/high, different alternates j,k: their common missed lists in the two alternate cliques are completely joined. Since the cross-edge quota is <p^2 R^2, at least one common list has size <=pR. The other endpoint is then adjacent to at least y_v-pR of the partner's missed points in that clique.

The charge is injective into triples (j,w,v) (the endpoints recover the original unordered pair). Its contact endpoint can be PRIVATE or high, a crucial difference from V60. At fixed j, every charged contact has degree >=qR where q=z-p. By section 1 there are fewer than lambda*b_j such endpoints in all the heavy rows combined. Each contact in row i has at most h_ij partners, so
  M_i <= sum_j |W_j intersect G_i'| h_ij
      < lambda sum_j b_j h_ij       if H_i>0,
  sum_i M_i < lambda sum_j b_j g_j if H>0.
Zero high owners give M_i=0. The strict estimates hold because every represented light deficit is positive.

By the quota on the same induced G_i',
  R(H_i-b_i) <= M_i.
Therefore the new per-row necessary inequality is
  R(H_i-b_i) < lambda sum_j b_j h_ij <= lambda*a*R*H_i  (H_i>0).
In particular (1-lambda*a)H_i<b_i. This remains true in a mixed frame with arbitrary other doubles, since they were simply omitted. The previous V60 bound included an additional private/high cost xR H; that term is no longer needed. No Mantel bound on same-alternate pairs is needed.

## 3. Exact multilevel inequality for medium and high mixtures

Choose thresholds z_1<...<z_m with corresponding lambda_l certified by section 1 for q_l=z_l-p. Partition the selected doubles according to the greatest threshold met by their light missed count. Write h_ij,l for tier counts, H_l=sum_ij h_ij,l, and g_j,l=max_i h_ij,l.

The proof of section 2 charges every missing pair to the actual high partner v, so use the contact threshold of v's own tier even if the other endpoint is in a different tier. The same charge count gives
  M_i <= sum_l lambda_l sum_j b_j h_ij,l,
  sum_i M_i <= sum_l lambda_l sum_j b_j g_j,l,
strict for positive selected counts. Thus this is a simultaneous budget, not the application of unrelated necessary inequalities to different assignments.

If the complete frame has only selected high mixed doubles, H=D and all are assigned heavy. Summing the quota gives
  R(B_L+1) <= sum_i M_i
            < sum_l lambda_l sum_j b_j g_j,l
            <= a R sum_l lambda_l H_l.
For a single threshold this gives B_L+1<lambda*a*D. Moreover
  max_j g_j > R(B_L+1)/(lambda B_L).
Here B_L>0 follows from the existence of mixed doubles. If the residue has no full r-clique, V56 balanced rank-two rigidity gives g_j<=b_i+b_j-1 for the owner realizing g_j. Thus the dominant group's owner satisfies b_i>=g_j-b_j+1.

For arbitrary other doubles assigned heavy, put N_i=their count in row i and m_i^other=sum of their actual assigned private miss counts. Applying the quota to the full heavy row and bounding every pair touching another double gives
 R(H_i+N_i-b_i) <=
   sum_l lambda_l sum_j b_j h_ij,l + m_i^other + H_i*N_i + binom(N_i,2).
No cross-owner H*N term is needed. Under D<=r and positive deficits, m_i^other<= (R/2)*N_i by the shifted two-support product bound. This is a new necessary constraint for arbitrary mixtures, but not a sufficient contradiction for all such mixtures.

## 4. Combine with V58: pay the light rows and heavy charges from the same reserves

In the original bounded-double frame take a=.047, p=.057, and assume every mixed double is selected high (at any one certified threshold z), with no heavy-heavy doubles. Light-light doubles are allowed in arbitrary number. Use the same minimum-miss assignment: all mixed doubles own heavy rows, every light-light double owns light. Consequently the light-owned rows are exactly the V58 light-only block, and V58's factor 123/20 applies to their internal routed charges.

Write M_j for integer missing pairs of light row G_j, o_j for its integer owned count, and S_j=M_j+R(b_j-o_j) for the integer reserve. The V58 bounds give
  o_j<= b_j/den, den=1-.047012-.052/2,
  o_j-b_j<=c0*b_j, c0=(1-den)/den,
  S_j>=(123/20)c_int,j,
where c_int,j is the integer number of missing light-row pairs routed to j. The equality of units follows by multiplying the normalized reserve and pair masses by R^2. The individual inequality is inherited from V58 (strict for positive charges).

Let W_j be all heavy contact endpoints used in charging heavy-row missing pairs to j, w=|W_j|. The sample bound gives w<lambda*b_j. Apply the original quota to G_j union W_j; each contact has at least qR neighbors in C_j, which is contained in G_j. Bounding all pairs within W_j as potentially missing yields
  S_j >= (qR+b_j-o_j-1)w-w(w-1)/2
      >= K R w,
  K=q-a(c0+lambda/2)-1/(2*997).
This last inequality uses b_j<=aR, R>=997 and w<=lambda*b_j. The incoming heavy charge c_heavy,j is at most w*g_j. Therefore when g_j<=(103/123)*K*R, we have
  c_int,j <= (20/123) S_j,
  c_heavy,j <= (103/123) S_j.
The two charges are paid by the SAME reserve, without double counting. Sum over the light labels. Every missing pair, both light-row and heavy-row, has now been counted once; all heavy reserves are nonnegative by quota. This contradicts the positive-excess identity sum S_i = sum M_i - R.

We have thus proved a conditional exclusion theorem:
  all mixed doubles high, no heavy-heavy doubles, and
  every g_j <= (103/123) K R
are impossible in a positive bounded-double frame, EVEN with arbitrary light-light support groups. The group cap and the exclusion of low mixed and heavy-heavy doubles are explicit assumptions; neither follows from V53's rank bound.

For multiple tiers one can use the least common q and corresponding lambda for this joint-reserve test, while retaining the stronger tier-specific necessary count inequality of section 3. No sum of independently optimized reserves is taken.

## 5. Exact table and limits

The table in verify.py checks 20 choices of (a,p,z,lambda) uniformly for R>=997. For a=.047, p=.057 the lowest threshold is .32 (lambda=5.69), instead of V60's .56. At r=998, for pure high mixed frames the following are illustrative consequences:

 z      lambda    max B_L     min dominant group
 .32     5.69       265             176
 .36     3.87       180             260
 .40     3.18       148             316
 .45     2.66       123             378
 .50     2.30       106             438
 .60     1.85        85             546
 .70     1.56        72             648
 .82     1.32        60             768
 .90     1.19        54             854

The smaller deficit tables reach z=.25 for a=.025 and z=.17 for a=.01. These are conditional inequalities on actual groups, not claims about the existence of such frames. The exact integer cutoffs follow from B_L+1<lambda*a*998 and gmax>997(B_L+1)/(lambda B_L). The maximum B_L gives the weakest latter bound. The rank-two deduction also requires the no-full-clique residue and inherited V56.

Remaining global blockers: low mixed partners, heavy-heavy double owners, and dominant groups not paid by the joint reserve. A universal selector has not been established. V61 verifies sampled contact selection on finite sets using Nat.ceil and the subset-cardinality theorem, partner-specific algebra, count inequalities and joint reserve arithmetic. This is not a full kernel proof of the original graph theorem or of Erdős 617 at 998. No new global cutoff claim should be submitted to Tao.

## V61B follow-up
See `BAND.md`: the pure all-high .90 family is excluded on the entire finite band 998<=r<=1809 by dominant-group concentration, minimum incident counts, and 168 exact affine endpoint comparisons. This is a genuine family-level exclusion with the stated inherited graph hypotheses, not a global cutoff.

## V61C follow-up
See `DEGREE.md`: the actual light-miss deficiency budget within each .56-high group and the summed degree of all contact endpoints yield a stronger exclusion of the pure mixed .56 family throughout 998..1809, and joint payment up to group cap .65(r-1) with arbitrary light-light groups and no heavy-heavy/low mixed doubles.

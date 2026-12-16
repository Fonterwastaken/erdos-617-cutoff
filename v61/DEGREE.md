# V61C — degree-weighted partner charging: eliminate all pure mixed .56 cores

Status: written conditional graph theorems with exact rational arithmetic. This strengthens V61B from .90 to .56 on the entire band 998..1809. It also improves V61's joint light-reserve cap with arbitrary light-light doubles. It is not a global cutoff. Uses the original hereditary quota and pivot exchange, V61's sampled contacts, and the inherited V47/V56 local graph theorems.

## 1. Deficiency budget inside every high parallel group

Use R=r-1>=997, a=.047, p=.057, z=.56, q=z-p=.503, s=1-p=.943. Suppose all selected mixed doubles have missed count y_v>=zR into their light support. They are assigned heavy by V61. Let G_ij be one selected group with heavy owner i and light alternate j, and g_ij its size. Any two of its vertices with a missing edge would have a common missed point in C_j: 2zR>R>=|C_j|. This contradicts the unique-alternate pivot exchange. Hence each G_ij is a clique.

Put delta_v=1-y_v/R>=0. The quota on the induced union C_j union G_ij (both cliques) gives
  sum_{v in G_ij} y_v >= R(g_ij-b_j),
  sum_{v in G_ij} delta_v <= b_j.                   (1)
This is a simultaneous bound on all actual misses in the group. It is stronger than treating every partner at the worst .56 threshold.

Use V61's partner-specific charge: every missing pair among C_i and its selected owners has contact endpoint w and partner v in G_ij with degree d_w R into C_j, where d_w>=y_v/R-p>=q. Each charge is injective into (j,w,v). Thus for a fixed contact endpoint w in heavy row i, the number n_w of charged partners in G_ij satisfies
  n_w<=g_j=max_i g_ij,
  n_w*(s-d_w)<=b_j
by (1), even when s-d_w is negative.

For g_j>0 put t_j=max(q,s-b_j/g_j), f_j=g_j/t_j. (For g_j=0 put f_j=0, no charges.) We claim
  n_w <= f_j*d_w.                                  (2)
If d_w>=t_j use n_w<=g_j. Otherwise q<=d_w<t_j=s-b_j/g_j<=s. Since q>s/2, d_w(s-d_w)>=t_j(s-t_j). Multiplying by g_j gives b_j*t_j<=g_j*d_w*(s-d_w). Using n_w*(s-d_w)<=b_j and s-d_w>0 proves n_w*t_j<=g_j*d_w. This proves (2) with no probabilistic assumption.

## 2. Sum actual contact degrees, not the number of partners at the worst threshold

Let W_j be all heavy contact endpoints actually used for light j. Apply the V61 sampled-contact theorem with lambda=2 and q=.503 (the rational comparisons hold). Hence w_j=|W_j|<2b_j, so the integer w_j<=2b_j-1.

The quota on C_j union W_j, bounding all pairs within W_j as potentially missing, gives
  sum_{w in W_j} d_w <= b_j + w_j*(w_j+1-2b_j)/(2R) <= b_j.
Consequently the integer total heavy missing charge to j satisfies
  M_j^heavy <= f_j * sum d_w <= b_j*f_j.             (3)
For all g_j>0 we also have
  f_j <= g_j/s + b_j/(s*q),                          (4)
because t_j>=q and g_j(s-t_j)<=b_j, so g_j/t_j-g_j/s<=b_j/(s*t_j)<=b_j/(s*q).
The zero group satisfies (3) and (4) trivially. These are valid in arbitrary frames for the induced heavy rows containing only the selected .56-high owners. Other owned doubles can be omitted from this argument.

## 3. Complete family exclusion for 998<=r<=1809

Assume a minimal positive-excess, no-full-clique core, all deficits positive, D=B+1<=r, every double mixed with light miss>=.56R. All proper support subsets have internal double count <= their deficits. V47 gives h>=18 and V56 gives rank-two strict capacity g_ij<=b_i+b_j-1. Let B_L be the light deficit sum, K the heavy label count, L the light label count. All missing pairs are in heavy rows. The quota and (3) give
  R(B_L+1) <= sum_j b_j*f_j.
Since B_L>0, some f_j>R. Thus g_j>qR and g_j>R(s-b_j/g_j), implying
  g_j^2-sR*g_j+b_j R>0.
But for qR<=g_j<=.89R, the quadratic g^2-sR*g is increasing (q>s/2), and
  (.89)^2-.943*.89+.047=-.00017<0.
Since b_j<=.047R this would violate the strict inequality. Hence g_j>.89R. Its heavy owner has b_i>=g_j-b_j+1>.843R. If K>=5, adding four other heavy deficits gives >(.843+4*.047)R=1.031R>R. Thus K<=4 and L>=14.

Write H_j for total incident mixed count at light j. Minimality gives H_j>=b_j+1>=2; sum H_j=D<=r. Put b=max_j b_j, so B_L>=b+13 and b<=.047R. By (4), g_j<=H_j, sum b_j^2<=b*B_L and the same mandatory-incidence rebate as V61B,
  R(B_L+1)
    <= (1/s)*sum b_j H_j + (1/(s*q))*sum b_j^2
    <= [b(R-27)+2B_L]/s + b*B_L/(s*q).
Multiply by s*q. Since s*q*R-2q-b>0 for R>=997, replacing B_L by b+13 only weakens the necessary inequality. We obtain
  s*q*R*(b+14) <= q[b(R-25)+26]+b^2+13b.
The left-minus-right margin is
  -b^2-(.028671R+.425)b+14*s*q*R-26q.
It is decreasing for b>=0, so its minimum over 0<=b<=.047R is
  -.003556537 R^2 + 6.620631 R - 13.078.
For 997<=R<=1808 this is >=
  (6.620631-.003556537*1808)*997-13.078
   =176.762867688>0.
Contradiction. This proves the claimed all-high .56 pure mixed family exclusion, analytically on the entire band, not just at integer sample points.

The cutoff band covers the range below the previously reported 1760 result, but the proof of this family exclusion does not assume that result. The inherited local graph theorems and pivot exchange remain prerequisites, not newly formalized graph theorems here.

## 4. Stronger joint reserve when there are light-light doubles

Assume the original bounded-double frame with all mixed doubles .56-high, no heavy-heavy doubles, arbitrary light-light doubles, and g_j<=.65R for all light labels. Use V58's light-only minimum-miss assignment, so the light-row owner count o_j<=.052R and S_j>=(123/20)c_int,j in integer reserve units.

For the same actual contact set W_j, its enlarged light row quota gives
  S_j >= R*sum d_w+(b_j-o_j-1)w_j-w_j(w_j-1)/2
      >= R*sum d_w-o_j*w_j
      >= (1-.052/.503) R*sum d_w
      = (451/503) R*sum d_w,
because w_j<=2b_j-1 and sum d_w>=q w_j.

For b_j<=.047R and g_j<=.65R, f_j<=.75R. To verify: if g_j<=.75qR=.37725R, use t_j>=q. Otherwise let u=g_j/R in [.37725,.65]. The convex quadratic u^2-.75*s*u+.75*a is negative at both endpoints (-35697/400000 and -157/80000). Hence g_j^2<=.75R(s*g_j-b_j), which implies g_j/t_j<=.75R. Combining with (2) gives
  M_j^heavy <= .75R*sum d_w <= (103/123) S_j,
since .75 <= (103/123)*(451/503)=1133/1509.
V58 gives c_int,j<=(20/123) S_j. Thus the same reserve pays both charges. Summing contradicts positive excess, as in V61.

This is a genuine stronger conditional exclusion with group cap .65R (648 at r=998), even with arbitrary light-light groups. It does NOT handle low mixed partners or heavy-heavy doubles, nor prove that the remaining dominant groups with light-light doubles can always be eliminated.

## 5. Formalization

The new Lean file proves the partner-count inequality, degree-sum bound, ratio envelope, dominant-group and .65 group algebra, the analytic band contradiction, and joint reserve arithmetic. The graph-to-inequality arguments above are written proofs, with explicit inherited hypotheses. The exact verifier independently checks the coefficients and polynomial endpoint signs. No unconditional global 998 theorem or Comparator proof follows. Do not send a new global record claim.

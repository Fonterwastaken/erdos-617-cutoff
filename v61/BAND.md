# V61B — elimination of the all-high .90 mixed family on the critical finite band

Status: a complete written exclusion of ONE specified family, conditional on the inherited local positive-rank and balanced-rank-two theorems (V47/V56). It is not a uniform cutoff for all frames. Full original graph formalization remains outstanding.

## Theorem

Let 998<=r<=1809, R=r-1. Take a minimal positive-excess two-support core, as in V58, with no full r-clique, all deficits positive, total B=sum b_i<=R, D=B+1<=r, and all proper support subsets having internal double count <= their deficit sum. Assume the original balanced-colouring quota and pivot exchange, and the local positive-rank theorem through 17 and balanced rigidity at rank two. Define light by b_j<=.047R and heavy otherwise. Suppose EVERY double is mixed and its missed count into the light support is at least .90R. Then no such core exists.

Proof:

1. By V61 with a=.047, p=.057, z=.90, lambda=119/100, all doubles are assigned heavy. Write B_L for the light deficit sum (B_L>0), K for the number of heavy labels and L for the number of light labels. For each light j let H_j be its total incident double count and g_j the largest count in a single heavy owner group. The integer contact bound is
    w_j <= W(b_j) := floor((119*b_j-1)/100).
   This is exactly the largest integer strictly below lambda*b_j. The total heavy missing count satisfies
    R(B_L+1) <= M <= sum_j W(b_j) g_j <= sum_j W(b_j) H_j.
   Also, by the strict real contact bound,
    R(B_L+1) < lambda*B_L*gmax,   gmax=max_j g_j.

2. There are at most four heavy labels. Indeed let the dominant group gmax have heavy deficit b and light deficit j. By V56 rank-two balanced rigidity (and positive rank-two exclusion), gmax<=b+j-1. If K>=5 then B_L+b+4*.047R<=R, since each of the other four heavy deficits exceeds .047R. Since j<=.047R, gmax<=.859R-B_L-1. The preceding strict dominant inequality would imply
    R(B_L+1) < 1.19 B_L(.859R-B_L-1),
   or
    R+1.19 B_L^2+1.19 B_L < .02221 R B_L.
   However (B_L-25)^2>=0, R>=997 and R<=1808 give
    R+1.19 B_L^2 >= 59.5 B_L + R-743.75
    > 59.5 B_L,
   whereas .02221 R B_L<=40.15568 B_L. Contradiction. Thus K<=4. This uses only the displayed bound R<=1808, not any numerical search.

3. There are at least 14 light labels. The core contains hr+1 vertices with alpha<=h, so V47 implies h>=18. Consequently L=h-K>=14. Every light label has H_j>=b_j+1>=2: deleting that label from the minimal positive core leaves a proper subset with D-H_j<=B-b_j. Since all doubles are mixed, sum_j H_j=D<=r.

4. Put b=max_j b_j and w=W(b); choose a label attaining b. W is nondecreasing. All other light labels together have deficit B_L-b>=L-1>=13. Using H_j>=2,
    sum_j W(b_j) H_j
      <= w*r - 2*sum_{j != jmax}(w-W(b_j))
      <= w*(r-26) + 2*lambda*(B_L-b).
   Combining with step 1 and multiplying by 100 gives
    100R(B_L+1) <= 100w(R-25)+238(B_L-b).
   Because B_L-b>=13 and 100R>238, subtracting the nonnegative term (100R-238)(B_L-b-13) gives the necessary condition
    100R(b+14) <= 100w(R-25)+3094.    (*)

5. Exact affine endpoint certificate. The light bound gives 1<=b<=84. For each fixed b, set lo=max(997,ceil(1000b/47)), hi=1808, and w=floor((119b-1)/100). The margin
    m(R,b)=100R(b+14)-100w(R-25)-3094
   is affine in R. The verifier checks m(lo,b)>0 and m(hi,b)>0 for each b=1,...,84. All 168 endpoint comparisons hold, with minimum integer margin 51106. Therefore m(R,b)>0 for every real R between those endpoints, contradicting (*). This proves the claimed exclusion.

The band extends beyond 1759, so it covers the entire finite interval below the previously reported 1760 cutoff. The theorem does NOT require accepting that reported cutoff to establish the exclusion on 998..1809.

## Verification and limitations

The Python verifier is a deterministic integer computation. Lean checks the finite endpoint table using kernel reduction, extends the affine inequality to every allowed integer R,b, proves the at-most-four-heavy algebra, and proves the final scalar contradiction. The graph reduction to those inequalities and the V47/V56 graph-level local results remain written proofs. The theorem does not cover low or medium mixed misses, heavy-heavy doubles, light-light doubles in this family, or arbitrary mixtures. The joint reserve theorem in V61 covers some other mixed/light-light configurations separately. No global 998 theorem or Comparator proof follows, and no new cutoff claim should be submitted.

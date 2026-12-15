# V35D–F — stability, endpoint moment corrections and audit

No new global cutoff is claimed. The working cutoff remains 9300. The V35B build at r>=3800 completed 6813 jobs and printed only propext, Classical.choice, Quot.sound for both Credit2288.deficit_weighted and Final9300.missing. The separate warningAsError invocation failed on five unused-section-variable warnings and one unused-tactic warning. V35C's exact arithmetic passed, but weighted_reserve failed on an associativity mismatch in its final application. This branch repairs both, adds the candidate graph tangent wrapper and two scalar lemmas, and replays all of them. A green run is not assumed.

## D. Greedy quantitative stability

For a graph with independence number at most r, repeatedly take the closed neighborhood of a minimum-degree vertex in the induced remaining graph. Its chosen pivots are independent, hence there are at most r blocks. With s_i the block sizes, M_i missing edges within a block and C_i edges from that block to later blocks, minimal degree gives 2(binomial(s_i,2)-M_i)+C_i >= s_i(s_i-1), so C_i >= 2M_i. Summing yields E=B-M+C, C>=2M, B=sum binomial(s_i,2). Let L be the balanced r-part minimum (allow empty blocks). Then B>=L, so with Delta=E-L we have M<=Delta, C<=2Delta, B-L+C/2<=Delta. The edit distance M+C<=3Delta. The written greedy argument is universal; StabilityMoment.lean formalizes the numerical consequence, not the combinatorial construction.

In a hypothetical r-color counterexample on n=r^2+1 vertices, choose the fewest-edge color. E<=n(n-1)/(2r)=(r^3+r)/2, L=r^2(r-1)/2+r, so Delta<=r(r-1)/2. The greedy partition actually has r nonempty blocks for r>=2: with at most r-1 blocks, Cauchy gives E>=B>=n^2/(2(r-1))-n/2 > n(n-1)/(2r) since n>(r-1)^2. With s_i-r deviations, B-L=(sum(s_i-r)^2-1)/2, thus C+sum(s_i-r)^2-1<=r(r-1). At r=3800, Delta<=7,218,100; C<=14,436,200. These are too loose to directly yield a 43% local rank-moment saving. This is a union-of-cliques stability statement, not an affine-plane classification.

For two partitions into r blocks in different colors, write n_ij for cell sizes on the full r^2+1 vertices. Every pair inside a common cell is missing from at least one of the two designated colors, so sum binomial(n_ij,2)<=M_1+M_2. If Z is the number of empty cells, then sum (n_ij-1)_+=Z+1, so Z+1<=M_1+M_2. The overlap count supplies quantitative near-orthogonality; it does not ensure every cell is occupied.

A sharper extension constraint on a set partitioned into r blocks: for x outside, let U_i be its nonneighbors in block i and t_i=|U_i|>0. Let e_ij count designated-color edges between U_i,U_j. If sum_{i<j} e_ij/(t_i t_j)<1, uniformly independently choosing one element from each U_i has expected cross edges <1. Some transversal has no edges, yielding an independent r+1 set with x. Thus no witness implies sum e_ij/(t_i t_j)>=1, unless some t_i=0. In particular min t_i<=floor(sqrt(C)). For two colors and x, any blocks with small missing-neighbor counts t_i and u_j satisfy |P_i intersect Q_j|<=t_i+u_j, because x cannot have both colors on a common edge. This generalizes the exact V35C extension obstruction without pretending it establishes affine stability at scale 0.43.

## E. Exact endpoint correction without a new row

The central Frame.moment uses all light rows: F.count certifies k+|L|=r. Therefore adding an extra clique to this input without removing a row violates the rank hypothesis. This invalidates a direct application of the earlier reserve lemma in the central routine.

Instead choose one existing row X=C_j, put t=q_j, and work with L'=L.erase j. Let mu0,T0,V0,c0 be the corrected moments of the other rows. Set H=cross(Y,X)+sum_{i in L'} q_i cross(C_i,X) and
D0=H-rho*T0+mu0*a-b*(rho*mu0+a*(1-rho*(T0+1))).
Let I0 and B0 denote the interaction and corrected bound for L'. At t=0 we have I0<=B0; at t=1 the reserve lemma gives I0<=B0-2D0, with rank k+1+|L'|=r. By expansion, I(t)=I0+2tH and B(t)=B0+2t(H-D0). Therefore
  I(t)<=B(t)-max(2(1-t)D0,-2tD0).
For t in [0,1] the correction is nonnegative. It is positive for interior t if D0!=0. At an endpoint it may be zero. Unlike an arbitrary additional reserve, this comparison is admissible on the original full light-row set; all original rank and disjointness conditions suffice. This is an exact graph-level consequence of the two endpoint bounds, with the scalar transfer formalized in StabilityMoment.lean. The graph erase/insert wrapper is not yet a Lean theorem.

In terms of full-weight mu,T and t, D0=H-rho*T+mu*a+t*(a^2+rho)-b*(rho*mu+a*(1-rho*T+rho*(2t-1))). The affine sharpness model has D0=0 for b=0, hence no unconditional positive gain follows. Multiple simultaneous reweightings have additional pair terms; one must not sum the single-row gains. The required per-instance gain is at least 0.43*rho*(T^2-k) (or the corresponding scalar upper rank expression, separately justified). No proof of this lower bound exists yet.

The two original corrected tangents also imply the exact graph inequality with (max(0,-mu))^2 in place of mu^2, provided mu<=1, rho*T<=1/2 and deficits are nonnegative. If mu>=0, mu(1-mu)>=0 and mu(1/2-rho*T)>=0 show 2mu(1-rho*T)>=mu^2; covariance is nonnegative. Otherwise use b=0. StabilityMoment.lean includes a candidate graph theorem weighted_tangent. No replacement of rho*(T^2-k) is asserted.

## F. Source-level audit of all 21 rank-moment guards

The pinned 9825 Setup has the following exact guards. N is the Setup lower rank, not necessarily the initial terminal-plan rank. The old baseline uses eps*(Tupper^2-N), which also replaces the actual rho, T and k. The seven positive fields are eligible for removal of the residual square only after the new graph bound and rank guard have been wired in; fourteen negative/mixed fields retain their square. The factor 0.43 cannot be subtracted from the scalar envelope without controlling both actual graph correction and slack from rho<=eps, k>=N, Tactual<=Tupper.

| Group | Fields | Actual proof route | Eligible positive residual square |
|---|---|---|---|
| base major | bx,bx',b1,b1' | Base.major -> interval, baseMoment -> Energy.moment | bx,b1 |
| base small | uneg,upos,upos' | Base.smallMoment -> baseMoment -> Energy.moment | upos |
| coarse L=4 | cneg0,cneg,cmid,cpos,cpos' | simultaneousMoment -> tiltMoment, Energy.moment | cpos |
| auxiliary L=3 | aneg0,aneg,amid,apos,apos' | auxiliaryMoment -> simultaneousMoment -> tiltMoment, Energy.moment | apos |
| one point | s0,s1 | Tests.Need.onePoint -> Need.exclude -> extension moment | s0 |
| two point | t0,t1 | Tests.Need.twoPoint -> Need.exclude -> extension moment | t0 |

Positive rank guards: base.T(1) sufficient for base major and small since base.c>0 and x<=1; coarse.T(x)+surcharge*A sufficient for coarse L=4; K+0.75*(coarse.T(x)+surcharge*A-K) for L=3; single.T(x), two.T(x) for extensions. Require rho times each applicable upper bound <=1/2. With rho<=1/3800, a rational upper bound <=1900 suffices. For the tilted scales, tilt>=0 and R>=0 only decrease the upper bound. Negative endpoints do not gain square deletion, but exact variance/covariance and endpoint corrections remain available. Re-derive convexity/interpolation with the changed positive branch; do not delete x^2 or d^2 in the separate lower bounds on beta, g0, or partition cost.

Extension calls use restricted active rows, and special-list contributions are charged separately. Preserve the cap q<=1, actual weighted deficit, the 2U cost, and the same route inequalities. The source audit script extracts all 21 definitions and every non-generated reference in the reconstructed hash-verified input, and reports original-generator rank envelopes on the V35A profiles where generation succeeds. The exact modified V35A generator is not present in the repository (only relaxed witnesses and option flags), so the probe is not a replay of the relaxed plan. No 21-field strengthened certificate is claimed.

## Next gates
1. Kernel-check repaired credit and reserve, and new tangent wrapper.
2. Prove endpoint erase/insert wrapper in Lean; derive a quantitative graph lower bound on its gain or a different valid correction.
3. Restore the exact V35A relaxed generator into the repository, recompute actual T upper bounds, then implement the seven tangent substitutions, preserving all other guards.
4. Redesign partition/reinsertion pricing or exploit multiple valid reweightings if endpoint gain is insufficient.
5. Produce selector N<=13 and A<=.001, complete original-hypothesis certificates and compare full theorem; only then claim new cutoff and notify Tao.

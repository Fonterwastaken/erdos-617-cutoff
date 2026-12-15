# V36A–E: exact scalar advance to .042, barriers to .066

Status: exact rational certificates reproduced locally on the full two-dimensional point domains; candidate Lean graph and partition extensions; no global cutoff improvement.

## A.1: exact obstruction to the old aggregation architecture

Let U=.066, q=.945, z=.3, x=z²/U=15/11, m=.54, c=1-z²/q². At u=c,v=0,h=0 the inside inequality forces c*g(c)>=1 (g(0)=0). Put w=z/(q*c). The outside inequality at (c,0) implies e>=w; at (c,c) it implies e+l*c²>=2w. With alpha=2*x²*U/q² and alpha/c²<x, the objective e*x+alpha*l is at least w*x+alpha*w/c²=300754962900/500071759099 > .54. Both price coefficients multiply nonnegative quantities m+1-x and m+.84-x, so nonnegative weights cannot help. This uses the strongest c=1-z²/q²; a smaller c cannot help (evaluate at the same u=c_max). Larger z>=sqrt(U*x) cannot help the two selected outside inequalities. Applies to any nonnegative g and the old all-pairs product aggregation, not to all graph proof methods. More prices with allowance >= x-m cannot help this point; a stronger price with allowance <x-m excludes it, but such an allowance has not been proved.

## A.2–4: exact new scalar certificates

Use g(u)=u*sum_{i=0}^3 b_i binom(3,i)u^i(1-u)^(3-i), b_i>=0. Let f(u)=u*g(u), A=f(u)+f(v), B=z/q*(g(u)+g(v)). The three pointwise constraints are exactly those of Multi.Cubic.scalar. For the third, check the endpoints of h in [max(0,c-u-v),1]; it is affine in h. The verifier divides the square along u+v=c, triangulates it, and certifies the five polynomial inequalities using exact rational triangular Bernstein coefficients, recursively subdividing each triangle. All 20 first-stage bands (1390 triangles), 31 second-stage bands (2316 triangles) passed. The normalized objective is convex in x for fixed m, increasing negatively relative to m since t+t3<1, so it suffices to check m=max(target,x-.84), and endpoints split at target+.84. First-stage min margin 789226255536753/17709620000000000; second 14851381625141/15456150000000000. Data in stage1.txt/stage2.txt are scaled by 10^8: lo hi z tau c t t3 e l b0 b1 b2 b3.

First stage: U0<=.042, M<=1.38*U0, q=.941,C=1.059 imply M<=.82*U0 under the generalized aggregation. Second: M<=.82*U0, q=.963,C=1.036 imply M<=.54*U0. No .043 full certificate was obtained. The generic graph aggregation reuses the upstream pair_bound and aggregate proof, with a function g and the pointwise properties rather than a fixed quadratic. patch_aggregate.py generates that candidate theorem. The 51-band scalar certificate is exact Python, NOT Lean verified.

## E: initial partition at .042 with small global mass excess

Use A_price=4, B_price=3.81, delta=.084, threshold=.907, size floor=.71, discard fee=1.455. The low-s argument follows from L(1-L)>delta; the high-s argument from (1-s0)^2>=delta and sign constraints. The absorb inequality follows from delta<=4(B_price-2)(A_price-B_price)/A_price² (complete the square). The discard bound follows from fee<=B_price*L-2. If k>=10 and mass(Y)<=k+.002, reinserting into a smallest block of mass <=1.0002 costs <=2.0004*rho in W, and 2.0004<=1.38*1.455. Thus the original induction argument gives M<=1.38 U0 for U0<=.042 with the new mass assumption. patch_partition.py generates a separate candidate Lean version without changing the existing theorem. Its kernel result is pending.

Given d>=-eta, hereditary floor per block, total excess d, and missing mass M, each block has mass between 1-eta-M/(1-rho) and 1+M/(1-rho). For eta<=.001, rho<=1/3800, these imply the required row bounds for both stages. V35 mass bound implies d<=.002 when A<=.001 and rho<=1/3800. The mathematical chain therefore targets a local partition theorem up to .042 under small-deficit assumptions, with formal composition and scalar proof replay outstanding.

## B/C/D: structural and rank constraints

For a double vertex x with pivot supports i,j, all pairs in its two nonneighbor sets in the disjoint singleton cliques must be edges: otherwise x and those two nonneighbors replace two pivots and form an independent set of size r+1. Therefore missed masses a_x,b_x satisfy a_x*b_x<=cross(C_i,C_j); assigning x to its cheaper clique costs at most sqrt(cross(C_i,C_j)) per unit mass, before double-double costs. This may lead to a selective alternative partition; no summed bound strong enough for .066 is proved.

In the existing pair-certificate template, at the midpoint l=u=G/2, h=G/2. V^2>h^2+eps and q1*(1-2eps-V-2q1+h)>h imply h<(1-2eps)^2/8 by completing the square. Hence G<(1-2eps)^2/4<.25. A restart from a pair at a=.065 to N=13,A=.001 requires G>=.284 if only the crude 1 budget is used, or approximately .283737 using 1-rho at r=3800 (not uniform over larger r). This template alone cannot reach that target. Need a new triple/prefix credit or a larger prior threshold a.

With .042, rank-only auxiliary lower bound still rules out k>=17 at 3800. The V35A payments through k=16 sum to .51648823588. No new complete plan or selector obtained.

## next
1. Lean replay of flexible aggregation and partition042; repair V35 weighted_tangent normalization.
2. Generate Lean proofs for 51 scalar bands and compose local .042 lemma.
3. At r=3800 a new proof must escape the old aggregate obstruction at .066. Investigate cost-weighted product aggregation or a different partition/price coupling and exploit pivot-double structure. Extra scales alone have not been certified.
4. New triple credit / complete selector and original-hypothesis terminal plan; only then global cutoff and Tao.

## Follow-on A.2: obstruction even with arbitrarily many old-style prices

At k=N=20, rho-envelope eps=1/3800, every rank-preserving moment allowance U_lambda has the scalar floor (k^2-k)/(2*3800)=.05, regardless of scale lambda>=1, even granting zero residual and zero load. Thus for raw U=.066 and normalized price allowances b_lambda>=.05/U, take z=.292, x=z²/U=5329/4125, q=.945, m=.54. Here m+.05/U-x=47/8250>0, so every price multiplier contributes nonnegatively. The same two outside inequalities and the inside inequality at (c,0,h=0) force e*x+alpha*l >= 78892813819530763164/144937690413904322275 = .544322278... > .54. At the actual relaxed row-20 U=0.065529998218, the same test gives .5482263288>.54 and all price contributions are nonnegative. This rules out any number of additional prices in the *same aggregation architecture* with these unmodified rank-only floors and q=.945. It does not rule out more precise graph-dependent allowances, a larger row-mass lower bound, or different aggregation. New direction: replace the unweighted all-pairs product penalty by separately tracked internal/external exposure terms.

Let R_i= rho sum_{x in H_i} u_x, R=sum R_i, and Z=external clipped pair cost (unordered units). Since q*u_x is bounded by the external degree, each R_i<=Z/q (every external pair incident to row i is counted once in Z), R<=2Z/q. Therefore internal product mass <= sum_i R_i²/2 <= Z²/q². Cross product mass <= (R²-sum R_i²)/2. With distinct nonnegative coefficients l_in,l_out, a safe aggregate is
  (l_out R² + (l_in-l_out)*sum_i R_i²)/2
  <= (l_in+l_out) Z²/q² if l_in>=l_out,
  <= 2*l_out*Z²/q² if l_in<=l_out.
This is a rigorous accounting refinement available without new global graph hypotheses. It is not yet a numerical certificate at .066. We should combine this with the actual weighted external-pair costs, not assume a factor two reduction for all pairs. 

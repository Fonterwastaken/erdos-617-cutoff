# V105 — analytic packed-credit budget and self-improving energy caps

**Status: partial mathematical progress, NOT a proof of cutoff 998.** V104 run [50140891115](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/50140891115) at 92b92ba603e31df745d3f1748b6d44520edbb932 succeeded with 369 audited declarations and the two exact replays. V105 eliminates the two ordered-deficit coordinates analytically, proves new lower-budget bands at ranks 20–22, and improves the exchange constants by iterated necessary inequalities. The graph-to-budget deduction is written mathematics; the scalar Lean interfaces and numerical replay are separate from an end-to-end Lean theorem. Local exact tests of the new bands and bootstrap passed; a fresh successful combined CI is required before counting 377 declarations.

## 1. Setting and analytic elimination

Use the weighted minimal core of V77–V104: r>=998, R=r-1, h independent pivots, hr+1 vertices, no r-clique, all actual original foreign-colour independence caps <=r. Write D for nonprivate vertices, sum_i b_i=D-1, a_i for supported nonprivate counts, E=sum_v(|supp(v)|-1)<=r, F=E-D. All b_i>=1. Let P=sum b_i*a_i, Q=sum b_i^2, and
    C0'=rD+D+2r-r(h-1)(h-2)+1-4h.
The V102 partial-credit theorem gives, with the appropriate constants,
    C0'+Q-P+(1-ell)*rF+eta*u*g0 <= beta*rD,
where x=b1>=y=b2 are the largest two deficits, t=x+y, u=max(0,a1+a2-D-F), and g0=max(0,u-x-1). The V78 tail bound applies:
    P<=xD+y(u+F)+Qtail+tail+cap*(t-u),
    tail=D-1-t, cap=min(y,tail), u<=t.
Cancel Qtail. Put s=y-cap, so 0<=s<=y<=x. For eta in (0,1] and u<=x+1 the term s*u-eta*u*g0<=s*(x+1). For u>x+1 put v=u-x-1; then
    s*u-eta*u*g0
      =s*(x+1)+(s-eta*(x+1))*v-eta*v^2
      <=s*(x+1)+(1-eta)*y*v-eta*v^2
      <=s*(x+1)+(1-eta)^2*y^2/(4*eta).
The last inequality is the square (2*eta*v-(1-eta)*y)^2>=0. Thus with delta=(1-eta)^2/(4*eta), A=3-delta>1, we obtain
    C0'+(1-ell)*rF-beta*rD
      <=xD-x^2-y^2+yF+cap*t+tail+s*(x+1)+delta*y^2.
Here tail+s<=D-1, and
    xD-x^2-y^2+cap*t+s*x
      =2*x*y-y^2+x*(D-t)+cap*y
      <=2*t*y-3*y^2+t*(D-t),
since cap<=D-t and y>=0. Consequently
    C0'+(1-ell)*rF-beta*rD
      <= D-1+2*t*y-A*y^2+t*(D-t)+Fy.
The following exact identity eliminates BOTH t and y:
    A*[A*D^2+2*D*F+F^2
       -4*(A-1)*(2*t*y-A*y^2+t*(D-t)+Fy)]
      =(A-1)*(2*A*y-2*t-F)^2
        +(2*(A-1)*t-A*D-F)^2 >=0.
Divide by A>0 and 4*(A-1)>0. Since
    A*D^2+2*D*F+F^2=(A-1)*D^2+(D+F)^2,
the resulting necessary condition is
    J_h(r,D,F):=
      rE-beta*rD-ell*rF-D^2/4-E^2/[4*(A-1)]
      +2r-r(h-1)(h-2)+2-4h <=0.                       (105.1)

This is an analytic relaxation, not the exact maximum of the old interval envelope on its full constrained domain. It is valid uniformly in r for any established partial-credit constants with A>1; no extremizer or graph is assumed. The simplification discards some information about ordered deficits and u, but retains enough of the gain to strengthen the earlier coarse J_h budget in the relevant ranges.

## 2. Monotonicity and uniform positive tails

Let b=1/[4*(A-1)]>0. Suppose E<=M*r. Holding F fixed, the difference of J_h at D2>=D1 is
    (D2-D1)*[(1-beta)*r-(D2+D1)/4-b*(D2+D1+2F)].
If D2+F<=M*r, it is nonnegative whenever
    1-beta>=(1/2+2b)*M.
Holding D fixed, the corresponding difference at F2>=F1 is
    (F2-F1)*[(1-ell)*r-b*(2D+F2+F1)],
nonnegative when 1-ell>=2b*M. The verifier checks these inequalities for each used set of constants. Thus if D>=lR and F>=fR, J_h is at least J_h(r,lR,fR). The same holds for a fixed integer lower bound F0. These substituted polynomials are quadratic in r. If their leading coefficient is positive, their derivative at r0 is nonnegative and their value there strictly positive, the positive-tail difference identity proves that they remain positive for all r>=r0. This gives both safe F/R caps and uniform r tails. It uses no numerical root approximation.

Start with V102/V104 constants and bounds:
| h | dmax | M | eta | ell | beta | old lower D/R | F0 |
|---:|---:|---:|---:|---:|---:|---:|---:|
|20|.396|.45|.98|.002|0|.316|4|
|21|.458|.53|.88|.015|0|.270|0|
|22|.535|.67|.74|.071|441/26800|.168|0|

All decimals are exact rationals. For rank 20, F0=4 is V104's proved exclusion of F<=3. With the old lower D/R bounds, (105.1) excludes h=20 for all r>=1209, h=21 for all r>=1559, and h=22 for all r>=2705. These tails are further improved below.

For rank 20, the following safe caps F/R<f result from (105.1) alone, using the lower endpoint l of each indicated budget band. They improve the V103 caps where the bands overlap.
| D/R lower endpoint l | f |
|---:|---:|
|.316|.069|
|.320|.066|
|.330|.058|
|.340|.049|
|.350|.041|
|.360|.033|
|.370|.025|
|.380|.017|
|.390|.009|

The verifier tests the positive quadratic at each proposed f. It can also use the trivial bound F/R+D/R<=M*998/997 when a proposed cap already exceeds that total.

## 3. New complete lower-budget bands

Use the V103 anchor/moment cutoff and V101 mixed-hull proof without changing their graph-level hypotheses. Supply the improved f cap and rmax from (105.1) in place of the old coarse budget. The mixed hull accepts arbitrary support sizes up to the actual h, and its parameter search is checked by exact rational arithmetic. The same proof of endpoint soundness applies. Each row has a strictly positive score margin and global scaled excess price (rmax-1)*lambda*f<1. The local exact replay of all the following consecutive bands passed:

| h | D/R interval | f | upper r | combined boxes | exact margin (positive) |
|---:|---|---:|---:|---:|---|
|20|.316–.320|.069|1208|600|8549850781/505449090000|
|20|.320–.325|.066|1195|600|28726125419/4013772450000|
|20|.325–.330|.062|1179|600|1187488859/1659980075000|
|20|.330–.334|.058|1164|2400|425591624983/99002399100000|
|20|.334–.337|.054|1152|2400|3861468468637/394220380200000|
|20|.337–.340|.052|1143|2400|5061032155081/539592850500000|
|20|.340–.343|.049|1134|2400|56831690042929138863/4812543425138098000000|
|20|.343–.346|.047|1126|2400|476609926172531016513/118349679995692830800000|
|21|.270–.277|.152|1558|600|184594646637353/15050164647000000|
|21|.277–.282|.146|1524|600|4832011/1308562500|
|22|.168–.210|.313|2704|600|4861447161829/43080021050000|
|22|.210–.240|.273|2201|600|3943350444707/82879812400000|
|22|.240–.260|.245|1951|600|1113423846451/242078977800000|

Total 16800 combined closed boxes. Every threshold, hull majorization, score endpoint and final strict inequality is reproduced by mixed_cover.py, using the V103 checker. The box counts are not counts of graphs. Previous V103/V102/V93 lower exclusions meet these intervals. Thus h=20 requires D/R>.346, h=21 requires D/R>.282, and h=22 requires D/R>.260. Substituting these into (105.1), with the original constants and F0 as above, proves the respective new uniform tails r<=1118,1500,1816.

## 4. Self-improving energy caps and exchange constants

Write d=D/r, f=F/r, and e0=E/r=d+f. Let K_h=((h-1)*(h-2)-2)/998+(4*h-2)/998^2. The normalized form of (105.1) implies
    (1-beta)d+(1-ell)f-d^2/4-b*(d+f)^2-K_h<=0.
If e0>=M2 and d<=dmax, the left side is at least
    (1-max(beta,ell))*e0-dmax^2/4-b*e0^2-K_h.
If 1-max(beta,ell)>2*b*M, this is increasing on e0<=M. Hence its positive value at M2 certifies E/r<M2. Similarly a positive value of the normalized J_h at d2 and a valid minimum f0 certifies D/r<d2 by the monotonicity in section 2. At h=20 we can use f0=4/1118 after section 3; at h=21,22 use zero.

Now regenerate the V102 partial-credit constants from the improved caps dmax,M. With Delta=M+dmax-1, set
    beta=max(0,Delta)^2/(4*M).
The exact-double gain bound is valid if dmax+max(0,Delta)<=2*M and the retained eta obeys
    [(max(0,Delta+dmax/2))^2-(max(0,Delta))^2]/(4*M)
       <= (1-eta)*dmax/2.
This is the V102 monotone and chord argument.

For higher support s>=3 we can sharpen V102's uniform C*(s-3) residual loss. In the V95 disjoint independent replacement packing, the residual missed pool has selected-colour independence at most a=s-2. The exact continuous comparison gives
    |N0|<=a*r*(r-1)/(r-a)=a*r+r*a*(a-1)/(r-a).
The last summand is zero for a=1; this is a safe upper bound even without the stronger no-r-clique fact. Thus the original L_v of the packing inequality may be taken to satisfy
    L_v/r >= 1-dmax-M/s-(s-2)*(s-3)/(998-s+2)
using the average bound for g_v and r>=998. The charge denominator Mr is unchanged, so the loss per excess unit is bounded by
    [max(0,M-L_v/r)]^2/[4*M*(s-2)].
Taking the maximum over integers s=3,...,h and rounding UP yields ell. Rounding the chord loss UP and subtracting it from one yields a safe eta. The proof of the V102 partial-credit inequality then applies with these new constants; reapply (105.1). This is a finite sequence of implications, not a circular assumption of the final constants.

The exact replay analytic_budget.py iterates on a .001 cap grid, with eta and ell rounded in the safe directions on the .00001 grid. All intermediate inequalities and monotonicity conditions are checked. The stabilized safe constants are:
| h | dmax | M | eta | ell | beta |
|---:|---:|---:|---:|---:|---:|
|20|.396|.401|1|.00058|0|
|21|.458|.459|.9493|.00267|0|
|22|.523|.539|.82119|.02709|961/539000|

For h=20 the full top-pair pivot gain is now retained. This does not mean all higher-support losses vanish. For h=22 the improved D/r cap is .523 (from .535), and E/r cap .539 (from .67). All stated bounds use the original actual-colour and weighted-minimality hypotheses; no new bound on individual support sizes.

With these final constants the quadratic tails at the new lower endpoints give r<=1118,1500,1786 at ranks 20,21,22 respectively. The exact integer residual counts at r=998, imposing (105.1), the cap constraints, F0 and the new lower D/R bounds, are:
|h|D min|D max|F max|E max|integer (D,F) pairs not ruled out by these tests|
|---:|---:|---:|---:|---:|---:|
|20|345|395|43|399|1039|
|21|282|456|138|456|11976|
|22|260|521|208|521|26620|
These counts are from a scalar relaxation, NOT feasible graph counts. Earlier necessary constraints can eliminate additional pairs. At h=20 retain F>=4. No entire new rank has yet been eliminated.

## 5. Stronger global Mantel incidence (general, not used in the above bands)

There is an additional general graph inequality extending V104. Keep V100's single weight w_xy=1/(o_i+max(m_x,m_y)) for each missing pair of sender i. For a double owner x define u_x=m_x/(o_i+m_x), the total weight of its private-owner pairs (all such pairs route to its unique alternate), and sigma_x=1-u_x. Each owner-owner pair incident to x has weight <=sigma_x/o_i. If o_i=0 there are no pairs.

In a sender with m exact-double owners and t higher-support owners, group its exact doubles by their alternate label, with n_x the size of the group of x. Let Ud be the ordinary private-owner mass, S the ordinary strong owner-owner mass, W the ordinary weak owner-owner mass, and Vdh the owner-owner mass with exactly one higher-support endpoint. Here these masses include all destinations, before or after routing. The V104 layer Mantel bound on each group gives
    4*S <= sum_(x double) n_x*sigma_x/o_i.
The weak ordinary pairs are counted twice at their exact-double endpoints, giving
    2*W <= sum_(x double) (m-n_x)*sigma_x/o_i.
The mixed owner pairs are counted once at the double endpoints, giving
    Vdh <= sum_(x double) t*sigma_x/o_i.
As o_i=m+t, adding yields
    Ud+4*S+2*W+Vdh <= Ud+sum_(x double) sigma_x = m.
At higher-support endpoints the V100 incidence bound gives
    Uh+Vdh+2*Vhh <= t,
where Uh is higher-support private-owner mass and Vhh is owner-owner mass with two higher-support endpoints. Therefore
    Ud+Uh+2*(W+S+Vdh+Vhh)+2*S <= m+t.
Sum over senders. With Z1_j,Z2_j the two pair types and S_j^str the incoming strong ordinary mass of V104, this proves the single GLOBAL charge
    sum_j (Z1_j+2*Z2_j+2*S_j^str)<=D.                  (105.2)
For a fixed receiver j, use only the subset of pairs routed there from its exterior senders; all terms are nonnegative, so
    o_j+Z1_j+2*Z2_j+2*S_j^str<=D.
Since Z2_j=W_j+S_j^str+Ve_j and exceptional owner-owner mass Ve_j<=Q_j, also
    o_j+Z1_j+4*Z2_j-2*W_j<=D+2*Q_j.
This is simultaneous with V104's three inequalities and uses the same actual endpoint weights. Unlike a receiver-by-receiver bound that grants D to every receiver, (105.2) is a global charge. It may improve future mixed payment certificates. It is not used to justify the bands or caps above, and no untested improvement in F>=4 is claimed.

## 6. Verification and remaining obligations

V105 adds eight scalar Lean declarations checking square completion, analytic elimination, the energy identity, cap monotonicity, the global Mantel scalar charge, exact bounds and a tail constant. The expected combined count is 377; verify the new workflow before counting it as successful. The graph-to-budget proof, weighted Mantel incidence proof, interval soundness and original-colouring reduction remain written rather than fully formalized. The new general analytic inequality materially improves the low-rank regime but is not a universal proof that its right-hand side is too small for every remaining rank. At r=998 the not-completely-excluded ranks are still 20..712 in the written class. The larger-F experiments and higher-budget mixed certificates have not established universal exclusion. No unconditional cutoff 998, terminal Lean theorem, independent Comparator, or announcement is justified. No submission is made.

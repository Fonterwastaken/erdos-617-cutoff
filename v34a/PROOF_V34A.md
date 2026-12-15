# V34A — exact candidate 9300, sorted credits, and the second moment tangent

15 December 2026. **No unconditional new cutoff claimed.** The 9500 downstream theorem compiled earlier with an explicit PairInput hypothesis. The new 9300 schedule has been replayed in the original exact Setup/Fits arithmetic interface. Its new graph input is the written V33B credit 0.2288, not yet formalized. The new tangent argument below is separate from the 9300 schedule and has not been integrated into the full graph proof.

## 1. Complete exact arithmetic candidate at 9300

The pinned architecture is Sneiderman's cutoff-9825 project at ae193aeb7acba177219a70394197460b6ce2701d, building on Röhrig, wanli1145, Larmer, Davis, and Svyable. We used V32's 86 distinct previously found plans and three rank shifts per plan; at 9300, 161 plans replayed after simple rationalized parameter repair. With credit 143/625, direct rank closure reached residual 0.3781695312. Regenerating profiles at actually reachable budgets produced 19 additional plans and residual 0.1528379093. Targeted least-squares repair of two remaining plans (N=16, a=.0405 and a=.0463196716) enabled a complete sequence. Numerical search never counts as verification.

The first successful path has 20 plans, 162 contiguous bands, 37,746 exact fields (37,098 predicates and 648 Fits wrappers), min payment 2532721771/2500000000, max rawU 2364359819/62500000000, final residual -54683/10^10. Replacing the final ordinary transition with an already verified stronger plan a=.0294682617 preserves all counts and improves residual to -9318343/2500000000 = -.0037273372. See schedule_9300_stronger.json and results_9300_stronger.json. The final ordinary credit keeps the rank-17 selected set, instead of resetting to the two-row set. From residual .0257409245 it adds a new row with deficit >.0294682617.

A separate original-interface 9500 replay now uses 15 plans and 122 bands (28,426 fields), compared with V32's 35 and 283, when V33B's stronger written credit is available. The final residual is -.0088. These are exact scalar and rank proofs, conditional on the corresponding graph implications. They do not use the tangent modification or relaxed .043 cap. The 9300 conditional Lean overlay is generated but **not compiled**. No new announcement to Tao and no repository write in this iteration.

## 2. Sorted-credit closure theorem

Let nonnegative normalized deficits be sorted d_1>=...>=d_r, with sum <=B. Suppose d_1+d_2>=g, and each validated Plan(N,A,a), under the no-seed hypothesis, implies d_{N+1}>a whenever the sum outside the top N rows is <=A. The latter is precisely the public rank_exchange argument: maximize the sum among N rows, find an outside row of deficit >a, and all chosen rows have at least its deficit by exchange.

Maintain nonincreasing floors v_i, initially zero. After any applicable Plan replace v_i by max(v_i,a) for i<=N+1; leave all other entries unchanged. The guaranteed sum of the top N (N>=2) is

    L_N=max(g,v_1+v_2)+sum_{i=3}^N v_i.

Thus any plan with B-L_N<=A is applicable. Each such update is valid for *all* hypothetical counterexamples, so floors from different inference branches may be combined. If any L_N>B, there is a contradiction. This bound is the best possible using only these pointwise floors and the pair sum: ignoring upper bounds on individual deficits, the sorted sequence with d_i=v_i for i>=2 and d_1=max(v_1,g-v_2) attains it. It is not legitimate to add pair credits for arbitrary overlapping rows. The update also generalizes to any known prefix bound S_j>=g_j: for N>=j use g_j+sum_{i=j+1}^N v_i, and for N<j use S_N>=(N/j)g_j. One may combine these constraints with a linear program over sorted deficits.

The closure is monotone, finite on a finite library, and never needs to throw away earlier certified thresholds. On the existing libraries it did not itself find a smaller residual than the best ordinary/reset path at 9300; the new bridge plans did. This replaces the scalar bookkeeping rule, not the underlying graph theorem.

## 3. Exact whole-plan obstruction under the old moments

Let e=1/3807, N the initial Plan rank, [n,K] a band, k any integer in it before or at the first payment crossing 1, t=paid+m(k-n)<=1, H=max(h,b) for a zero-v profile. As in V31/V33C, Fits.small and A1 give H>1/(1-2a). Base.large gives b>1; loc and cap imply m<1/ell. Interpolating ct and ct' gives T(x)>=k+ell H(1-t+x) for base, and >=k+4H(1-t+x) for coarse. The original apos and bx therefore require

    1.68 rawU > x²+e[(k+3H0(1-tbar+x))²-k],
    alpha ell²+beta ell+gamma < 0,
    alpha=2e[H0(1-tbar+x)]²,
    beta=4e k H0(1-tbar+x)-(2x-x²-e k(k+1)),
    gamma=4x-4e k,

where tbar>=t, tbar<1 and H0 is a strict lower bound on H. The lower bound x>e k(k+1)/2 follows from the positive bx left side. Here ell>2, x<=.12. To bound m, test ell<=1/m_trial. On a rational interval [l,h] the coefficients alpha,gamma and raw lower bound increase; beta decreases (derivative checked). The quadratic is bounded below for ell>=2 by alpha(l) ell²+beta(h) ell+gamma(l). Its minimum on [2,ellmax] is obtained by clipping the vertex, so an exact nonnegative minimum eliminates the entire interval. Raw bound also eliminates intervals. Recursive exact subdivisions certify the full x-domain, not merely sampled x values. The test only returns exclusion when every interval is covered; a failed test does not certify feasibility.

For N=12, a>=.025 implies H>20/19. At cap .038 we obtain the following upper bounds on the successive payments, starting at t=0:

| k | prior t upper | m upper |
|---|---:|---:|
|12|0|.290|
|13|.290|.273|
|14|.563|.242|
|15|.805|.160|

At k=16 all ell>2 are excluded even when t=.965. Thus total payment <=.965<1 and **every complete N12 plan under the original .038 cap must have a<.025**. This applies to wide bands, not only singleton bands. The bound is much stronger than the V33C first-band bound a<.0678. It concerns a fixed epsilon=1/3807 architecture, not nonexistence of a proof of P(3807).

## 4. New graph-moment lemma using both integer tangents

The public Weighted.lean already proves two deterministic floors (its Floors.int), but its weighted theorem uses only the first. We retain both. Under the public hypotheses let Y have mass k+d, C_i be pairwise disjoint cliques disjoint from Y with mass 1-a_i, and 0<=q_i<=1. Assume k>=1, k+|L|<=r, rho=1/r, a_i>=0. Let

    D=sum q_i a_i, T=k+sum q_i, mu=d-D,
    Vcorr=sum q_i²(a_i²+rho), Ccov=sum q_i(1-q_i)a_i.

The weighted ordered interaction I satisfies the stronger theorem

    I <= phi(Y)-k + mu² + rho(T²-k) - Vcorr
         - 2 max(0, mu(1-rho T)+rho Ccov).                 (M)

Proof. Include each clique independently with Bernoulli indicator Z_i of mean q_i. For the selected set S let J=k+sum Z_i and z=d-sum Z_i a_i. In the union, phi(C_i)=1-a_i² and phi is additive minus the ordered cross interaction. Thus the public first tangent yields the deterministic bound

    I_S <= phi(Y)-k + z² - sum Z_i a_i² + rho J(J-1).

The public second tangent gives exactly the same bound minus 2z(1-rho J). Independence implies E[I_S]=I,

    E[z²-sum Z_i a_i²]=mu²-sum q_i² a_i²,
    E[J(J-1)]=T²-k-sum q_i²,
    E[J z]=T mu-sum q_i(1-q_i)a_i.

Taking expectations separately and then the minimum of the two bounds proves (M). This is an exact algebraic result under the upstream graph hypotheses; it needs no unproved constant improvements. The diagonal variance correction was noted in V31; the retained second tangent and covariance term are new to this iteration. No originality claim beyond this checkpoint, and no Lean proof yet.

In particular when 0<=mu<=1 and T<=r/2, 2mu(1-rho T)>=mu>=mu² and Ccov>=0. Therefore the positive-residual square is eliminated:

    I <= phi(Y)-k + rho(T²-k)-Vcorr.

For 0<=d<=1 and D>=0, if mu<0 use the first bound instead. The combined bound becomes phi(Y)-k+rho(T²-k)+(D-d)_+²-Vcorr. In a baseMoment-style application whose positive branch currently uses z² with d<=z<=1, this gives zero in place of that square once T(z)<=r/2 is certified. The negative branch remains unchanged, and the affine upper bounds on T, D, and all other hypotheses must still hold. This is not permission to delete other positive squares or the rank term rho T².

We made a proposed scalar interface replacing the positive square in bx,b1,upos,cpos,apos,s0,t0, with the corresponding generator changes. It is a test of the revised architecture, not yet a full derivation of every downstream call. In particular the tilted simultaneousMoment and extension call sites must be audited for their actual weights and the T<=r/2 hypothesis. At the same V33C critical profile, rawU decreases from .041784390740 to .039972895425 (4.34%). All but rawCost and rawHi pass the proposed interface. The actual T upper bounds at z<=1 are below 26, far below 3807/2. Further numerical reoptimization did not close the profile under the original .038 cap. The 100 exact expectation regression tests in verify_v34a.py are not a substitute for the universal algebraic proof above.

## 5. Stronger remaining barriers even after the proposed tangent changes

Grant deletion of the positive square throughout the above scalar interface, but keep the other constraints. At cap .038, even dropping x², the first-band lower bound for N13,H=1 is .0383535127299... >.038; so all N>=13 remain excluded. Every usable integer index is <=16, since e*(17²-17)/1.68>.038. The qfull/jointDense/two.v<V conditions and A1 still give the universal a<.0701.

For a>=a0, use the rational q0 satisfying 4a0/q0+q0>1+a0-3e, q0²<4a0 and q0²>2a0. Then q>q0 and 2lam>2(a0/q0-a0+e+q0/2)>v0. In the second branch of two.small write t=1-v-pad_v. Sparse requires a<2t(1-v-e-t). If t>=t0 and 2t0>1-v0-e, its RHS is at most 2t0(1-v0-e-t0), contradicting a>=a0. Thus t<t0. Provided t0²<a0 and t0<1/2, the small inequality 1+rise<=h t²+B t(1-Pt) together with glob/cap forces m<t0(1-t0), since otherwise its RHS is strictly below h a+B m<=1. Exact constants:

| N | a0 | q0 | v0 | t0 | m upper | total payment upper |
|---|---|---|---|---|---|---|
|12|.0685|.4289|.6118|.2522|.18859516|.9429758|
|11|.0699|.4561|.6233|.2101|.16595799|.99574794|

Therefore a_N12<.0685 and a_N11<.0699 even in the relaxed tangent interface. This is a necessary bound, not a witness. For ANY sorted-credit closure based solely on these Plan implications and the V33B pair credit, the maximum lower credit through rank 13 is bounded by g+9*.0701+.0699+.0685 (and substitute .025 in the original interface). Grant the most favorable 1/r=e at r=3807. Remaining continuous budget is at least

    old:    1-e-.2288-9*.0701-.0699-.025  = 859189/19035000 > .0451373,
    tangent:1-e-.2288-9*.0701-.0699-.0685 = 62333/38070000 > .0016373.

The necessary pair-credit targets are .273937325978... (original) and .230437325978... (tangent), not sufficient. For integer deficits at r=3807, strict inequalities can be rounded: current pair credit guarantees at least 872 vertices, the upper envelope of guaranteed total credit is 3638 (original) or 3803 (tangent), versus total deficit <=3806. Even rounding cannot by itself yield a contradiction. These are upper limits on *guaranteed credits derivable by this rule*, not upper limits on actual deficits. A stronger initial prefix lemma or different charge estimate may bypass them.

## 6. Attempts at stronger initial credits

Warm-start searches for pair .229,.231,.235 did not complete; their failure is numerical, not a mathematical obstruction. Three-class certificates distinguishing the two largest deficits from all others were attempted for top-three sum bounds .25,.26,.29. A further variant charges marks according to their origin: high-origin marks in either heavy row number at most the assigned outsider cap of the other heavy row; light-origin marks have cheaper per-vertex charges. Concavity of the quadratic charging expression on the two count intervals yields sufficient mixed-weight guards (triple_mixed.py). Searches at .26,.29,.34 also failed. No stronger initial graph credit than .2288 is asserted. The failure logs are included to guide redesign; they do not prove impossibility of these inequalities or the original problem.

## 7. Next decisions

1. Protect 9500 and the new 9300 candidate: formalize V33B (or a weaker sufficient credit) and run the complete unconditional theorem with the pinned comparator. V33A's prior green run is conditional. The 9300 generated overlay has not been run on GitHub Actions in this iteration.
2. V34B: integrate theorem (M) in Weighted, audit each positive/negative branch in Base and Frame, certify T<=r/2 where needed, and retain the exact variance/covariance term whenever useful. Prove a new partition/reinsertion estimate or reduce the raw load moment without raising .038. Merely editing Config is not a proof.
3. V34C: seek new initial prefix credit and new payment inequalities, then certify a full 3807 path only after the necessary envelope admits it. The revised lower target .2304373 does not establish feasibility. The three-class attempt did not deliver the necessary stronger credit. Continue intermediate 9300->lower thresholds if helpful, but not at the expense of the major moment barrier.
4. 998 remains the ultimate objective; no quantitative percent-complete estimate is justified.

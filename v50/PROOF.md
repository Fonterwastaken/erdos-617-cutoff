# V50 — audit of 1760 and a three-deficit seed at 998

**Status: no new global cutoff.** This branch integrates the V49 receiver rebate into an independent three-deficit test. It does not import Sneiderman's cutoff 1760 as a premise at 998. Full graph formalization remains outstanding. Upstream: Rob Sneiderman, cutoff-1760, commit 31bd462ca22b15e667c15d7122829d04672c424b; underlying Tilley 1900, DOI 10.5281/zenodo.25251931. No priority claim.

## V50A: actual interface audit

The 1760 proof uses 186 ordinary rank plans, 213 plans conditional on the third deficit exceeding .036, and 279 terminal rows in 40 blocks. Its graph-level verifiedPlan has hr : 999 <= r, independent of the rational box bounds, so applying that specific theorem at 998 would also require generalizing this hypothesis.

The exact guard replay uses the real upstream tables and LowNewArithmetic.lean. At 1760 all 279 published rows pass the tested w, p0, p guards; at 998, 39 fail w and all 279 fail each of p0 and p. The unchanged complete rowOK must fail for all 279, regardless of root witnesses. The rank-box epsilon bounds are also too small at 998. These are diagnostics, not an impossibility proof for revised parameters.

## V50B: a receiver-specific three-deficit theorem at 998

Assume V49's original two-support frame with D <= r, h pivots, hr+1 vertices, hereditary foreign-colour subset quota, full-clique outside degree cap one, r >= 998. If h < 3, the elementary rank-one/two obstruction already excludes it; otherwise order the normalized deficits D1 >= D2 >= D3 >= ... >= 0. The claim is D1+D2+D3 > .24. This is a written graph deduction from the V49 routing lemmas, plus an exact rational cover, not a fully kernel-certified graph theorem.

Write e=1/(r-1), E=1/997, B=1+E. The total deficit sum is <=1 and total owned mass is <=B. Assign doubles to the supported clique missed least. For a row with deficit d <= a and every other deficit <=b, the assigned miss is <=x0=E+sqrt(a*b), by the shifted double inequality and complete attachment for a full support (V49). The quota gives o(1-x0-o/2)<=d. Starting at U0=B, repeatedly set U_{k+1}=min(U_k,a/(1-x0-U_k/2)) whenever the denominator is positive. Each U is an upper bound on owned mass. Use six iterations with upward rounding in the checker. Put c=(x0+U/2)/(1-x0-U/2); then m<=c*d. Use individual a,b=(D1,D2) for the first row, (D2,D1) for the second, and (D3,D1) for each other row.

For recipient j of deficit d, take P(d)=sqrt(d²+E), A=1-d-E-P(d), Z=1-d. These are the destination-specific thresholds and contact charges of V49. For each sender class, xij<=min(x0,E+sqrt(a*d)), and theta=U/A+xij/Z. The quota yields
 B_ij=m_i+d(d_i-o_i)<=max(d,c(1-d))*d_i,
 by the case split in V49B, and B_ij>=0. For an individually treated sender its incoming charge is at most
 min(c*a, theta*(max(d,c(1-d))*a+E*(1+U+E))).
For the rest class, let L bound its total deficit excluding the receiver. By V49's rounding sum argument the whole class contributes at most
 min(c*L, theta*max(d,c(1-d))*L+(1+U+E)*L*(E/A+(E+sqrt(E²+dE/4))/Z)).
Use L=1-D1-D2 if j is first or second, and L=1-D1-D2-d otherwise. Each of these charges is valid for the same routing.

Let C be their sum; beta=max(U+xij) over exterior sender classes. The receiver's own mass is bounded using (D1,D2) for first, (D2,D1) for second, or (d,D1) for rest. Let tau=(1+d-E-P(d))/2-Uown. V49's endpoint probability reserve argument pays every receiver if tau>0 and C<N(tau,beta)=(tau²-max(0,beta-tau)²)/2. The exact cover below proves these inequalities on D1>=D2>=D3>=0, D1+D2+D3<=.24, and 0<=d<=D3 for a rest recipient.

Interval cover: start with D1 in [0,.24], D2 in [0,.12], D3 in [0,.08], and d in [0,.08] when required. Repeatedly tighten using ordering and the sum constraint, rejecting only empty boxes. For each surviving box take upper endpoints for all assigned misses, own masses and cost rates; take upper d and lower d for the appropriate factors in C, lower d for the rebate and reserve, and upper d for P. The checker splits the widest dimension in half until the rational lower margin is positive. Every split covers its parent and tightening retains all feasible points. The resulting 94+10+5=109 accepted boxes establish the scalar claim. The proof uses only exact fractions and upward-rounded roots. The search fails for .245 under the same envelope; this does not prove that threshold impossible.

## V50C/D: terminal and coverage gap

The original 1760 last block would give T(14)<.564-11*.0513827=-.0012097 after its stronger conditional seed. With only our new seed .24, T(3)<.76, so the same final price leaves .1947903 rather than a contradiction. Even if all original terminal rows were repaired, this weaker seed cannot force the existing schedule to apply. A seed >.4347903 or a different valid schedule would suffice for this particular arithmetic step; neither has been proved at 998.

The new theorem does not show that every residual graph obeys V46's heavy budgets or has an original induced obstruction of rank <=17. A universal selector remains missing. Do not combine conditional theorems as if they were exhaustive.

## V51/V52 gate

The workflow checks the unmodified upstream arithmetic and the new exact cover. It also offers a separately labelled baseline rebuild of the published 1760 statement and fresh leanchecker replay. This verifies 1760 only, not a 998 theorem. No candidate unconditional statement at 998 exists to compare or submit. Do not send a new global record claim to Tao.

## V50B.2: extend the seed to all critical colours

The same proof and checker work with total deficit bound C0 in place of 1, total owned bound B=C0+E, and rest-sender budget C0-D1-D2 (minus d when the receiver is a rest row). No other estimate used D<=r. For C0=1.23 and seed=.23 the rational cover has 473,9,4 accepted leaves, respectively; the smallest positive margin is 2.2798213e-7. Thus any two-support frame with total normalized deficit <=1.23 must have its three largest deficits sum to >.23.

Fix a foreign full component anchor in a critical partial colouring as in V47B. Let S3 be the sum of its three largest integer private deficits. There are at most 3+D-1-S3 positive-deficit labels; therefore f>=r-D+S3-2. With b=floor(.23(r-1))-1, the new concentration bound gives f>=r+b-D whenever D-1<=1.23(r-1). Otherwise D>r+.23(r-1)>r+b, so the same inequality is automatic. This is now a bound for every foreign colour, not merely a low-D frame.

Retain V49B's minimum budget d0=floor(.315(r-1))+1 for good critical residues, and promotion from V47B for nongood colours (f<=2). Summing over the foreign colours of a fixed full component gives
 (g-1)*(r+b-2-d0)>=(b-2)*(r-1)-1.
For r=998, b=228 and d0=315, hence 909(g-1)>=225321 and g>=249. The total number of full components over all good colours is at least b(r-1)-1-2(r-g)+c_i>=225818, with c_i>=1. These count deductions are conditional on the inherited critical-pruning and routing graph lemmas, not an unconditional cutoff. They improve the V49B 138 and 107950 bounds.

The all-colour result still does not force any individual foreign colour to have at least 706 components, the convenient anchor-pair threshold from V48. No exhaustive terminal selector at 998 follows.

## V51 partial: independent kernel replay of every leaf

seed_kernel.py generates 595 exact Lean predicates, one per accepted interval leaf of both covers. Each predicate independently checks the upward square-root witnesses, six-step ownership bounds, positivity, receiver rebate and final reserve comparison. The adaptive cover itself is checked by Python exact fractions; its coverage and the graph reduction are not formalized by these predicates. The workflow compiles the scalar module and invokes fresh leanchecker on that module. This is a separate scalar check, not a Comparator result for the Erdős 617 statement.

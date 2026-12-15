# V40E — two-sided weighted integer-tangent improvement

Status: written mathematical derivation, exact arithmetic tests, not yet integrated or kernel-checked. Not a cutoff claim. Uses the two adjacent integer supporting inequalities from Tilley (2026), equation (5.1), DOI 10.5281/zenodo.25251931. The positive-side cancellation is related to our earlier V35 weighted tangent; no novelty claim.

Let Y have normalized mass K+d, let disjoint cliques C_i outside Y have mass 1-a_i, and independently include them with probabilities q_i. Normalize by rho=1/r; assume 1 <= K and K+number of cliques <= r. Write J=K+sum X_i, D=d-sum X_i a_i, T=K+sum q_i, mu=d-sum q_i a_i, c=sum q_i(1-q_i)a_i, v=sum q_i^2(a_i^2+rho), beta=Phi(Y)-K. Let Tcal be the expected newly included unordered edge mass between Y and the selected cliques and between distinct selected cliques.

For each outcome, both integer tangent bounds hold:
```
Phi(S) >= J-D^2-rho J(J-1)+2(1-rho J)D
Phi(S) >= J-D^2-rho J(J-1)-2rho(J-1)D.
```
The potential also equals Phi(Y)+sum X_i(1-a_i^2)-2(new edge mass).
Taking expectations, Var(D)=sum q_i(1-q_i)a_i^2, Var(J)=sum q_i(1-q_i), Cov(J,D)=-c. Combining the two inequalities gives
```
2 Tcal <= beta + mu^2 + rho(T^2-K) - v
          - 2rho c - 2 max((1-rho T)mu, -rho(T-1)mu).
```
This is an exact refinement of the weighted quadratic estimate. For a_i>=0, c>=0. If mu>=0, mu<=1 and rho*T<=1/2, then mu^2-2(1-rho*T)mu<=0. If mu<=0, set s=-mu; the negative tangent gives a further correction 2rho(T-1)s.

Uniform envelope: assume K>=3, rho<=eps, K<=T<=Tu, eps*Tu<=1/2, -H<=mu<=1, 0<=H<=1. For the negative branch, T^2-K-2(T-1)s >= (T-1)^2+1-K >=0 because T>=K>=3 and s<=1, and its derivative in T is 2(T-s)>=0. Consequently after replacing rho by eps and T by Tu, the remaining quadratic s^2-2eps(Tu-1)s is convex; its maximum on [0,H] is the maximum of its endpoint values. Dropping nonnegative v and 2rho c gives
```
2 Tcal <= beta+eps(Tu^2-K)+max(0,H^2-2eps(Tu-1)H).
```
Never subtract a term with eps in place of rho without this combined monotonicity argument. For a simpler convex endpoint bound in atEnd, if z bounds sum q_i and a bounds all a_i, take H=(a*z-d)_+ (when H<=1), Tu=K+z, and even drop the negative correction, leaving only (a*z-d)_+^2 plus the rank term. This removes the old max(d^2,(d-a*z)^2) for the applicable moment. Verify the range hypotheses for each invocation, especially before extending to heavy/pair estimates. No evidence yet that the improvement suffices at r=999.

Conditional full-row count: if the three largest integer deficits sum S3>0.413(r-1), then at most 3+r-1-S3 rows can have positive deficit because the total deficit is <=r-1. Thus at least S3-2 rows are full, at least 411 when r=999. This is conditional on re-establishing the seed certificate at 999; it is not an unconditional bound.

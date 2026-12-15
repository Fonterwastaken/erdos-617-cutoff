# V35C — exact reserve-clique correction and local sharpness

Status: written mathematical lemmas and candidate Lean proof; **not a cutoff 3800 proof**. No novelty or independent replay claim.

## 1. Sharpness of the local floor

For any prime r, take F_r^2. The r+1 directions partition all unordered pairs into parallel classes; merge horizontal and vertical directions as G, leaving the r-1 nonzero finite slopes as separate colors. Each remaining color is a union of r disjoint r-cliques; G contains the horizontal r-cliques. Every color has independence number at most r. With normalized mass |S|/r and potential phi(S)=2 mass(S)-rho^2 times the number of ordered G-edges including the diagonal, the union S of n horizontal rows has exactly n r^2 + r n(n-1) ordered G-edges including the diagonal. Thus phi(S)=n-rho n(n-1). This satisfies the local hereditary/Turan hypotheses used by Weighted.lean.

Choose Y as one horizontal row, n-1 additional full rows as C_i, and q_i=1. All a_i=0, mu=0, T=n, Vcorr=rho(n-1), Ccov=0. The ordered interaction is exactly rho n(n-1). Both corrected integer-tangent bounds equal that value. Replacing only rho(T^2-k) by 0.57 rho(T^2-k) is false on this model, even with no positive square. This is a local sharpness example, not a counterexample to Erdős #617: the model has r^2 vertices, not r^2+1.

## 2. Exact reserve correction

Under the hypotheses of weighted_exact, suppose a further clique X of mass 1-a is disjoint from Y and every C_i and k+1+|L|<=r. Put
  mu=d-sum q_i a_i,
  T=k+sum q_i,
  Vcorr=sum q_i^2(a_i^2+rho),
  Ccov=sum q_i(1-q_i)a_i,
  H=cross(Y,X)+sum q_i cross(C_i,X).
For b=0 or 1 define
  B_b=phi(Y)-k+mu^2+rho(T^2-k)-Vcorr
      -2b[mu(1-rho T)+rho Ccov].
The original corrected theorem bounds I by B_b. Apply it again to Y union X, with rank k+1 and residual d-a. The new interaction is I+2 sum q_i cross(C_i,X), and phi(Y union X)=phi(Y)+1-a^2-2cross(Y,X). Expanding and cancelling yields
  I <= B_b - 2[H-rho T+mu a-b(rho mu+a(1-rho(T+1)))].
Take the minimum over the original and the reserve bounds and both b values. This is an exact graph implication, not a new unconditional numerical coefficient. In particular with a=0, b=0, the gain is 2(H-rho T) if positive.

For the V35A proposed replacement, a sufficient reserve gain in the b=0 branch is H-rho T+mu a >= 0.215 rho(T^2-k). For b=1 the analogous condition includes the b correction. The actual field-level weights, availability of X, and inequality are unproved. Existing weighted calls may already use every available light row, in which case a disjoint reserve is not automatically available. It is not permissible to reuse a C_i as a reserve without rederiving its contribution.

## 3. Exact global obstruction to extending the sharpness model

Suppose a coloring on r^2+1 vertices contains a set S of r^2 vertices on which two distinct colors each induce a disjoint union of r r-cliques. Since an edge has one color, a clique from one partition intersects a clique of the other in at most one vertex. Counting the r vertices of each clique against the r parts of the other partition shows all intersections have size exactly one. For x outside S, if a color has no independent (r+1)-set, then x must be adjacent in that color to every vertex of at least one of its r cliques: otherwise choose one nonneighbor from each clique and add x. Thus both colors require a full clique adjacent to x, but the cliques intersect and the common edge to x cannot have both colors. Contradiction.

This proves an exact global rigidity phenomenon; a quantitative stability analogue on near-extremal partitions, rather than a constant change, is a candidate route. No lower bound of 43% on the required moment slack follows from this rigidity alone.

## 4. Gates

- V35B exact 1885 scalar guards at 3800: workflow reconstruction stage passed; kernel result separate.
- Prove reserve availability or derive another global correction at all 21 actual moment call sites; inspect Base, Frame, Simultaneous and extension hypotheses.
- Prove a quantitative near-affine stability/extension lemma, or certify an alternative payment/reinsertion architecture.
- Obtain the preceding selector schedule with rank <=13 and outside budget <=.001, independently of terminal witness.
- Recheck the terminal witness using only proven lemmas; generate exact scalar certificates and assemble a uniform theorem; verify comparison and standard axioms.
- No new claim to Tao until a material unconditional cutoff or independently verified new theorem is ready.

## 5. Upper limit on adaptive tangent selection

Let S be the Bernoulli-selected rows, J=k+|S|<=r, z=d-sum_{i in S} a_i with a_i>=0 and sum a_i<=A. Put F=z(1-rho J). The two deterministic tangent bounds can be minimized before averaging, giving the correction -2 E[max(0,F)], instead of -2 max(0,E F) in the two unconditional tangents. The gain is nonnegative by convexity.

If d<0 or d>A then F has constant sign, so there is no gain. Otherwise F lies in [-(A-d),d]. Write u=A-d, v=d. For any f in [-u,v], max(0,f)<=v(f+u)/(u+v) when A>0. Taking expectations and subtracting max(0,E F) bounds the Jensen gap by uv/(u+v)<=A/4. Thus the improvement in the moment is at most A/2, or .0005 when A<=.001. At A=0 the gain is zero. This applies only where the actual inserted cliques have total deficits <=A and J<=r. It cannot alone justify the .43 rank reduction at V35A's late moment fields.

## 6. Quantitative extension via cross-edge count

For one color, partition a set S into r nonempty blocks (not necessarily cliques). Let E be the number of edges of this color joining distinct blocks. For x outside S, let t_i count its nonneighbors in block i in that color. If all t_i>=t>=1, independently pick one such nonneighbor uniformly from each block. The expected number of monochromatic cross edges of the transversal is <= E/t^2. If E<t^2 the expectation is below one and some transversal has zero edges; adding x gives an independent (r+1)-set. Thus absence of a witness forces min t_i<=floor(sqrt(E)). This provides a quantitative necessary extension constraint for near-Turan partitions, but not a sufficient 43% moment improvement. For E=0 it recovers the full-neighbor clique condition. 

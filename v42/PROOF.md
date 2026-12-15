# V42A–C — exact local obstruction through rank 16; balanced-block contraction through rank 15

**Scope:** these are written graph proofs with exact scalar certificates, not a proof of global cutoff 999. The full graph proof has not yet been translated into Lean. No priority claim; the argument builds on Tilley (2026), DOI 10.5281/zenodo.25251931, the private-clique/potential/routing method and our earlier V41. We additionally use Brouwer's non-r-partite Turán theorem (1981; also Theorem 1.1 in https://people.maths.ox.ac.uk/scott/Papers/turanstability.pdf).

## Theorems

Assume a balanced r-colouring, r>=999. Write G for one colour graph and X for any subset.

1. If 1<=k<=16 and |X|=kr+1, then alpha(G[X])>k.
2. If 1<=k<=15, |X|=kr, and alpha(G[X])<=k, then X has a partition into k genuine monochromatic r-cliques in G. The second statement is a rigidity theorem at zero surplus, rather than a positive-excess obstruction.

These statements are about the original colour graph, not arbitrary supergraphs of it.

## 1. Improved support-surplus budget

Let rho=1/r, s=|X|rho, M the normalized unordered nonedge mass (pair mass rho²), Phi=2s-s²+2M, and delta=k-Phi. For |X|=kr+1 and k>=2, restrict each of the r-1 other colours to X. Each such colour graph H has alpha(H)<=r and omega(H)<=k (a clique in H is independent in G). Its complement is K_{r+1}-free and cannot be r-partite: some independent class would have size >=k+1, corresponding to a clique in H. Brouwer's theorem implies
  e(H) >= r*binom(k,2)+k+(k-1).
Here |X|>=2r+1, and the first two terms are the complement of the integer Turán number. Summing and expanding the potential gives
  delta <= rho*k*(k-3)+rho²*(4k-1) <= 208*rho+63*rho²
for 2<=k<=16. For |X|=kr, ordinary integer Turán suffices and gives delta<=rho*k*(k-1)<=210*rho for k<=15. The case k=1 follows from the original clique cap or the independence hypothesis.

Choose a minimum full closed degree pivot among remaining vertices, remove its residual closed neighbourhood and repeat. If a batch has mass v_i and its pivot full closed degree v_i+f_i, integration of full degrees over the batch gives at least v_i*(v_i+f_i). Pad to k batches. Thus
  delta >= sum ((1-v_i)^2+v_i*f_i).
As delta<1, there are exactly k nonempty batches and every f_i<2: for f_i>=2 the corresponding expression is >=1. Completing the square gives delta>=sum(f_i-f_i²/4)>=sum f_i/2. Hence a'=sum f_i<2 and delta>=a'-a'^2/4. The number of supports q(x) of any vertex is at least one, and the integer surplus A_actual=sum_x(q(x)-1) satisfies rho*A_actual=a'. On [0,2], z-z²/4 is increasing. The rational checks
  221-221²/(4*999)>208+63/999,
  223-223²/(4*999)>210
give A_actual<=220 in theorem 1, and <=222 in theorem 2, uniformly for r>=999.

## 2. Two bounds for independent transversals

For the k pivots, let C_i be the sole-support cliques and d_i=e(r-|C_i|), e=1/(r-1)<=E=1/998. Let Z be the multi-support vertices and Q=max q(x) over Z. If Z is empty, the partition into private cliques already proves the rigidity theorem or contradicts the excess. Otherwise 2<=Q<=k; set A=220 or 222 as above, B=(A-Q+2)E, ep=E+E². At least one vertex consumes Q-1 units of support surplus, so the mass of Z and the total deficits are both <=B. Pair masses now use e². The other-colour subset quota is M(S)>=mass(S)-1-e. It gives cross(C_i,C_j)<=d_i*d_j+ep.

Consider j>=2 nonempty lists, one from each of j different private cliques, and suppose every list has mass >m. We prove that an independent transversal exists if either
  m² >= (j-1)*B²/(2*j)+ep*binom(j,2)
or
  m² >= B²+4*(j-1)*ep.
For the first, choose one uniform point from each list. The sum of probabilities of crossing edges is strictly less than 1, since sum_{i<l} d_i d_l <= (j-1)B²/(2j).

For the second, let p_il be the probability of the event that the chosen i,l points are adjacent, and P(S) the probability of no bad pair among indices in S. Then
  sum_{l!=i} p_il < (d_i*(B-d_i)+(j-1)*ep)/m² <=1/4
when the numerator is nonzero (the trivial zero case is immediate). Independence of the pair event from all variables outside {i,l} gives
  P(S) >= P(S\{i}) - sum_{l in S\{i}} p_il P(S\{i,l}).
By induction on |S|, P(S)>=P(S\{i})/2 for all i in S: use the inductive inequalities P(S\{i,l})<=2P(S\{i}) in the displayed bound. Thus P(S)>0. This elementary recurrence avoids assuming independence of the overlapping bad-pair events.

Write L(j)=min((j-1)*B²/(2*j)+ep*binom(j,2), B²+4*(j-1)*ep). Both arguments are increasing in j. A multi-support vertex cannot admit an independent transversal of its missed lists in all its supported cliques, because the vertex plus those representatives would replace q pivots by q+1 points. Therefore its minimum missed mass is <=X0 whenever X0²>=L(Q). Also for q>=2 the union bound gives minimum miss <=(q-1)*p with p²>=B²/4+ep, and for q>=3 minimum miss <=(q-1)*p3 with p3²>=B²/12+3ep/4. The latter follows since both 1/(2q(q-1)) and q/(2(q-1)) are decreasing for q>=3.

## 3. Refined cost of an assignment

Assign every multi-support vertex to a support of smallest missed mass. Write O_i for its assigned set, o_i=mass O_i, G_i=C_i union O_i, m_i=M(G_i), and s_i=m_i+d_i-o_i. Quota gives s_i>=0 and sum(m_i-s_i)=e in theorem 1, zero in theorem 2.

Fix a receiver j and write o=o_j, S=B-o, H=A*E-o. The sum of owned masses outside j is <=S and their weighted support surplus <=H, since each assigned vertex consumes >=1 surplus unit. Their total internal missing mass is at most each of
  M1=(X0+S/2)*S,
  M2=p*H+S²/2,
  M3=p3*H+S²/2+max(0,E+B/2-p3)^2.
Here is the proof of the new third bound. For double vertices supported on i,l, their minimum missed mass is <=e+sqrt(d_i*d_l). Indeed the shifted inequality
  (x_i-e)(x_l-e)<=(d_i-e)(d_l-e)+e²
and d_i,d_l>=e imply this; if either row is full, the full-clique exchange argument gives a complete attachment to the other, so the bound also holds.

In row i split the owned mass into u_i of doubles and v_i of vertices with >=3 supports, and write z_il for the mass of the doubles with alternate l. Their missing-pair graph is triangle-free, since three independent doubles with the same two supports could replace two pivots. Mantel bounds the internal missing mass in each such group by z_il²/4. Thus relative to the trivial o_i²/2 allowance one saves sum_l z_il²/4. Cauchy-Schwarz gives
  sum_l z_il sqrt(d_i*d_l) <= sqrt(d_i*(B-d_i))*sqrt(sum_l z_il²) <= (B/2)*sqrt(sum_l z_il²).
The function B*x/2-x²/4 is increasing on [0,B], and sqrt(sum z_il²)<=u_i<=B. Therefore the cost in row i is bounded by
  (E+B/2)*u_i + p3*H3_i + o_i²/2 - u_i²/4,
where H3_i is the weighted support surplus of its >=3-support vertices. Sum over i!=j; put u=sum u_i and v=sum v_i. Then u+v<=S, sum H3_i<=H-u, and
  sum(o_i²/2-u_i²/4) <= u²/4+uv+v²/2 <= S²/2-u²/4.
The resulting quadratic in u is bounded by completing the square, giving M3. All three upper bounds hold for the same assignment.

## 4. Receiver-dependent routing and reserve

Any missing pair inside G_i has at least one multi-support endpoint. Its alternate supports J are nonempty, with |J|<=min(k-1,2Q-2). A simultaneous independent transversal of the two endpoints' common missed lists in these alternate cliques would replace |J|+1 pivots by |J|+2 independent points. Thus some common list has mass <=P, with P²>=L(min(k-1,2Q-2)) by section 2; if |J|=1 the list must be empty. Writing w_l(x)=1-missedMass(x,C_l), the common list mass is >=1+d_l-e-w_l(x)-w_l(y). Route the pair once to a recipient l for which
  w_l(x)+w_l(y)>=1+d_l-E-P.
Let c_j be incoming pair mass at j and beta=B-o+X0. Since the sender-owned masses total <=B-o, the incidence mass of any external endpoint is <=beta. Set f_x=e*n(x)/beta where n(x) counts incident pairs routed to j. Thus 0<=f_x<=1. Add exterior vertices independently to G_j with probabilities xi*f_x. Apply the original subset quota, charging all pairs to O_j and among added vertices as missing. Exactly as in V41, this gives
  s_j >= 2*xi*tau*U-2*xi²*U², U=c_j/beta, 0<=xi<=1,
where tau=(1+d_j-E-P)/2-o. Since m_j<=X0*o+o²/2 and s_j>=0, we have d_j>=o*(1-X0)-o²/2. Use the smaller
  tau0=(1-E-P)/2-o+(o*(1-X0)-o²/2)/2.
Let N=(tau0²-max(0,beta-tau0)²)/2. The exact certificates prove tau0>0 and min(M1,M2,M3)<N for all o in [0,B]. Hence c_j<N. If c_j>0, choosing xi=1 when U<=tau0/2 and xi=tau0/(2U) otherwise yields s_j>c_j. For the first case, if beta<=tau0 then 2*tau0-2*U>=beta, and equality would force c_j=N; if beta>tau0, c_j<N implies U<tau0-beta/2. For the second case s_j>=tau0²/2>=N>c_j. For c_j=0 we already have s_j>=0.

Since every missing pair is routed once, sum c_j=sum m_j. The positive-excess identity in theorem 1 is impossible. In theorem 2, if any missing pair exists then the strict inequality at a positive receiver contradicts sum c_j=sum s_j. Thus all m_i=0. All parts are cliques of size<=r, and their k sizes total kr, so every part has size r. This proves both written theorems.

## 5. Exact interval certification

For the rank-16 theorem use K=16, A=220; for the balanced theorem use K=15, A=222. This dominates every smaller rank in each theorem. For each integer Q=2,...,K, round the four square roots X0,p,P,p3 upward to multiples of 1e-9, verify their squared inequalities, and divide o in [0,B] into equal intervals. tau0 is decreasing and positive by the verified conditions, beta is decreasing, N increases with tau0 and decreases with beta. Each M_i is decreasing in o. On [lo,hi], certify the stronger inequality using tau0(hi), beta(lo), min(M_i(lo)). The Python verifier uses 256 intervals for each Q, hence 3840 + 3584 exact interval tests. The Lean scalar certificate independently uses 64 intervals per Q, hence 960 + 896 stronger rational tests. Both are finite arithmetic checks; the graph theorem is not a kernel theorem.

## 6. Contract any small tight support subset

After V41's initial deletion has lowered the independence bound to h<r, suppose a current pivot subset I of size 1<=k<=15 has exactly D_I=sum_{i in I} b_i internal doubles. Its induced set X of vertices all of whose supports lie in I has size kr and alpha<=k (retain untouched pivots). Theorem 2 partitions X into k genuine r-cliques. Each contains exactly one original pivot from I since those k pivots are independent. Delete the cliques successively: with current independence bound h'<r, an independent set of h' outside a full r-clique cannot block every point of it, since each outsider has at most one neighbour in the clique. Thus deletion lowers the bound to h'-1. The untouched pivots survive, every outside vertex has a surviving support, and support counts remain one or two. Recompute the private cliques and deficits. The reduction can be repeated until there is no tight subset of at most 15 labels or the core is contradicted by theorem 1.

This is a cost-zero contraction of tight small regions, not merely an orientation count. It does not show that a large residual core must have a small tight subset. See LIMITS.md.

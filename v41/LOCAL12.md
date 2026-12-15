# V41D — local rank twelve obstruction at 999, including arbitrary multiple supports

Status: written graph proof and exact rational certificates, not a proof of the global cutoff. The greedy full-degree stability argument and quota averaging are adapted from Tilley (2026), DOI 10.5281/zenodo.25251931, sections 5.4 and 3. The support-surplus split and local obstruction are the proposed new combination; priority not independently checked.

## Theorem

Let r>=999. In a hypothetical balanced r-colouring (every r+1 vertices see every colour), no induced set of kr+1 vertices can have independence number <=k in any one colour graph for 1<=k<=12. In particular every positive-excess subset of current support labels has at least 13 labels. This also covers graphs with vertices having more than two supports.

Proof for k=1 is the clique cap. For 2<=k<=12, restrict to X of exactly kr+1 vertices. Every other colour has alpha<=r. Put rho=1/r, s=k+rho, and normalize unordered pair mass by rho^2. The integer Turan bound for each of the other r-1 colours gives at least r*binom(k,2)+k edges. Thus for Phi=2s-s^2+2*nonedgeMass and delta=k-Phi,
 delta<=rho*(k(k-1)-2)+rho^2*(2k+1)<=130*rho+25*rho^2.

Choose a pivot of minimum full closed degree among remaining vertices and delete its residual closed neighbourhood. The pivots are independent. If a batch has mass v_i, and its pivot full closed degree mass is v_i+f_i, integration of full closed degrees over the batch gives at least v_i*(v_i+f_i). Pad with empty batches to k. Hence
 delta>=sum [(1-v_i)^2+v_i*f_i].
Since delta<1, there are exactly k nonempty batches, and every f_i<2 (otherwise the corresponding term is >=1). Completing the square gives delta>=sum(f_i-f_i^2/4)>=sum f_i/2. Therefore a'=sum f_i<2, and delta>=a'-(a')^2/4.

Let q(x) be the number of these pivots that x sees (closed). Maximality gives q(x)>=1; the total integer support surplus A=sum_x(q(x)-1) satisfies rho*A=a'. If A>=135, monotonicity of z-z^2/4 on [0,2] would give delta>=135*rho-135^2*rho^2/4, contradicting the upper bound because 5>(135^2/4+25)/999. Thus A<=134. This argument is uniform in r, not a test just at r=999.

Now normalize by e=1/(r-1)<=E=1/998, epsilon=E+E^2. Let C_i be the sole-support cliques, d_i=e(r-|C_i|), and Z the vertices having at least two supports. These are cliques by the pivot exchange, of size <=r. Write Q=max q(x) over Z. Z cannot be empty since X has kr+1 vertices. Thus 2<=Q<=k<=12. Since at least one multi-support vertex consumes Q-1 units of support surplus,
 |Z|<=134-(Q-2)=136-Q.
Put B=(136-Q)E. The mass of Z and the sum of all deficits are <=B; the weighted support surplus e*A<=134E.

For two private cliques, crossing mass <=d_i*d_j+e+e^2 by the other-colour subset quota. For a multi-support x with q supports, let m_x be its smallest missed mass in any supported private clique. If positive, choose independent uniform points from its missed lists. If their expected number of crossing edges is <1, there exists a mutually nonadjacent choice; with x and untouched pivots this contradicts alpha<=k. Hence
 m_x^2 <= (q-1)*B^2/(2q)+epsilon*binom(q,2).
In particular m_x<=X0 and m_x<=(q-1)*p for certified upper witnesses
 X0^2>=B^2/2+epsilon*binom(Q,2),
 p^2>=B^2/4+epsilon.
The second inequality follows by dividing the first bound by (q-1)^2 and using q>=2.

Assign every x in Z to a support of minimum missed mass. Let o_i be its row's added mass, m_i the internal missing pair mass, and s_i=m_i+d_i-o_i. The quota yields s_i>=0 and the exact mass count gives sum(m_i-s_i)=e>0. The total internal missing mass is bounded by
 M=min((X0+B/2)*B, p*134E+B^2/2).
The second bound charges all private/multi-support pairs via the weighted support surplus, and all pairs within Z by B^2/2.

Consider a missing pair in an assigned row i. At least one endpoint is in Z. Let J be the union of their alternate supports (excluding i); 1<=|J|<=min(11,2Q-2)=Jmax. For every j in J, consider their common missed list in C_j. An independent transversal of these lists together with the pair replaces the |J|+1 involved pivots by |J|+2 vertices. If a list is empty its mass is zero. Otherwise the same union bound as above shows at least one of the lists has mass <=P, provided
 P^2>=B^2/2+epsilon*binom(Jmax,2).
(For a single list it must be empty.) Writing w_j(x)=1-missedMass(x,C_j), the common miss list has mass >=1+d_j-e-w_j(x)-w_j(y). Thus there is a possible destination j with w_j(x)+w_j(y)>=1-E-P=2t. Route each missing pair to one such destination.

Some destination has incoming pair mass c_j>s_j. For its incident pairs put f_v=e*n(v)/beta, beta=B+X0. A multi-support vertex has incident mass <=X0+B, a private vertex <=B. So 0<=f_v<=1. Adding exterior vertices to G_j with independent probabilities xi*f_v and using the other-colour subset quota yields
 s_j>=2*xi*tau*U-2*xi^2*U^2,
 tau=t-B, U=c_j/beta, 0<=xi<=1.
This is the same reserve computation as V41B: the linear term comes from the sum of the endpoint w_j values minus the owned mass; the quadratic term bounds all missing pairs among the new vertices.

It follows that s_j>=c_j whenever 0<c_j<=N, with
 N=(tau^2-max(0,beta-tau)^2)/2,
 tau>0 and N>0. Proof: use xi=1 if U<=tau/2 and xi=tau/(2U) otherwise. If beta>tau, c_j<=N forces U<=tau-beta/2; if beta<=tau, the inequality in the first case is immediate. In the second case the lower bound is tau^2/2>=N>=c_j.

Finally for every Q=2,...,12 the exact rational witnesses in LocalRank12.lean prove M<N. They use the conservative k=12 rank and surplus bounds for all k<=12. Thus c_j<=M<N, contradiction.

## Relation to the global target

Every positive-excess support subset I now has at least 13 labels, at least one label with deficit >.108(r-1), and more than .194(r-1)-1 total deficit. The proof does not show that a minimal positive-excess subset must have <=12 labels. The missing global step is to force such a small subset or to extend the robust routing argument to the modified heavy graph (where added edges change the clique and quota hypotheses). The rank twelve theorem does not apply to a graph enlarged by arbitrary artificial edges without a new perturbation lemma.

# Standalone written proof of the initial credit 0.204

This note proves the graph-theoretic input to V32 using the exact rational certificate `pair_204.json`. It is a written proof, not a Lean theorem. It does not depend on the critical-component reductions of V1–V20. The marking and truncation method extends Svyable's one-fifth argument and earlier work by Sneiderman and collaborators; see the pinned references in README.md.

## 1. Pivot existence (Larmer/Davis argument, reproduced for completeness)

Suppose a counterexample to P(r) exists, r >= 3, with N=r²+1 vertices. Every colour graph has independence number at most r and clique number at most r (a clique of r+1 in one colour omits each other colour). Choose a colour graph G with e(G) <= rN/2, by averaging. To prove that G contains K_r, suppose all its cliques have size at most r-1.

For weights w in [0,1]^N, maximize the continuous function

    E(w)=r sum_v (2w_v-w_v²) - sum_{ordered adjacent (u,v)} w_u w_v.

At w=(1/2,...,1/2), E>=rN/2. At a maximizer, each positive w_v satisfies r w_v + sum_{u~v}w_u=r, by the one-coordinate first-order condition (at the upper endpoint w_v=1 the derivative is nonpositive, and maximality makes it zero). Multiplying by w_v and summing gives E(w)=r sum_v w_v; hence 2 sum_v w_v>=N.

Take an independent set I of maximum cardinality in the positive support of w, maximizing its sum of weights among these sets. Every positive-weight vertex is in the closed neighbourhood of some i in I. The private positive-weight vertices of i (those seeing only i in I, using closed neighbourhoods) form a clique, or two could replace i. Their individual weights are <=w_i, or one could replace i and improve the weight. Count every positive weight twice: vertices with >=2 supports already have their weights counted twice by the supports; a vertex with unique support i is counted once at its own weight and once at w_i. Consequently

    2 sum_v w_v <= sum_{i in I} [w_i + sum_{u~i}w_u + |private(i)| w_i]
                  <= r |I| <= r²,

because |private(i)|<=r-1 and the stationarity relation holds at i. This contradicts N=r²+1. Thus there is a monochromatic clique P of size r.

For each of the other r-1 colours, P is independent and each vertex outside it must have a neighbour in P in that colour, or P plus the vertex omits the colour. The r edges from an outside vertex to P imply it has one or two such neighbours in each foreign colour, and can have two in at most one foreign colour. Thus the sum, over foreign colours, of double-support counts is at most r²+1-r. At least one foreign colour has at most floor((r²+1-r)/(r-1))=r double-supported vertices. Use that graph H below. Pivot vertices themselves have exactly one closed support.

## 2. Graph hypotheses and notation

H has r²+1 vertices, independence and clique numbers at most r, and an independent anchor set P of size r. Every vertex has one or two anchors in its closed neighbourhood; let B<=r count those with two. The singleton support sets C_i are disjoint cliques: a nonadjacent pair in one set replaces its anchor to enlarge P. Set d_i=r-|C_i|. Then d_i>=0 and sum_i d_i=B-1. Let m and n be the largest and second-largest d_i. For any W, f(W) denotes the number of unordered nonedges in H[W]. For every foreign colour the number of edges on W is at least |W|-r: deleting one endpoint for each edge leaves an independent set. Since foreign colours are disjoint,

    f(W) >= (r-1)(|W|-r).                                      (1)

On C_i union C_j this implies e(C_i,C_j)<=r-d_i-d_j+d_i*d_j <= r+d_i*d_j. We prove m+n>0.204r uniformly for r>=3000; in particular this holds for r>=9500.

## 3. Certificate conditions

Assume m+n<=gamma*r, gamma=51/250. Fix a certificate band [l,u] containing m/r and put h=min(u,gamma-l). Put epsilon=1/3000, rho=1/r<=epsilon. All nonmaximum rows have d_i/r<=h. Choose the positive rational coefficients w,v,A,F from the band (integer numerators divided by 10^7). Define

    Q=max(w+A,v+F),
    c=1-2epsilon-w-2Q, c'=1-2epsilon-v-2Q,
    t=(v+F/2)/(1-epsilon), x0=max(0,(l-t)/(1-t)).

The 21 closed bands cover [0,gamma]. The exact rational checker verifies all of the following (and positivity):

    wv>epsilon+uh, v²>epsilon+h²,
    (1-epsilon)(A-u)>wA+A²/2,
    (1-epsilon)(F-h)>vF+F²/2,
    1-2epsilon-w-A>0, 1-2epsilon-v-F>0,
    Q<1, 0<t<1, x0<A,
    c>A, c+l>2A, c'>F, c'>2F,
    Q(c'+h)>h, Q(c+u)+cx0-x0²/2>u.                       (2)

These inequalities are checked at a fixed upper bound on rho, not by sampling r.

## 4. Assignment, marks, and charging

Designate a maximum-deficit row as row 0. Write w_i=w for that row, v otherwise. A hole of x in a set is a member not in the closed neighbourhood of x. Put p_i=floor(w_i*r)+1. By (1),(2), p_i*p_j>e(C_i,C_j) for every distinct pair of rows (for pairs not involving row 0 use h²). Therefore any p_i vertices in C_i and p_j vertices in C_j contain a nonadjacent cross pair. A double-supported vertex cannot have at least p_i holes in each of its two support rows: such a cross pair, the vertex and all other pivots would be independent of size r+1. Assign it to a support row with at most w_i*r holes in C_i. Assign all singleton vertices to their unique row. The resulting parts T_i=C_i union X_i partition the vertices. Put x_i=|X_i|; sum x_i=B.

Let H_i=floor((|C_i|+p_i-1)/2) and mark in M_i all vertices outside T_i with at most H_i holes in C_i. Every nonedge within T_i has an endpoint marked in some M_j: otherwise, for each additional support row j of the two endpoints (at most two), the endpoints both lie outside T_j and have at least H_j+1 holes each there. They share at least p_j holes in C_j. Pick one common hole per additional support row, nonadjacent if there are two rows. These choices, the two nonadjacent endpoints, and the pivots outside the union of their supports form an independent set of r+1 vertices. Contradiction. The case of zero additional supports uses just the endpoints and other pivots.

For s assigned outsiders in row i, the upper bound on the number of nonedges on their union with C_i is w_i*r*s+s²/2. The lower bound from (1) is (r-1)(s-d_i). If x_0>A*r, choose s=floor(A*r)+1 and z=s/r in (A,A+epsilon]. Then (1-epsilon)(z-u)-wz-z²/2 is positive at A by (2), and increasing on that interval by the derivative guard in (2). This contradicts the two bounds. Thus x_0<=A*r. The same argument gives x_i<=F*r for i!=0. Every vertex in its own part now has at most Q*r holes there.

Summing the lower and upper bounds on all rows except row 0 gives

    (r-1)(m-x_0+1) <= (v+F/2)r(B-x_0).

If m>=x_0, divide by r², use B<=r, rho<=epsilon and drop +1; if m<x_0 the resulting inequality holds directly. In both cases m/r-x_0/r<=t(1-x_0/r), so x_0/r>=x0 (where x0 is the rational band constant).

For each row let z=d_i/r, y=x_i/r, b_i=|M_i|, c_i=c in row 0 and c' elsewhere. Set

    L_i=floor(2(r-1-H_i-x_i-Qr)+1).

Since H_i<=(r-d_i+w_i*r)/2, we have L_i>=r(c_i+z-2y)>=0 by (2). For any integer k<=min(L_i,b_i), add k marks from M_i to T_i. The new nonedges number at most (H_i+x_i)k+k(k-1)/2. Subtract this from (1) on the enlarged part. The definition of L_i gives

    f(T_i)>=(r-1)(x_i-d_i)+Qr*k.                           (3)

If b_i>L_i, take k=L_i in (3), and combine with f(T_i)<=w_i*r*x_i+x_i²/2. Rearrangement yields

    (1-rho)z >= Q(c_i+z)+(1-rho-w_i-2Q)y-y²/2,
    hence z>=Q(c_i+z)+c_i*y-y²/2.

The right side minus z decreases in z (Q<1), and increases in y on the relevant interval (c_i exceeds its cap). In row 0 the minimum is bounded below by the value at z=u, y=x0; in all other rows by the value at z=h,y=0. Both are positive by (2). Contradiction. Hence b_i<=L_i and (3) holds with k=b_i in every row.

Now sum (3) over all rows. Since sum_i(x_i-d_i)=1, total internal nonedges are at least r-1+Qr sum_i b_i. But each such nonedge has a marked endpoint and each marked endpoint has at most Qr holes in its own part. Counting with repetitions only increases this upper bound, which is Qr sum_i b_i. Contradiction for r>1.

This proves m+n>0.204r. In the normalized convention of the public proof, the remaining deficit outside the two largest rows is strictly below 1-0.204=0.796, because the total deficit is (B-1)/r<1. This is the exact `Spent` initial credit required by V32.

## 5. Scope

The written argument establishes the initial graph credit; `verify_pair.py` verifies its sufficient scalar conditions. It does NOT prove the downstream graph closure of the 9,500 candidate or supply a kernel-checked Lean theorem. That separate integration is explicitly represented by `Candidate9500.lean`.

# V43 — matching-based receivers and exclusion of one-heavy unit-deficit cores

## Status and scope

Written combinatorial proofs, with independently checkable scalar and integer conditions. This is NOT a uniform cutoff of 999. No claim of priority. The two-support frame, subset quota and missing-pair routing follow Tilley (2026), DOI 10.5281/zenodo.25251931, section 3; the proof below introduces receiver matching bounds and a separate treatment of very large senders.

Hypotheses: r>=999, a graph G with h independent pivots, 1<=h<=r and alpha(G)<=h. Each vertex sees one or two pivots (a pivot sees itself). Its private cliques C_i have size r-b_i, where b_i>=1 (full rows have been removed), and there are D<=r doubles, with D=1+sum b_i. Every subset S has at least (r-1)(|S|-r) nonedges. In the actual application G is an induced subgraph of a colour graph of a balanced colouring, so the other r-1 colours all have independence <=r, and G has clique cap r. No added/artificial edges are used.

All masses in this file are integer counts, not normalized.

## 1. Elementary pair and quota bounds

For two supports i,j, the number D_ij of doubles with exactly these supports satisfies D_ij<=b_i+b_j in a balanced colouring. Otherwise their two private cliques plus a suitable subset of those doubles give 2r+1 vertices with alpha<=2 by keeping the other pivots. This is impossible: the complement on these vertices is triangle-free and has independence <=r, hence is not bipartite. Each of the r-1 other colours has at least r+2 edges there, since <=r edges have a vertex cover of size <=r, and r+1 edges cannot be a matching on 2r+1 points, so also have a cover of size <=r. A shortest odd cycle in the complement has length 2s+1>=5, is chordless, and any outside vertex has <=s neighbours on it. Mantel on the other 2(r-s) vertices gives at most (r-s)^2 edges, hence total <=r²-s²+2s+1<=r²+1. But (r-1)(r+2)>r²+1. The cases h<=2 therefore cannot occur in a positive-excess core.

If x is a double with supports i,j, let x_i,x_j be its missed counts in the private cliques. The two missed lists are completely joined by the pivot exchange. Applying the subset quota to C_i union C_j and to that union with x gives
  E(C_i,C_j)<=(b_i-1)(b_j-1)+(r-1),
  (x_i-1)(x_j-1)<=(b_i-1)(b_j-1)+1.
Assign x to a support of minimum missed count. Let O_i be the assigned doubles, o_i=|O_i|, G_i=C_i union O_i, m_i the nonedges in G_i, and s_i=m_i+(r-1)(b_i-o_i). The quota gives s_i>=0 and
  sum(m_i-s_i)=r-1.

Route each missing pair of G_i to an alternate support j. For a pair {x,y}, its possible destinations are the alternate supports of its double endpoints. If just one, their common missed list there is empty (two pivots replaced by three points). If two j,k, the two common missed lists are completely joined (three pivots replaced by four points). Put P_j=floor sqrt((b_j-1)^2+r-1). By Cauchy-Schwarz, the real (unrounded) product of these thresholds is >=(b_j-1)(b_k-1)+(r-1). Therefore there is a destination j with common missed count <=P_j. Every pair routed to j has sum of its endpoint degrees into C_j at least r-b_j-P_j; when there is just one possible destination it has sum >=r-b_j. Use any such routing, once per pair. Its receiver graph R_j is simple, with edges inside disjoint sender parts G_i, i!=j. Write c_j=|E(R_j)|. Thus sum(c_j-s_j)=r-1.

## 2. A matching bound for each small receiver

Assume 1<=b=b_j<=9. The minimum-miss assignment to j has each miss <=1+sqrt((b-1)(r-2)+1)<=1+.09r, since 8(r-2)+1<=(.09r)^2 for r>=999. A hypothetical b+1 assigned doubles would give a set of r+1 vertices with at most (b+1)(1+.09r)+binom(b+1,2)<=.9r+55<r-1 nonedges. Hence o=o_j<=b. Put t=b-o>=0 and m=m_j. We have
  m<=o*(1+.09r)+binom(o,2), P_j<=.034r.
The second inequality follows by squaring (b-1)^2+r-1<=r+63<=(.034r)^2.

Suppose R_j contains t+1 disjoint pairs. Let s=t+1, and add their 2s distinct endpoints W to G_j. Their total degree into C_j is at least s(r-b-P_j). The nonedge quota on G_j union W, charging all W-internal pairs as nonedges, gives
  s(r-b-P_j)<=m+(r-1)t+2s(1-t)+binom(2s,2)
             =m+rt+2t+3.
Thus r<=(t+1)(b+P_j)+m+2t+3. The right side is bounded by the convex quadratic
  (t+1)(b+.034r)+(b-t)(1+.09r)+(b-t)(b-t-1)/2+2t+3.
At t=0 this is <=.844r+57; at t=b it is <=.34r+111. Both are <r for all r>=999. Convexity on [0,b] contradicts the preceding inequality. Consequently nu(R_j)<=b_j-o_j, where nu denotes maximum matching size.

If in addition every sender owns <=.9r doubles, then the maximum degree of R_j is <=r-2. At a double with alternate j, the incident routed pairs number at most (o_i-1)+(1+.09r)<=.99r<=r-2. At any other vertex they number at most D_ij<=b_i+b_j<=r-2, since h>=3 and all other deficits are positive. By Vizing's edge-colouring theorem, R_j decomposes into at most r-1 matchings. Therefore
  c_j<=(r-1)(b_j-o_j)<=s_j.
All receivers with b<=9 are paid simultaneously, regardless of the large deficits, subject to the explicitly stated ownership bound. This is an actual receiver bound, not an assertion that the old selector's capacity factor can be replaced everywhere.

## 3. Complete exclusion of a one-heavy core with all other deficits equal to one

Assume there is a distinguished row H, and every i!=H has b_i=1. The value b_H may be any positive integer. No ownership cap is assumed. By the shifted double bound, every double assigned to a light row misses at most two of its private vertices. If its miss there is two, its miss in the other support is also exactly two (both >=2 and product after subtracting one is <=1). Each light row owns at most one double, as in section 2. Thus m_i<=2. The matching lemma gives nu(R_i)<=1-o_i. Saturated light rows receive no pairs. Unsaturated light rows have s_i=r-1 and their R_i is empty, a star, or a triangle: a simple graph with no two disjoint edges has this form.

All edges of a nonempty star or triangle come from one sender part. For a light sender there are at most two missing pairs. For a heavy sender a triangle has at most three edges. At the centre of a star sent from H to j, if the centre is private or is a double not supported at j, every neighbour is a double with supports H,j. Thus the degree is <=D_Hj<=b_H+1<=r-2. If the centre is a double x with alternate j, it misses at most two private points of C_H, since b_j=1 and the assignment minimizes misses, and has at most o_H-1 other owned doubles as neighbours in the missing-pair graph. Consequently its star has size <=o_H+1.

First handle o=o_H>=r-1. Any overloaded light recipient (c_j>r-1) must have such a star of at least r edges, with centre x_j in O_H and alternate j. The centres of different overloaded recipients are distinct. Each of these centres has at most o+1<=r+1 possible incident missing pairs of the described kind, and at least r are routed to its own recipient. In particular at most one of the o-1 potential pairs to other owned doubles is absent from its own star: at most two of its star edges can be private/double, hence it has >=r-2 edges to other owned doubles. If there are l overloaded light recipients, each pair of their centres is absent from at least one of the two stars (it is routed at most once). Hence binom(l,2)<=l and l<=3. Each overload is <=2, so total positive light overload <=6. Heavy incoming c_H<=2(D-o)<=2, since every sender to H is light and owns at most one double. With s_H>=0, the sum(c_i-s_i)<=8 contradicts r-1.

Now o<=r-2, so the star bound gives c_j<=s_j for every light recipient. It follows that
  c=c_H>=r-1+s_H>=r-1.
There are at most D-o light-owned doubles, and each generates at most two incoming pairs at H. Therefore c<=2(D-o)<=2(r-o), giving 2o<=r+1. Every incoming pair at H is private/double, from a distinct light row or the same light row's single owned double. Its unique destination is H. Let n2 be the number of these light senders with two incoming pairs. Then c<=D-o+n2, so n2>=o-1. Each of the n2 doubles misses exactly two in its own private clique and hence exactly two in C_H.

For any set W of exterior vertices of G_H, the subset quota gives
  s_H >= sum_{x in W}(b_H-o-1+deg_G(x,C_H)) - binom(|W|,2).
If o>=7, choose six of the n2 doubles (n2>=6). Each degree into C_H is r-b_H-2. Hence
  s_H>=6(r-o-3)-15>=3r-36>2r>=c,
contradicting c>=r-1+s_H.
If o<=6, c>=r-1 implies at least ceil(c/2)>=3 distinct light senders. Choose one incoming pair from each of three senders; their six endpoints are distinct. Each pair's sum of degrees into C_H is >=r-b_H by the unique-destination property. Thus
  s_H>=3(r+b_H-2o-2)-15>=3r-54>2r>=c.
Again a contradiction. This proves exclusion of the entire one-heavy/unit-deficit class for r>=999 (indeed many numerical steps hold for smaller r).

The count-only obstruction in V42/LIMITS.md (one deficit 413, 585 deficits one, 999 doubles at r=999) now cannot be realized in the balanced colour graph with the stated frame hypotheses. This is not a full global proof: several non-unit deficits can remain, and the argument for the sole heavy receiver does not generalize automatically.

## 4. Submission gate

Full graph proof above is written, not kernel-certified. Lean file checks only arithmetic and integer implications. In particular no theorem Erdos617.uniform with threshold 999 is provided. Do not send a new global cutoff claim to Tao.

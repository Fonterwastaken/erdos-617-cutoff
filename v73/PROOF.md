# V73 — foreign-colour incidence constraints retained under minimal-core deletion

Status: new necessary constraints on **actually coloured** cores, not a proof of cutoff 998. The ordinary hereditary missing-edge quota loses information about which foreign colour supplies each missing edge. V73 keeps this information. No novelty or priority claim. V72's complete residual construction passed run 49879018386, with 87 audited declarations.

## 1. General missing-colour moment theorem

Take any induced subset of an original hypothetical balanced colouring: every r+1-set contains all r colours. Fix the selected colour G, and a G-clique C of size r-b, with b>=1. Let R=r-1. Let W be any set outside C. For x in W write d(x)=deg_G(x,C) and
    M_x={foreign colours k not used on any edge from x to C},
    W_k={x in W:k in M_x}, n_k=|W_k|, M=sum_k n_k.
Since only |C|-d(x) edges can carry foreign colours, even allowing repeats,
    |M_x|>=max(0,b-1+d(x)), M>= (b-1)|W|+sum_x d(x).

For every foreign k, the k-colour graph on W_k has independence <=b. Otherwise an independent set of b+1 vertices in that colour, together with C, is an r+1-set omitting k. Turan's theorem for the complement gives, for every integer a>=0,
    e_k(W_k)>=a*n_k-b*a*(a+1)/2
(the integer tangent at n=ab or (a+1)b), as well as e_k(W_k)>=(n_k^2/b-n_k)/2.
These edge sets for different k are disjoint, and all their edges are nonedges of G in W. Hence, with m(W) the unordered G-nonedge count,
    m(W)>=sum_k max(0, max_a (a*n_k-b*a*(a+1)/2))
and in particular
    2*m(W)>=2*a*M-b*R*a*(a+1) for every integer a>=0;
    2*m(W)>=M^2/(b*R)-M.
The latter uses Cauchy-Schwarz on the R actual foreign colours, including unused ones. These inequalities are valid for every W, not just for ownership rows. They can be used after every induced deletion in V66/V72 if one keeps the inherited original colour labels. One must not assume them for an arbitrary graph defined only by the old summed quota.

## 2. A concrete sharpened high-contact cap

Let t=|W|>0 and suppose each x in W has |M_x|>=c where c>=1 and c^2>bR. Put u=M/t>=c. Because 2*m(W)<=t(t-1), the previous theorem gives
    t*(u^2-bR)<=bR*(u-1).
The ratio (u-1)/(u^2-bR) is nonincreasing for u>=c: on multiplying positive denominators the required difference is
    (u-c)*((c-1)*u-c+bR)>=0,
since the second factor is >=(c-1)^2+bR-1>=0. Thus
    t <= bR*(c-1)/(c^2-bR).
This is a finite deterministic bound, even for contact thresholds below R/2 when b is sufficiently small; c=b-1+minimum actual G contact count is valid. It can replace the old high-contact cardinality estimates wherever a valid inherited foreign colouring is retained. It does not by itself pay every receiver in V62/V63.

## 3. Strictness of the new information: a local graph test at r=998

Take C a clique of 997 vertices and W an independent set of 100 vertices. Join each x in W to exactly 40 fixed vertices of C. This is a genuine simple graph on 1097 vertices, not a candidate full minimal core or a colouring.

It obeys the old hereditary quota on EVERY subset. For C union U with U subset W of size t,
    m(C union U) - 997*(|C union U|-998)
    = 997-40*t+t*(t-1)/2 >=177.
Removing any vertices of C can only increase that margin, since each removed vertex loses at most 100 missing pairs and the quota decreases by 997. There is no 998-clique. On this small vertex range the stronger piecewise Turan quota is exactly the same nontrivial tangent (or zero when the subset has size <=998).

But if its complement could be coloured by 997 foreign colours while preserving their independence cap 998, each x in W would miss at least 40 colours into C. Thus M>=4000, and the a=4 tangent in section 1 would force
    2*m(W)>=8*4000-20*997=12060.
In fact 2*m(W)=100*99=9900. Contradiction. The old quota does not detect this local obstruction; the individual-colour moment theorem does. This diagnostic is not a counterexample to the original conjecture or a full-core witness.

## 4. Deficit one: direct graph proof and Lean

When b=1, two distinct vertices x,y in W_k must have colour k on their edge, because C together with x,y has size r+1 and no other edge can supply k. Consequently the ordered pairs in W_k are disjoint between colours and are all ordered G-nonedges. This proves the exact integer moment bound
    sum_k n_k*(n_k-1)<=2*m(W)
without invoking Turan. Also each distinct pair of foreign colours is missing simultaneously at at most one exterior vertex (two such vertices would force their common edge to have two colours).

ColourIncidence.lean formalizes the forced colour on an exterior pair from the original r+1-set property, the ordered pair count, disjoint budget, integer tangent and exact diagnostic contradiction. The general b argument in sections 1–2 uses the standard Turan bound and is written mathematics; the passage from actual missing-colour cardinalities to all the sums has not yet been integrated into the Lean module. The corrected CI run [49883217392](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49883217392) at bde2dc87872d637b1c166ea105310f6b31dd4f9c passed the combined audit of 95 declarations. All eight V73 declarations have only standard Lean axioms. The initial runs failed on a local cardinality expression not folded for arithmetic; this was fixed. A later intermediate run had the old expected declaration count, also corrected. The actualMoment and missingCard declarations connect the deficit-one pair budget and the actual absent-colour count directly to the colouring. The general Turan/Cauchy argument and the diagnostic's whole-graph quota verification remain written proofs. Independent integer arithmetic checked all 101 values of t in section 3: minimum quota margin 177, required ordered pairs 12060, available 9900.

## 5. Remaining terminal obligation

The new constraint removes a genuine weakness of the quota-only abstraction. It does NOT prove that every minimal coloured core violates a moment bound or any of V66–V69. To use it in the final argument choose minimum rank among induced subsets of the original hypothetical colouring with the bounded-double support frame; all inherited foreign colours then persist in the class, and the V66 deletions stay in that class. No global terminal contradiction, unconditional cutoff 998, or independent Comparator run has been established.

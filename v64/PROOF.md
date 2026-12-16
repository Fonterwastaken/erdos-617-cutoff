# V64 — exact routing overload certificates

**Status: a new universal necessary obstruction in the bounded-double frame, not a proof of cutoff 998.** We replace the search for more scalar sufficient families by a precise Hall cut problem. The original graph-to-frame reduction, pivot exchange, and endpoint-sampling quota argument are inherited written results (V41/V49/V53/V62); the global graph theorem is not formalized. V63's corrected CI passed (49805981489). The public catalogue still lists the author-reported 1760* result: https://teorth.github.io/optimizationproblems/constants/101a.html.

## 1. Integer routing capacities on the actual graph

Take the original two-support frame with positive integer deficits, r>=998, R=r-1, and its minimum-miss assignment. Let M_i be the number of missing unordered pairs within enlarged row i, O_i its integer owned count, and S_i=M_i+R(b_i-O_i) its nonnegative integer reserve. The quota gives S_i>=0 and the positive-excess identity gives

    sum_i S_i = M-R,  M=sum_i M_i.

Let P be the set of all M missing pairs, each belonging to its original sender row. For each pair p choose its NONEMPTY set q(p) of allowed recipient labels from the original V49 routing test (one or two alternates with sufficiently small common missed list). Unlike V49, do not choose a single destination yet. Use a single fixed lower bound gamma_j on the sum of endpoint weights 1-missedMass(C_j) for every pair eligible at j. In particular V49 permits gamma_j=1+d_j-E-P_j. Let tau_j=gamma_j/2-o_j. Let beta_j be any upper bound on the normalized incidence (number divided by R) at an individual endpoint of all pairs eligible at j. This may be measured directly on the actual graph and need not be the same across recipients.

If tau_j>0 and beta_j>0, V49 independent sampling gives, for ANY subset of pairs assigned to j with eligible endpoints and incoming integer count k,

    S_j/R² >= F_tau_j(k/(R² beta_j)),
    F_t(z)=2t*min(z,t/2)-2*min(z,t/2)^2.

Here the sampling uses only the chosen pairs, and the same original graph and receiving row. If tau_j<=0, or if no pair is eligible, take capacity 0. Otherwise choose ANY integer capacity K_j>=0 satisfying

    K_j/R² <= F_tau_j(K_j/(R² beta_j)).

Because F_t is concave on the nonnegative axis and F_t(0)=0, every k<=K_j satisfies the same payment inequality. Thus every allowed routing of at most K_j pairs to j is fully paid by S_j. No bound on a heavy-owner mass, a mixed-miss threshold or an HH group count is needed as an extra assumption to DEFINE these capacities. The capacities can be zero or very small; their universal sufficiency is NOT implied.

Equivalently, for positive beta and tau, one possible capacity is the nonnegative integer part of R² times max(0,(tau²-max(0,beta-tau)^2)/2). Use rational lower tau and upper beta and exact rounding. This follows by the two branches of F, as in V41B. The attached implementation instead checks the displayed corner condition directly and binary searches its greatest feasible integer k up to M. Concavity makes the feasible integer counts an initial interval.

## 2. New structural obstruction: at least R UNPAID pairs across a single cut

For any recipient subset I define

    forced(I) = |{p in P : q(p) subset I}|,
    cap(I) = sum_{j in I} K_j.

**Theorem.** Under the frame and payment assumptions above, there exists a subset I such that

    forced(I) >= cap(I) + R.

Proof. Suppose every I has forced(I)<=cap(I)+R-1. Add R-1 dummy slots that every pair may use. All genuine slots at label j have capacity K_j, with eligibility determined by q(p). The enlarged Hall condition holds: a subset A of pairs can use at least cap(union_{p in A} q(p))+R-1 slots if A is nonempty, and its cardinality is no greater than the forced count of that union. Hall gives an injection into the genuine and dummy slots. Every genuine recipient is paid by S_j; hence at least M-(R-1) pairs are paid. But the total available reserve equals M-R, contradiction.

This is stronger than the assertion that one receiver or one capacity condition fails: the overload has an integer magnitude at least R, and it can be concentrated into a single cut. It handles arbitrary support types and routing flexibility at once, independently of any of the V62/V63 tables. The graph-to-payment premise remains the original sampling lemma. It does NOT prove that such an overload cut is geometrically impossible. The all-label cut may already be overloaded, e.g. if the numerical sampling capacities are collectively too weak.

## 3. Exact optimization interface

Build a bipartite flow network with source -> pair-type nodes (capacity multiplicity), pair-type -> allowed label (capacity M+1), label -> sink (capacity K_j). Pairs with identical allowed label sets may be aggregated, with no change of the maximum routed count. Every finite cut is equivalent, at its optimum, to a recipient subset I with all pair nodes whose options are contained in I on the source side. Its capacity equals M-forced(I)+cap(I). Hence

    M-maxflow = max_I (forced(I)-cap(I)).

This maximum is nonnegative (empty cut). The residual reachable labels yield a maximizing cut, and a feasible integer maximum flow provides a routed subset of size M minus this overload. This is a polynomial-time exact algorithm for a fixed explicit graph, not an enumeration of all graphs. The included seeded tests compare the algorithm and capacity arithmetic against exhaustive small synthetic instances. They are NOT evidence of universal graph coverage.

## 4. Verification gate

The Lean module proves the finite-slot fiber bound, the dummy-slot Hall cut deduction and the reserve obstruction. The mathematical sampling premise is stated explicitly via a conditional payment hypothesis, not replaced by an axiom or declared to hold without proof. The final universal geometric assertion needed for a cutoff would be that a suitable allowed routing and capacities can always be chosen with max_I(forced(I)-cap(I))<R. That assertion remains open, as does full original graph formalization. Consequently no global 998 theorem or valid Comparator check exists. No new claim to Tao is justified.

**Next mathematical target, not a proven step:** exploit the quota on the union of actual sender neighborhoods across a maximizing overload cut, rather than continue to generate independent row thresholds. A successful result must bound the entire cut, including I=all, and prove that every actual frame is covered. Merely making the flow verifier pass on synthetic instances cannot close this gap.

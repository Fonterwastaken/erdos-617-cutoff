# V89 — high-rank complete-attachment obstruction

Status: partial mathematical progress, NOT a global cutoff 998 or a completed publication gate. V88 audit [49929160144](https://github.com/Fonterwastaken/erdos-617-cutoff/actions/runs/49929160144) succeeded at badfe28557d6d084ded6d788af3fa81f571e6327 with 234 declarations and exact stability interval replay. The new V89 result uses only the hereditary quota, support exchange and the earlier unit-star structure, not Brouwer.

## 1. Statement

In the actual weighted minimal-core class of V77–V88, with r>=998, h independent pivots, hr+1 vertices, no r-clique, D nonprivate vertices, weighted excess E<=r and F=E-D, we have
    5h+3 <= 4r.
More precisely, if 4h>=3r, then
    5h+3+F <= 4r.                                     (89.1)
Thus at r=998, h<=797, improving the previous cap h<=872. This excludes every rank 798..872 for all budgets and arbitrary support sizes at r=998. It does NOT exclude every remaining rank.

Use C_i for the private clique of size r-b_i, b_i>=1, B=sum b_i=D-1, and a_i>=b_i+1 for the number of supported nonprivate vertices. These facts are the weighted minimality hypotheses already established in V77. Every independent set of vertices supported on a label set J has size at most |J|. The inherited quota is m(X)>=(r-1)(|X|-r), where m counts G-missing unordered pairs.

## 2. Cheap unit anchors

Call labels with b_i=1 unit labels. Write l for their number and k=h-l. By the V76/V77 unit-star argument, the exact-double support multigraph induced on unit labels is a disjoint union of isolated vertices, isolated edges, and nontrivial stars. Write z,p,c,d for the number of isolated vertices, isolated edges, nontrivial stars, and leaves of nontrivial stars. Thus l=z+2p+c+d and 2c<=d.

For completeness, the shifted-product inequality for an exact double on two unit labels gives (x-1)(y-1)<=1 for its two missed private counts, both positive by the no-r-clique hypothesis. Hence at least one endpoint has missed count <=2. Take its private clique plus that double as an r-anchor with at most two missing pairs. For another exact double incident to that endpoint, if it misses a private vertex at its alternate label, the pair of those two vertices is a tight independent replacement disjoint from the anchor. Padding it by untouched pivots forces at least r-b_i contacts from this pair into the anchor. The quota on the anchor plus the pair then implies m(anchor)>=r-b_i-3 (V77 section 6). This contradicts m<=2. So every other incident exact double is complete to its alternate private clique. In particular that alternate cannot be unit, because this would create an r-clique. Every unit-unit exact edge therefore has at least one endpoint of unit-subgraph degree one, proving the star structure, with no parallel unit edges.

Select one cheap endpoint from each isolated edge and all leaves from the nontrivial stars. Each leaf in a nontrivial star must be cheap for its incident edge: otherwise the center would have the cheap missed count and the preceding argument would contradict its other unit edges. These p+d selected labels are distinct and each has a cheap anchor A_i=C_i union {v_i}, m(A_i)<=2. Their anchor doubles are distinct. Every vertex outside A_i has at most m(A_i)+1<=3 G-neighbours into A_i by the quota on A_i plus one vertex. Any other incident exact double at a selected label is complete to its alternate nonunit clique by the same tight-pair argument.

## 3. Complete-attachment capacity

Assume 4h>=3r for the rest of the counting argument. Since b_i>=1 and B=D-1, each b_i<=D-h<=r-h<=r/4. Let i be nonunit and W any collection of exterior vertices complete to C_i. If |W|>=2b_i-1, choose a subset of 2b_i-1 such vertices. Its union with C_i has r+b_i-1 vertices and no missing cross pairs, so its missing count is <=binom(2b_i-1,2)=(2b_i-1)(b_i-1). The quota demands at least (r-1)(b_i-1), impossible since 2b_i<r and b_i>=2. Thus
    |W|<=2b_i-2.                                      (89.2)
This cap concerns all complete attachments, including higher-support vertices.

## 4. High supports cannot be confined to cheap labels

Let v be a vertex of support size s>=3. Its contribution s-2 to F gives s<=F+2<=r-D+2<=r-h+1. It is not any cheap anchor's exact double, and is outside each selected unit private clique. For each selected label in its support it therefore misses at least r-4 vertices of the private clique.

If all its supports are selected cheap unit labels, choose a missed private representative at each, successively, avoiding G-edges to earlier representatives. Each earlier representative is outside the current cheap anchor, so forbids at most three choices there. There is room because
    3(s-1)<=3(r-h)<=3r/4<r-4
for r>=998. The representatives are independent and nonadjacent to v; together with v and the untouched pivots they give h+1 independent vertices, impossible.

If exactly one support j is not a selected cheap label and v misses any private vertex there, select that missed vertex first and then use the same greedy argument for the other labels. Again impossible. Thus in this case v is complete to C_j, and j must be nonunit (otherwise an r-clique forms).

Call higher-support vertices of this last kind special. Write t for the number of all higher-support vertices and t0 for the number of special ones. Every nonspecial high vertex has at most s-2 cheap incidences, and every special one has s-1. Thus the total cheap incidences from higher-support vertices are at most F+t0. We also have t<=F, and the total high-support incidence count is 2t+F. Split it as Iu+In=2t+F into unit and nonunit incidences.

## 5. Charge one extra incidence per cheap label

Each of the p+d selected cheap labels has a_i>=2 and has exactly one incident unit-unit exact double. Select another supported vertex. If it is exact-double, its alternate is nonunit and it is complete to that alternate private clique by section 2. These selected mixed exact doubles are distinct because each has only one unit endpoint. If the selected vertex has higher support, charge its incidence at this cheap label; the total of these charges is at most F+t0 by section 4.

Let C count the selected mixed exact doubles plus all t0 special high vertices, assigning each of these to the nonunit clique to which it is complete. These two categories are disjoint, and the special vertex has a unique noncheap support. Hence
    p+d<=C+F.                                        (89.3)

## 6. Saturated deficit-two rows require further incidence

For each nonunit row j let C_j^* be its number of counted attachments (not the private clique itself). By (89.2), C_j^*<=2b_j-2. Set A=B-l-2k=sum_(nonunit j)(b_j-2)>=0. Let sat count deficit-two rows with C_j^*=2. For a deficit-two row, C_j^*<=1 except at the saturated rows. For b_j>=3,
    C_j^*<=2b_j-2<=1+3(b_j-2).
Summing yields
    C<=k+3A+sat.                                     (89.4)

A saturated deficit-two row j has an r-anchor formed by its private clique and its two counted complete attachments. Those attachments must be nonadjacent, since otherwise the anchor is an r-clique. Hence the anchor has exactly one missing pair. Both attachments are supported on j, and a_j>=3, so there is another supported nonprivate vertex v outside this anchor. If v is exact-double, the tight-pair quota argument in section 2 with b_j=2 forces v complete to its alternate clique. Its alternate cannot be unit. Nor can that alternate be a saturated deficit-two row: the two counted attachments there already exhaust the complete-attachment capacity (89.2), and v, an exact double with two nonunit endpoints, is not a counted attachment. Thus such an exact double can be selected as the extra vertex by at most one saturated label. If v is high-support, charge its incidence at j, a nonunit incidence. Writing n for the number of exact doubles with two nonunit endpoints, this gives
    sat<=n+In.                                       (89.5)
This argument does not require the two counted attachments to be exact doubles.

## 7. Global combination

Write m for the number of mixed exact doubles. All D nonprivate vertices are partitioned by
    D=p+d+m+n+t.
Every isolated unit label needs at least two incidences beyond unit-unit edges, each endpoint of an isolated edge needs at least one, and every leaf in a nontrivial star needs at least one. Thus
    2z+2p+d<=m+Iu.
Together with l=z+2p+d+c, 2c<=d,
    2l<=D-t-n+Iu+(p+d).
Use (89.3), (89.4), (89.5):
    2l<=D-t-n+Iu+C+F
       <=D-t-n+Iu+k+3A+sat+F
       <=D-t+k+3A+Iu+In+F
       =D+k+3A+t+2F.
Substitute A=D-1-l-2k:
    5(l+k)+3<=4D+t+2F<=4D+3F=4E-F<=4r-F.
This proves (89.1). For 4h<3r, the weaker 5h+3<=4r follows directly from r>=998. Thus the global rank cap holds in all cases. At r=998 the largest remaining rank is floor((3992-3)/5)=797. In the high-rank branch 4h>=3r, it also follows that 5h+3+F<=4E, so E must be large and F must fit in the remaining slack.

## 8. Verification and limits

HighRank.lean checks seven scalar implications: attachment capacity, saturation, greedy room, unit incidence, the combined high-rank budget, global rank, and the specialization at 998. The actual graph deductions, greedy construction and combinatorial incidence classification are written above, not a fully integrated Lean graph theorem. The audit must pass before counting 241 declarations as checked. The previous confirmed count is 234.

This removes 75 possible integer ranks at r=998 from the previous cap, independently of the Brouwer-dependent V88 low-rank argument. It does not remove the remaining rank-40 diagnostic, which is outside the high-rank hypothesis. The middle ranges and the universal graph contradiction remain open. No unconditional cutoff 998, terminal Lean theorem, independent Comparator or breakthrough submission is justified.

# V90 — protected unit matching and a stronger high-rank bound

Status: partial mathematical progress, NOT a global cutoff 998 or completed release gate. The last confirmed combined kernel audit is V88 (234 declarations, run 49929160144). V89 run 49931027091 was still queued at the initial check. The new V90 rank argument below does not depend on the claimed numerical bound of V89; it uses the earlier V65/V77 graph deductions. Do not equate the new scalar Lean module with an integrated original-statement proof.

## 1. Setting and result

Use the weighted minimal-core class: r>=998, rank h, order hr+1, independent pivots of cardinality h, private cliques C_i of size r-b_i with b_i>=1, no r-clique, and D nonprivate vertices of supports of size at least two. E=sum_v(|supp(v)|-1)<=r, F=E-D, B=sum b_i=D-1, and each label has at least b_i+1 nonprivate incidences. Use the actual support capacity: every independent set supported entirely on J has size at most |J|. The hereditary missing-edge quota is m(X)>=(r-1)(|X|-r).

New necessary conditions:
    (i) the exact-double graph on unit labels (b_i=1) is a matching;
    (ii) 9h+5<=7r;
    (iii) if 4h>=3r, then
          9h+5+4A+n+In+2F<=7E<=7r,                (90.1)
where A=sum_(nonunit i)(b_i-2), n is the number of exact doubles with both endpoints nonunit, and In is the total number of nonunit incidences of vertices with at least three supports.

At r=998, h<=775, improving the written V89 cap 797. At h=775, E=998 and 4A+n+In+2F<=6. These are new necessary restrictions on the weighted class, not an exhaustive exclusion.

## 2. A protected unit row

The V77 aggregate tight-replacement bound has the following particularly useful interpretation. For A=C_i union {x}, b_i=1, x outside C_i, suppose there is an exact double v supported on i,j and a private y in C_j nonadjacent to v, with {v,y} disjoint from A. The pair is an independent tight replacement of the two pivots. Every private vertex in C_i must have a G-neighbour in that pair, or it would extend the pair beyond the support capacity 2. Hence their total G-contacts into A are at least r-1.

Write m=m(A). The hereditary quota on A union {v,y}, of size r+2, gives
    2(r-1)<=m+2r-contacts+1.
Consequently m>=r-4. Since C_i is a clique of size r-1, this says
    deg_G(x,C_i)<=3.                                (90.2)
This deduction does NOT require A to contain at most one pivot; only the hereditary quota and disjoint tight pair are used.

Suppose i and j are both unit labels and v is their exact double. Since neither C_i nor C_j can be completed to an r-clique by v, v misses a private vertex in each. Fix y_i in C_j missed by v. Then (90.2) holds for EVERY exterior x of C_i except possibly v and y_i. This is stronger than the old cheap-anchor argument: it does not depend on the miss count of v at i.

## 3. No unit-unit star, even of two edges

Earlier V76/V77 established that the exact-double unit-unit graph is a union of isolated vertices, isolated edges and nontrivial stars, with no parallel edges. For clarity, absence of parallel edges follows from the shifted product (x-1)(y-1)<=1 for each exact unit-unit double: a double with a missed count <=2 at one endpoint yields an r-anchor with <=2 missing pairs; another exact double on the same pair would require an outside tight replacement with a missed private vertex at the alternate unit row and hence m>=r-4, impossible.

Suppose now that distinct unit-unit doubles v,w have support {i,j} and {i,k}, respectively, where i,j,k are distinct. Choose x in C_j missed by v (exists by absence of r-cliques). Choose y in C_k missed by w. Use {w,y} as the fixed outside tight pair in section 2. Both v and x are outside C_i and distinct from w and y. Hence
    deg_G(v,C_i)<=3, deg_G(x,C_i)<=3.
But every private z in C_i missed by v must be adjacent to x: otherwise {v,x,z} is independent and supported on only i,j. Thus the union of the G-neighbour sets of v and x covers C_i. Its size is at most 6, contradicting |C_i|=r-1>=997.

Thus the unit-unit exact-double graph is a matching. This proof works for arbitrary rank and higher supports elsewhere, and does not use a minimum-degree pivot choice. The actual missed-list join and finite neighbour union contradiction are in Lean; the hereditary quota conversion is written here.

Call the 2p endpoints of its p edges protected unit labels. For each protected i fix the witness y_i in the private row of its unique matched partner. By section 2, every vertex outside C_i except its matched exact double and y_i has at most three G-contacts into C_i.

## 4. Greedy independent representatives of protected rows

For the rest assume 4h>=3r. Since h+1<=D<=E<=r,
    F<=r-h-1.
Every high-support vertex of size s consumes s-2 units of F, so s<=F+2.

In each protected row C_i exclude its one possible exceptional private vertex, namely y_j where j is its matched partner. All remaining private vertices of that row have at most three G-contacts into every other protected row (by 90.2 and the matching). Each nonprivate vertex not itself a unit-unit double has at most three G-contacts into every protected row. In particular for two such exterior vertices there are at least
    (r-1)-1-6=r-8
private candidates in any protected row that miss both and avoid the exceptional vertex. For a single exterior vertex the bound is at least as large. Any previously selected private representative from a nonprotected row also has at most three contacts into each protected row, because the exceptional witness belongs to a protected row.

For at most F+2 representatives in total, the previously selected representatives forbid at most 3(F+1)<=3(r-h)<=3r/4<r-8 candidates in the next protected row. Thus a greedy choice of independent representatives is possible in the cases below. All representatives have distinct private supports and are distinct from the chosen nonprivate vertices.

A high-support vertex cannot have all its supports protected: choose representatives missed by it in all supported private rows, obtaining one more independent vertex than supported labels. If it has exactly one nonprotected support j and misses any private vertex of C_j, choose that missed vertex first and then the protected representatives. The same contradiction follows. Therefore every high-support vertex with exactly one nonprotected support is complete to the private clique there. That nonprotected label is nonunit, or else a full r-clique forms.

Call these high-support vertices special, and let t0 be their number. Let t be the total number of high-support vertices. Every nonspecial high vertex has at most s-2 protected incidences and each special one s-1. Thus the total protected incidences of high-support vertices are at most F+t0. We also have t<=F.

## 5. Count all near-complete attachments

Every exact double w on a protected label i other than its matched double must have a nonunit alternate j, because the unit-unit graph is a matching. By (90.2) it misses at least r-4 private vertices in C_i. The V65 shifted-product inequality for the two private missed counts x,y is
    (x-1)(y-1)<=(b_i-1)(b_j-1)+1=1.
Hence y<=1, since x>=r-4 and r>=998. Thus w is near-complete (at most one private miss) to its nonunit alternate j.

For each nonunit j let W_j consist of all such mixed exact doubles with protected unit endpoint and alternate j, plus all special high vertices whose unique nonprotected support is j. Every vertex of W_j misses at most one private vertex in C_j. These vertices are nonprivate, distinct from all unit-unit doubles, and their remaining supports are all protected.

**W_j is a clique.** Indeed, if v,w in W_j are nonadjacent, let J be the union of their protected supports, and q=|J|. Each vertex of support size s contributes s-2 to F (zero for exact doubles), so
    q<=(s(v)-1)+(s(w)-1)<=F+2.
Choose a private representative missed by both v,w in every row of J, with the greedy construction of section 4. The resulting independent set has q+2 vertices, all supported within J union {j}, which has q+1 labels. Contradiction.

Write C_j^*=|W_j| and C=sum_j C_j^*. Since b_j<=D-h<=r-h<=r/4, if C_j^*>=b_j+1, choose b_j+1 of these vertices and add C_j. This set of r+1 vertices has at most b_j+1<r-1 missing pairs, because W_j is a clique, contradicting the quota. Thus
    C_j^*<=b_j.                                    (90.3)

Every protected label has a_i>=2, with exactly one incident unit-unit double. Hence it needs at least one other nonprivate incidence. There are exactly 2p protected labels. Each mixed exact double with protected endpoint counts once toward C, and high-support protected incidences total at most F+t0. Thus
    2p<=C+F.                                       (90.4)
The distinction between counting vertices and counting incidences matters here: a special high vertex belongs to exactly one W_j, while its s-2 other protected incidences beyond the first are paid by F.

## 6. Saturation costs an additional nonunit incidence

Call nonunit j saturated if C_j^*=b_j, and let sat count saturated labels. By (90.3), the other nonunit labels receive at most b_j-1 attachments. Hence, if l is the number of unit labels, k=h-l, and B=D-1,
    C<=sum_(nonunit j)(b_j-1)+sat=D-1-h+sat.         (90.5)

For saturated j, A_j=C_j union W_j has r vertices and at most b_j missing pairs. Since a_j>=b_j+1, select another supported nonprivate vertex v outside W_j. If v is exact-double on j,k', then if it misses any y in C_(k'), the tight replacement {v,y} is disjoint from A_j. V77's aggregate quota would imply m(A_j)>=r-b_j-3>b_j, impossible. Therefore v is complete to C_(k').

Its alternate k' cannot be unit (a full r-clique forms). Also k' cannot be saturated: v has two nonunit supports, so does not belong to W_(k'), and adding v to A_(k') of size r gives at most b_(k') existing missing pairs and b_(k') possible new missing pairs to W_(k'), and none to C_(k'). This contradicts the r+1 quota since 2b_(k')<r-1. Consequently a chosen exact double has at most one saturated endpoint; charge it once among the n exact doubles with two nonunit endpoints. If the chosen vertex is high-support, charge its incidence at this nonunit label, among In. This gives
    sat<=n+In.                                     (90.6)

## 7. Global combination

Let z count isolated unit labels, l=z+2p. Let m count mixed exact doubles, n count exact doubles with two nonunit endpoints, and t count high-support vertices. Split high-support incidences as Iu+In=2t+F. Then D=p+m+n+t. Isolated unit labels require >=2 nonprivate incidences; protected labels require >=1 outside their matched edge. Thus
    2z+2p<=m+Iu,
    2l<=D+p-n-t+Iu.
Multiply by two and apply (90.4), (90.5), (90.6):
    4l<=2D+C+F-2n-2t+2Iu
       <=3D-1-h+F-n-2t+2Iu+In
       =3D-1-h+3F+2t-n-In.
Define A=B-l-2k=sum_(nonunit i)(b_i-2)>=0, so l=2h-D+1+A. Rearrangement gives
    9h+5+4A+n+In<=7D+3F+2t=7E-4F+2t<=7E-2F.
This proves (90.1). If 4h<3r instead, 9h+5<=7r follows immediately since r>=998. Hence h<=floor((7r-5)/9) for every weighted core. At r=998 this is 775. The previous cap 797 is not needed in this deduction.

For h=775 at r=998, 9h+5=6980>7*997=6979. Thus E=998 and 4A+n+In+2F<=6986-6980=6. In particular A<=1 and F<=3. This further limits any candidate at the highest remaining rank, but does not exclude it.

## 8. Scope and release gate

The V90 module checks the actual private missed-list join and finite neighbour union, scalar contact/attachment constraints, greedy room inequality and global incidence algebra. The graph-to-quota conversion, greedy representative construction for protected rows, counting of actual support families and original-statement integration remain written. No CI success for V90 is claimed until it is observed. No universal exclusion of the middle ranks, including the rank-40 diagnostic, has been established. No unconditional 998 theorem, integrated terminal Lean proof, independent Comparator, or announcement is justified.

The rank-40 residual is unaffected by this high-rank argument. Eliminating more high ranks does not give a numerical percentage of the proof completed.

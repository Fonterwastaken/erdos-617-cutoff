# V91 — global unit-incidence capacity with saturation credit

Status: partial mathematical progress, NOT a global cutoff 998 or completed release gate. V89 and V90 audits were still queued at the initial check. Last confirmed combined audit V88: 234 declarations (49929160144). This proof uses only V90's unit matching and protected-contact statements, not its high-rank budget or the V89 bound. All graph deductions below are written; UnitCapacity.lean formalizes the scalar interfaces, not the full original-colouring theorem.

## 1. Statement

In the weighted minimal-core class, use r>=998, h independent pivots, hr+1 vertices, no r-clique, private cliques C_i of size r-b_i with b_i>=1, a_i>=b_i+1 nonprivate incidences, D nonprivate vertices, B=sum b_i=D-1, weighted excess E<=r and F=E-D. Every independent set of vertices supported within J has size <=|J|. Let t count nonprivate vertices with at least three supports, and l and k count unit and nonunit labels respectively. Thus t<=F, h=l+k, and
    A=sum_(nonunit i)(b_i-2)=D-1-l-2k>=0,
    l=2h-D+1+A.

We prove
    7h+5<=5r.
More precisely, if 2h>=r+3,
    98h+70+13A+28(F-t)<=70E.                         (91.1)
If there is no nonunit label of deficit >=44, the sharper bound is
    7h+5+3A+2(F-t)<=5E.                              (91.2)
These are necessary graph restrictions in the weighted class, not an unconditional cutoff. For r=998 they imply h<=712. At h=712, E=998, A=0, F=t; thus every nonunit deficit is two and every higher-support vertex is a triple.

## 2. Select one high-miss incidence per unit

Write R=r-1 and L=floor(R/2). For any unit i and distinct nonprivate vertices v,w supporting i, write x_i(v) for their numbers of misses in C_i. The set C_i union {v,w} has r+1 vertices. Its missing count is <=x_i(v)+x_i(w)+1. Thus two vertices with x_i<L are impossible: their sum plus one is <=2L-1<R, violating quota. Since a_i>=2, some supported vertex has x_i>=L.

By V90 the exact-double graph on unit labels is a matching. For a matched i, all nonprivate vertices other than its matched double have <=3 contacts in C_i: use the outside tight pair consisting of the matched double and a missed private vertex at its alternate. Hence every other supported vertex has at least r-4>=L misses, and at least one exists. Select one such incidence at each matched label, and one with x_i>=L at each isolated unit. In either case no selected incidence belongs to a unit-unit exact double.

An exact double selected at a unit i has a nonunit alternate j. The shifted product inequality (V65) gives
    (x_i-1)(x_j-1)<=1.
Since x_i>=L>=498, this implies x_j<=1. It is a near attachment to C_j (at most one private miss). Every such selected exact double counts once, because it has exactly one unit endpoint. Let C count these selected vertices, and C_j^* count those assigned to nonunit j. Let Q count the selected incidences of higher-support vertices. The choice of exactly one incidence per unit gives
    l=C+Q.                                           (91.3)

## 3. Higher supports pay at most twice their extra excess

For distinct unit labels i,j, the quota on the union of their two private cliques gives e_G(C_i,C_j)<=R. Indeed the cross missing count is R^2-e_G(C_i,C_j), and the quota demands R(r-2).

If a vertex v has exactly three supports, all unit, and has x_i(v)>=L at all three, choose independently one uniform representative from each of the missed lists. The probability of a G-edge between any pair is at most R/L^2. The union bound is at most 3R/L^2<1 since R>=997 and L=floor(R/2). Therefore there exists a choice with no G-edge. These three representatives together with v are independent on only three supports, contradiction. Thus a triple has at most two qualifying unit incidences (also immediate if not all its supports are unit). For a vertex of support size s>=4, the number of selected unit incidences is at most s<=2(s-2). Summing over the actual higher-support vertices,
    Q<=2F.
Also Q<=Iu, where Iu counts all unit incidences of higher-support vertices. Write In for their nonunit incidences, so
    Iu+In=2t+F.                                     (91.4)
These are counts of incidences, not counts of distinct high-support vertices. A single high-support vertex can pay for more than one selected unit, subject to the proven bound.

## 4. Two independent capacities on the same near attachments

Assume 2h>=r+3. Then b_i<=D-h<=r-h and 2b_i+1<=r-2<R. Call a nonunit row small if 2<=b_i<=43, heavy otherwise.

For any collection W of exterior vertices each with at most one private miss into C_i, the following limits apply without requiring W to be a clique:

* Small row: if |W|>=b_i+1, the union of C_i with b_i+1 such vertices has r+1 vertices and at most
      (b_i+1)+binom(b_i+1,2)=(b_i+1)(b_i+2)/2<=990<R
  missing pairs. Impossible. Thus the total near-attachment capacity is b_i.
* Heavy row: if |W|>=2b_i, their union with C_i has r+b_i vertices and at most
      2b_i+binom(2b_i,2)=b_i(2b_i+1)<Rb_i
  missing pairs. Impossible. Thus capacity is 2b_i-1.

In particular C_j^* obeys these bounds. Let sat count small nonunit rows with C_j^*=b_j. Nonsaturated small rows have C_j^*<=b_j-1, and heavy rows have C_j^*<=b_j-1+b_j. Put
    H1=sum_(heavy j)b_j,
    H2=sum_(heavy j)(b_j-1).
Summing these bounds on the selected mixed exact doubles gives
    C<=B-h+sat+H1.                                  (91.5)
We next charge the extra incidence required by every saturated small row, against the very same total near-attachment capacities. This is stronger than merely counting the number of nonunit-nonunit doubles as in the earlier V90 argument.

## 5. Saturation consumes another near-attachment slot elsewhere

At a saturated small row j, the set A_j=C_j union W_j of selected attachments has exactly r vertices, and
    m(A_j)<=b_j+binom(b_j,2)=b_j(b_j+1)/2
          <=946<r-b_j-3
because b_j<=43 and r>=998. Since a_j>=b_j+1, choose a supported nonprivate vertex v_j not among these b_j attachments. If it is exact-double on j,k', and misses a private vertex y in C_(k'), the tight independent pair {v_j,y} is disjoint from A_j. Its contacts to C_j cover the entire private row by support capacity. The quota on A_j union {v_j,y} implies m(A_j)>=r-b_j-3 (V77 aggregate anchor inequality), contradiction. Hence v_j is complete to C_(k'). Its alternate is not unit, since otherwise C_(k') union {v_j} is an r-clique.

Such a chosen exact double has two nonunit endpoints, so is not among the selected C mixed doubles. It cannot be selected as the extra by two saturated small labels: if k' were also saturated, its b_(k') selected mixed attachments already exhaust its total near-attachment capacity, whereas v_j is an additional complete attachment there. Thus all exact doubles chosen as extras are distinct. Charge each to its complete alternate private row. For each chosen higher-support vertex, charge the incidence at the saturated label, so the number of these choices is <=In, even if a high vertex is selected more than once. Therefore at least sat-In additional distinct near attachments, disjoint from the C original selected vertices, occupy the nonunit rows' capacities (when sat-In<0 the bound is still valid).

The TOTAL near-attachment capacity over all nonunit rows is B-l+H2. It follows that
    C+sat<=B-l+H2+In.                              (91.6)
Importantly the recipients are allowed to include heavy rows. No assertion that selected attachments are mutually adjacent, or that saturation chains terminate, is used.

## 6. Eliminate saturation and combine

Add (91.5) and (91.6):
    2C<=2B-h-l+H1+H2+In.
Use l=C+Q:
    3l+h<=2B+H1+H2+In+2Q.
By (91.4) and Q<=Iu, Q<=2F,
    In+2Q<=In+Iu+2F=2t+3F.
Now insert l=2h-D+1+A and B=D-1:
    7h+5+3A<=5D+2t+3F+H1+H2
              =5E-2(F-t)+H1+H2.
For b>=44 the inequality 14(2b-1)<=29(b-2) holds exactly, so
    14(H1+H2)<=29A.
Multiplying by 14 and rearranging proves (91.1). If there are no heavy rows, H1=H2=0 and the previous inequality is exactly (91.2). Since A>=0 and F>=t, (91.1) implies 7h+5<=5E<=5r.

If 2h<r+3, then the global 7h+5<=5r is immediate for r>=998. This finishes the global bound, without assuming the previous V89/V90 high-rank budgets.

At r=998, floor((5r-5)/7)=712, removing ranks 713..775 previously not excluded by the written V90 bound. At h=712 the bound (91.1) requires
    E=998, 13A+28(F-t)<=14.
Thus A<=1 and F=t. In particular no heavy row exists (such a row contributes at least 42 to A). Reapply the sharper (91.2) to get
    3A+2(F-t)<=1,
so A=0. All nonunit rows have deficit exactly two. Each higher-support vertex contributes s-2>=1 to F; equality F=t implies all of them have s=3. This endpoint remains open.

## 7. Verification and limits

UnitCapacity.lean checks fourteen scalar lemmas, including the triple union-bound arithmetic, shifted-product consequence, near-attachment capacity inequalities, exact combined budget and endpoint consequences. The finite transversal and actual graph saturation charges are written here; the earlier V90 matching/protection argument is a written dependency, not an end-to-end kernel theorem. No successful V91 audit is claimed until it is observed. No full coverage of medium ranks, no unconditional original-statement Lean theorem, no independent Comparator or breakthrough announcement. The rank-40 diagnostic is outside the hypothesis used for the nontrivial high-rank argument, so this does not exclude it.

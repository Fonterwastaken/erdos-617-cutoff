import CrossContact
import Mathlib.Data.Rat.Floor
open Finset
namespace V61
set_option linter.unusedSectionVars false

/-- An interval of width one contains the integer sample we will use.
    These inequalities are uniform for all R>=997. -/
theorem contactBand (R b q l w a : Rat)
    (hR : 997≤R) (hb : 1≤b) (hba : b≤a*R) (hl : 1≤l)
    (hlo : l/2<(l*q-1+min 0 (l-l*l/2)*a)*997)
    (hder : 1<(q-(l-1)*a)*997)
    (hw0 : l*b≤w) (hw1 : w≤l*b+1) :
    R*b<V60.quad (q*R+b-1) w := by
  have hbpos : 0<b := by linarith
  have hcoef : 0<l*q-1+min 0 (l-l*l/2)*a := by linarith
  have hprod := mul_nonneg hcoef.le (sub_nonneg.mpr hR)
  have hbase : l/2<(l*q-1+min 0 (l-l*l/2)*a)*R := by linarith
  have hlow : min 0 (l-l*l/2)*(a*R)≤(l-l*l/2)*b := by
    by_cases hc : 0≤l-l*l/2
    · rw [min_eq_left hc, zero_mul]
      exact mul_nonneg hc hbpos.le
    · rw [min_eq_right (le_of_not_ge hc)]
      exact mul_le_mul_of_nonpos_left hba (le_of_not_ge hc)
  have hbracket : 0<(l*q-1)*R+(l-l*l/2)*b-l/2 := by nlinarith
  have hderpos : 0<q-(l-1)*a := by linarith
  have hderprod := mul_nonneg hderpos.le (sub_nonneg.mpr hR)
  have hderiv : 1<(q-(l-1)*a)*R := by linarith
  have hown := mul_le_mul_of_nonneg_left hba (sub_nonneg.mpr hl)
  have hdelta : 0≤w-l*b := sub_nonneg.mpr hw0
  have hderbracket : 0≤q*R+b-1/2-l*b-(w-l*b)/2 := by nlinarith
  have hp := mul_pos hbpos hbracket
  have hn := mul_nonneg hdelta hderbracket
  have heq : V60.quad (q*R+b-1) w-R*b =
      b*((l*q-1)*R+(l-l*l/2)*b-l/2) +
      (w-l*b)*(q*R+b-1/2-l*b-(w-l*b)/2) := by
    unfold V60.quad
    ring
  exact sub_pos.mp (heq.symm ▸ add_pos_of_pos_of_nonneg hp hn)

/-- Unlike V60, no upper bound on the size of the whole contact set is
    required; the hereditary quota is applied to an integer-sized subset. -/
theorem sampledContactCount {W : Type} [DecidableEq W] (S : Finset W)
    (R b q l a : Rat) (hR : 997≤R) (hb : 1≤b) (hba : b≤a*R) (hl : 1≤l)
    (hlo : l/2<(l*q-1+min 0 (l-l*l/2)*a)*997)
    (hder : 1<(q-(l-1)*a)*997)
    (quota : ∀ T : Finset W, T⊆S →
      V60.quad (q*R+b-1) (T.card:Rat)≤R*b) :
    (S.card:Rat)<l*b := by
  classical
  by_contra hn
  have hnon : 0≤l*b := mul_nonneg (by linarith) (by linarith)
  have hc : ⌈l*b⌉₊≤S.card := Nat.ceil_le.mpr (le_of_not_gt hn)
  obtain ⟨T,ht,hcard⟩ := Finset.exists_subset_card_eq hc
  have hw0 : l*b≤(T.card:Rat) := by
    rw [hcard]
    exact Nat.le_ceil _
  have hw1 : (T.card:Rat)≤l*b+1 := by
    rw [hcard]
    exact (Nat.ceil_lt_add_one hnon).le
  exact (not_lt_of_ge (quota T ht)) (contactBand R b q l (T.card:Rat) a
    hR hb hba hl hlo hder hw0 hw1)

/-- The contact threshold follows the actual partner's miss, rather than
    the smaller of the two partners' thresholds. -/
theorem partnerContact (R p y y' u v m n : Rat)
    (hR : 0<R) (hp : 0<p)
    (hm : y-u≤m) (hn : y'-v≤n)
    (hcross : m*n≤p*p*R*R) :
    y-p*R≤u ∨ y'-p*R≤v := by
  by_contra hh
  have hu : u<y-p*R := lt_of_not_ge (fun h => hh (Or.inl h))
  have hv : v<y'-p*R := lt_of_not_ge (fun h => hh (Or.inr h))
  have hm' : p*R<m := by linarith
  have hn' : p*R<n := by linarith
  have hpr : 0<p*R := mul_pos hp hR
  have hbad := mul_lt_mul hm' hn'.le hpr (lt_trans hpr hm').le
  nlinarith

theorem highAssigned (R a z : Rat) (hR : 997≤R)
    (hgap : 2*z<(z*z-a)*997) (hz : 1<z*997) :
    a*R*R+1<(z*R-1)*(z*R-1) := by
  have hc : 0<z*z-a := by nlinarith
  have he := mul_nonneg hc.le (sub_nonneg.mpr hR)
  have hh : 0<(z*z-a)*R-2*z := by linarith
  have hp := mul_pos (show 0<R by linarith) hh
  nlinarith

/-- Weighted light budget for an all-high frame. -/
theorem weightedLightBudget (R B C W : Rat) (hR : 0<R)
    (hquota : R*(B+1)<R*C*W) : B+1<C*W := by
  by_contra hn
  have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hR.le
  nlinarith

theorem dominantGroup (R B l g : Rat) (hR : 0<R) (hB : 0≤B)
    (h : R*(B+1)<l*B*g) : R<l*g := by
  by_contra hn
  have hh := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hB
  nlinarith

def reserveK (a q l c : Rat) : Rat := q-a*(c+l/2)-1/(2*997)

theorem reserveContact (R b o w q S a l c : Rat)
    (hR : 997≤R) (hb : 0≤b) (hba : b≤a*R)
    (hw : 0≤w) (hwl : w≤l*b) (hl : 0≤l) (hc : 0≤c)
    (hown : o-b≤c*b)
    (hquota : V60.quad (q*R+b-o-1) w≤S) :
    reserveK a q l c*R*w≤S := by
  have hcoef : 0≤c+l/2 := by linarith
  have hprod := mul_le_mul_of_nonneg_left hba hcoef
  have hhalf : 1/2≤R/(2*997) := by linarith
  have hbase : reserveK a q l c*R≤q*R+b-o-1/2-w/2 := by
    unfold reserveK
    nlinarith
  have hh := mul_le_mul_of_nonneg_right hbase hw
  unfold V60.quad at hquota
  nlinarith

/-- The factor 6.15 and the contact charge consume complementary fractions
    of the SAME reserve. -/
theorem jointPayment (S ci ch g w K R : Rat)
    (hw : 0≤w) (hi : (123:Rat)/20*ci≤S)
    (hreserve : K*R*w≤S) (hg : g≤(103:Rat)/123*K*R)
    (hcharge : ch≤g*w) :
    ci+ch≤S := by
  have hh := mul_le_mul_of_nonneg_right hg hw
  have hp := mul_le_mul_of_nonneg_left hreserve (show (0:Rat)≤103/123 by decide)
  nlinarith

theorem positiveExcess (M S R : Rat) (hR : 0<R)
    (haccount : S=M-R) (hpaid : M≤S) : False := by linarith

def constants (a p z l : Rat) : Bool :=
  let q := z-p
  decide (0<a ∧ a≤47/1000 ∧ (p*p-a*a)*997>1 ∧ 0<p ∧ p<z ∧
    (z*z-a)*997>2*z ∧ 1<z*997 ∧ 1≤l ∧
    l/2<(l*q-1+min 0 (l-l*l/2)*a)*997 ∧ 1<(q-(l-1)*a)*997 ∧
    0<l*a ∧ l*a<1)
#print axioms contactBand
#print axioms sampledContactCount
#print axioms partnerContact
#print axioms highAssigned
#print axioms weightedLightBudget
#print axioms dominantGroup
#print axioms reserveContact
#print axioms jointPayment
#print axioms positiveExcess
theorem table0 : constants (47/1000) (57/1000) (32/100) (569/100)=true := by decide +kernel
#print axioms table0
theorem table1 : constants (47/1000) (57/1000) (36/100) (387/100)=true := by decide +kernel
#print axioms table1
theorem table2 : constants (47/1000) (57/1000) (40/100) (318/100)=true := by decide +kernel
#print axioms table2
theorem table3 : constants (47/1000) (57/1000) (45/100) (266/100)=true := by decide +kernel
#print axioms table3
theorem table4 : constants (47/1000) (57/1000) (50/100) (230/100)=true := by decide +kernel
#print axioms table4
theorem table5 : constants (47/1000) (57/1000) (52/100) (219/100)=true := by decide +kernel
#print axioms table5
theorem table6 : constants (47/1000) (57/1000) (55/100) (204/100)=true := by decide +kernel
#print axioms table6
theorem table7 : constants (47/1000) (57/1000) (60/100) (185/100)=true := by decide +kernel
#print axioms table7
theorem table8 : constants (47/1000) (57/1000) (70/100) (156/100)=true := by decide +kernel
#print axioms table8
theorem table9 : constants (47/1000) (57/1000) (82/100) (132/100)=true := by decide +kernel
#print axioms table9
theorem table10 : constants (47/1000) (57/1000) (90/100) (119/100)=true := by decide +kernel
#print axioms table10
theorem table11 : constants (25/1000) (41/1000) (25/100) (666/100)=true := by decide +kernel
#print axioms table11
theorem table12 : constants (25/1000) (41/1000) (27/100) (537/100)=true := by decide +kernel
#print axioms table12
theorem table13 : constants (25/1000) (41/1000) (30/100) (437/100)=true := by decide +kernel
#print axioms table13
theorem table14 : constants (25/1000) (41/1000) (45/100) (249/100)=true := by decide +kernel
#print axioms table14
theorem table15 : constants (1/100) (34/1000) (17/100) (1113/100)=true := by decide +kernel
#print axioms table15
theorem table16 : constants (1/100) (34/1000) (18/100) (909/100)=true := by decide +kernel
#print axioms table16
theorem table17 : constants (1/100) (34/1000) (20/100) (716/100)=true := by decide +kernel
#print axioms table17
theorem table18 : constants (1/100) (34/1000) (25/100) (499/100)=true := by decide +kernel
#print axioms table18
theorem table19 : constants (1/100) (34/1000) (30/100) (391/100)=true := by decide +kernel
#print axioms table19
theorem target90 : (119:Rat)/100*(47/1000)*998<56 ∧
    (997:Rat)*55/((119/100)*54)>853 := by decide +kernel
theorem mixedTier : (47:Rat)/1000*((569/100)*100+(119/100)*898)<77 := by decide +kernel
#print axioms target90
#print axioms mixedTier
end V61

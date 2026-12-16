import RankTwoWeight
open Finset
open scoped BigOperators
namespace V82
set_option linter.unusedSectionVars false

/-- Capped quadratic reserve, as in V62 (copied here so the graph
    audit need not import the older scalar-certificate tree). -/
def reserve (t z : Rat) : Rat :=
  t*t/2-2*(max 0 (t/2-z))^2

theorem reserveZero (t : Rat) (ht : 0≤t) : reserve t 0=0 := by
  unfold reserve
  rw [sub_zero,max_eq_right (show (0:Rat)≤t/2 by linarith)]
  ring

theorem reserveConcave (t x y w : Rat) (hw : 0≤w) (hw1 : w≤1) :
    (1-w)*reserve t x+w*reserve t y≤reserve t ((1-w)*x+w*y) := by
  let a := max 0 (t/2-x)
  let b := max 0 (t/2-y)
  let c := max 0 (t/2-((1-w)*x+w*y))
  have ha0 : 0≤a := le_max_left _ _
  have hb0 : 0≤b := le_max_left _ _
  have hc0 : 0≤c := le_max_left _ _
  have ha : t/2-x≤a := le_max_right _ _
  have hb : t/2-y≤b := le_max_right _ _
  have hw0 : 0≤1-w := sub_nonneg.mpr hw1
  have hn : 0≤(1-w)*a+w*b := add_nonneg (mul_nonneg hw0 ha0) (mul_nonneg hw hb0)
  have h1 := mul_le_mul_of_nonneg_left ha hw0
  have h2 := mul_le_mul_of_nonneg_left hb hw
  have hc : c≤(1-w)*a+w*b := by
    change max 0 (t/2-((1-w)*x+w*y))≤_
    apply max_le hn
    nlinarith
  have hs := mul_nonneg (sub_nonneg.mpr hc) (add_nonneg hn hc0)
  have hj := mul_nonneg (mul_nonneg hw hw0) (sq_nonneg (a-b))
  unfold reserve
  change (1-w)*(t*t/2-2*a^2)+w*(t*t/2-2*b^2)≤t*t/2-2*c^2
  nlinarith

/-- A supporting affine upper bound for the fractional-knapsack cost.
    This is valid for arbitrary finite capacities, not just two classes. -/
theorem affineEnvelope {I : Type} [DecidableEq I] (A : Finset I)
    (beta cap z : I→Rat) (lambda : Rat)
    (hz : ∀ i∈A,0≤z i ∧ z i≤cap i) :
    (∑ i∈A,beta i*z i)≤lambda*(∑ i∈A,z i)+
       ∑ i∈A,max 0 (beta i-lambda)*cap i := by
  revert hz
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    intro hz
    have hzi := hz i (Finset.mem_insert_self _ _)
    have htail := ih (fun j hj=>hz j (Finset.mem_insert_of_mem hj))
    have hlocal : beta i*z i≤lambda*z i+max 0 (beta i-lambda)*cap i := by
      by_cases h : beta i≤lambda
      · rw [max_eq_left (sub_nonpos.mpr h),zero_mul,add_zero]
        exact mul_le_mul_of_nonneg_right h hzi.1
      · have hb : 0≤beta i-lambda := by linarith
        rw [max_eq_right hb]
        have hm := mul_le_mul_of_nonneg_left hzi.2 hb
        nlinarith
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    nlinarith

/-- Concavity suffices to check only the two endpoints of a segment of
    the greedy cost envelope. -/
theorem affineSegment (t l u Z lambda offset cost : Rat)
    (hl : l≤Z) (hu : Z≤u)
    (hcost : cost≤lambda*Z+offset)
    (hleft : lambda*l+offset≤reserve t l)
    (hright : lambda*u+offset≤reserve t u) :
    cost≤reserve t Z := by
  by_cases h : l=u
  · have he : Z=l := by linarith
    rw [he] at hcost ⊢
    exact hcost.trans hleft
  · have hpos : 0<u-l := by linarith [lt_of_le_of_ne (hl.trans hu) h]
    let w := (Z-l)/(u-l)
    have hw : 0≤w := div_nonneg (sub_nonneg.mpr hl) hpos.le
    have hw1 : w≤1 := (div_le_iff₀ hpos).mpr (by linarith)
    have hprod : w*(u-l)=Z-l := by
      dsimp [w]
      field_simp [ne_of_gt hpos]
    have he : (1-w)*l+w*u=Z := by nlinarith
    have hh := reserveConcave t l u w hw hw1
    rw [he] at hh
    have h1 := mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hw1)
    have h2 := mul_le_mul_of_nonneg_left hright hw
    have h3 : lambda*Z+offset≤(1-w)*reserve t l+w*reserve t u := by
      calc
        _ = (1-w)*(lambda*l+offset)+w*(lambda*u+offset) := by rw [←he];ring
        _ ≤ _ := add_le_add h1 h2
    exact hcost.trans (h3.trans hh)

/-- The graph sampling inequality and the prefix endpoints remain
    explicit hypotheses. This theorem checks their scalar implication. -/
theorem prefixPayment {I : Type} [DecidableEq I] (A : Finset I)
    (beta cap z : I→Rat) (t l u lambda : Rat)
    (hz : ∀ i∈A,0≤z i ∧ z i≤cap i)
    (hl : l≤∑ i∈A,z i) (hu : (∑ i∈A,z i)≤u)
    (hleft : lambda*l+(∑ i∈A,max 0 (beta i-lambda)*cap i)≤reserve t l)
    (hright : lambda*u+(∑ i∈A,max 0 (beta i-lambda)*cap i)≤reserve t u) :
    (∑ i∈A,beta i*z i)≤reserve t (∑ i∈A,z i) :=
  affineSegment _ _ _ _ _ _ _ hl hu (affineEnvelope A beta cap z lambda hz) hleft hright

/-- Counting pairs touching the eligible owned vertices once is
    stronger than multiplying their count by a per-vertex cap. -/
theorem touchBound (n q U X m : Int)
    (_hq : 0≤q) (hqn : q≤n) (hnU : n≤U) (hX : 0≤X)
    (hm : 2*m≤2*q*(U+X)-q*(q+1)) :
    2*m≤2*n*(U+X)-n*(n+1) := by
  by_cases he : n=q
  · simpa [he] using hm
  · have hp := mul_nonneg (show 0≤n-q by omega)
      (show 0≤2*(U+X)-n-q-1 by omega)
    nlinarith

/-- Uniform incidence criterion: even with higher supports each vertex
    has a single owner, so the total scaled incoming exposure is <=c. -/
theorem incidenceUniform (e c X P T Z cost S : Rat)
    (hZ : 0≤Z) (hc : Z≤c)
    (hT : 1-e-P-2*c≤T)
    (hbudget : 5*c+X+P+e≤1)
    (hcost : cost≤(c+X)*Z)
    (hquota : T*Z-2*Z*Z≤S) :
    cost≤S := by
  have h1 := mul_nonneg hZ (show 0≤T-2*Z-c-X by linarith)
  nlinarith

/-- Two-support special case with asymmetric thresholds b_i+R/30.
    Integer rounding of an assigned miss costs at most one. -/
theorem incidenceTwo (R T Z cost S : Rat)
    (hR : 997≤R) (hZ : 0≤Z) (hcap : 25*Z≤4*R)
    (hT : R-1-R/30-8*R/25≤T)
    (hcost : cost≤(8*R/25+1)*Z)
    (hquota : T*Z-2*Z*Z≤S) :
    cost≤S := by
  have hh : 0≤T-2*Z-(8*R/25+1) := by linarith
  have hm := mul_nonneg hZ hh
  nlinarith

/-- Integer-scale prefix test used by the exact certificate. -/
theorem scaledReserve (T z : Rat) :
    8*reserve (T/2) z=T*T-(max 0 (T-4*z))^2 := by
  unfold reserve
  by_cases h : T≤4*z
  · rw [max_eq_left (show T/2/2-z≤0 by linarith),
        max_eq_left (show T-4*z≤0 by linarith)]
    ring
  · rw [max_eq_right (show 0≤T/2/2-z by linarith),
        max_eq_right (show 0≤T-4*z by linarith)]
    ring

/-- Selected exact rational uniform families. The transversal lemmas
    and finite incidence-to-sampling reduction are written separately. -/
def uniformOK (q : Nat) (c X P : Rat) : Prop :=
  let e : Rat := 1/997
  let k : Rat := q
  let n : Rat := 2*k-2
  let K := c*c+e
  0≤c ∧ 0≤X ∧ 0≤P ∧
  min (k*(k-1)/2*K) (4*min ((k-1)*K) (c+(k-1)*e))≤X*X ∧
  min (n*(n-1)/2*K) (4*min ((n-1)*K) (c+(n-1)*e))≤P*P ∧
  5*c+X+P+e<1

instance (q : Nat) (c X P : Rat) : Decidable (uniformOK q c X P) := by
  unfold uniformOK
  infer_instance

theorem selectedFamilies :
    uniformOK 3 (106/1000) (191617/1000000) (270988/1000000) ∧
    uniformOK 4 (85/1000) (222190/1000000) (351313/1000000) ∧
    uniformOK 10 (44/1000) (325276/1000000) (447049/1000000) ∧
    uniformOK 20 (26/1000) (357218/1000000) (498492/1000000) ∧
    uniformOK 40 (6/1000) (402599/1000000) (565699/1000000) := by decide +kernel


/-- A rank-dependent miss bound and quota-derived ownership cap
    give a LINEAR low-budget exclusion for arbitrary supports. -/
theorem linearLowBudget (e t X U : Rat)
    (he : e≤1/997) (ht : t≤499/10000)
    (_hX : 0≤X) (hU0 : 0≤U)
    (hXsq : X*X≤(499/10000:Rat)*(499/10000:Rat)+4*t)
    (hU : (1-8991/20000-(499/10000:Rat)/2)*U≤499/10000-t) :
    3*U+2*X+2*(499/10000:Rat)+e<1 := by
  let c : Rat := 499/10000
  let L : Rat := 8991/20000
  have hc : t≤c := ht
  change X*X≤c*c+4*t at hXsq
  change (1-L-c/2)*U≤c-t at hU
  have hLpos : 0<L := by decide +kernel
  have hLs : c*c+4*c≤L*L := by decide +kernel
  have hden : 3*L≤4*(1-L-c/2) := by decide +kernel
  have hgap : 2*c+2*L+1/997<1 := by decide +kernel
  have hLX : X≤L := by
    by_contra hn
    have hh := mul_pos (show 0<X-L by linarith) (show 0<X+L by linarith)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left (show L+X≤2*L by linarith)
      (show 0≤L-X by linarith)
  have h1 := mul_le_mul_of_nonneg_left hU (show (0:Rat)≤4 by decide)
  have h2 := mul_le_mul_of_nonneg_right hden hU0
  have hd := sub_le_sub hLs hXsq
  have h3 : 4*(c-t)≤(L-X)*(L+X) := by
    calc
      _ = (c*c+4*c)-(c*c+4*t) := by ring
      _ ≤ L*L-X*X := hd
      _ = _ := by ring
  have hp : 3*L*U≤2*L*(L-X) := by
    calc
      _ ≤ 4*(1-L-c/2)*U := h2
      _ = 4*((1-L-c/2)*U) := by ring
      _ ≤ 4*(c-t) := h1
      _ ≤ (L-X)*(L+X) := h3
      _ ≤ (L-X)*(2*L) := hm
      _ = _ := by ring
  have hsum : 3*U+2*X≤2*L := by
    by_contra hn
    have hn' : 2*L<3*U+2*X := lt_of_not_ge hn
    have hz := mul_pos hLpos (sub_pos.mpr hn')
    nlinarith
  change 3*U+2*X+2*c+e<1
  calc
    _ ≤ (2*L+2*c)+1/997 := add_le_add (add_le_add hsum (le_refl (2*c))) he
    _ = 2*c+2*L+1/997 := by ring
    _ < 1 := hgap

#print axioms linearLowBudget
#print axioms reserveZero
#print axioms reserveConcave
#print axioms affineEnvelope
#print axioms affineSegment
#print axioms prefixPayment
#print axioms touchBound
#print axioms incidenceUniform
#print axioms incidenceTwo
#print axioms scaledReserve
#print axioms selectedFamilies
end V82

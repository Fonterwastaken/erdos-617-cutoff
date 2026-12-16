import AnchorHall
open Finset
open scoped BigOperators
namespace V86
set_option linter.unusedSectionVars false

/-- Scalar step of the elementary weighted Turan (Motzkin--Straus)
    proof: move the mass of one nonadjacent positive-weight vertex to
    its partner with the larger linear coefficient. -/
theorem massShift (a b x y : Rat) (ha : 0≤a) (hxy : x≤y) :
    a*x+b*y≤(a+b)*y := by
  have hh := mul_le_mul_of_nonneg_left hxy ha
  linarith

/-- Monotonicity of the weighted colour moment under a lower bound
    on the actual missing-colour mass. -/
theorem momentMonotone (M A H C : Rat) (hM : A≤M) (hA : 0≤A)
    (hH : 0≤H) (hm : M*M≤C*(H+M)) :
    A*A≤C*(H+A) := by
  by_cases hz : H+M=0
  · have hM0 : M=0 := by linarith
    have hA0 : A=0 := by linarith
    have hH0 : H=0 := by linarith
    simp [hA0,hH0]
  · have hp : 0<H+M := lt_of_le_of_ne (by linarith) (Ne.symm hz)
    have h1 := mul_nonneg (show 0≤M-A by linarith)
      (add_nonneg (mul_nonneg hA (by linarith : 0≤M))
        (mul_nonneg hH (by linarith : 0≤M+A)))
    have he : M*M*(H+A)-A*A*(H+M)=(M-A)*(A*M+H*(M+A)) := by ring
    have h2 := mul_le_mul_of_nonneg_right hm (show 0≤H+A by linarith)
    have h3 : A*A*(H+M)≤(C*(H+A))*(H+M) := by nlinarith
    by_contra hn
    have hb := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hp
    exact (not_lt_of_ge h3) hb

/-- Actual-colour restriction on the scaled incoming mass. The moment
    inequality and weighted graph independence are explicit premises;
    see the written graph proof for the finite weighted counts. -/
theorem momentCap (A Z C c M : Rat)
    (hA : 0≤A) (hZ : 0<Z) (hc : 0≤c)
    (hM : A*Z≤M) (hm : M*M≤C*(4*c*Z*Z+M)) :
    (A*A-4*C*c)*Z≤C*A := by
  have hh := momentMonotone M (A*Z) (4*c*Z*Z) C hM
    (mul_nonneg hA hZ.le) (by positivity) hm
  have he : ((A*A-4*C*c)*Z)*Z≤(C*A)*Z := by nlinarith
  by_contra hn
  have hb := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hZ
  exact (not_lt_of_ge he) hb

/-- Capped rank-sensitive quadratic reserve, using the old verified
    concavity theorem by an exact positive rescaling. -/
def rankReserve (T c Z : Rat) : Rat :=
  (2/c)*V82.reserve (T/2) (c*Z/2)

theorem rankReserveConcave (T c x y w : Rat) (hc : 0<c)
    (hw : 0≤w) (hw1 : w≤1) :
    (1-w)*rankReserve T c x+w*rankReserve T c y≤
      rankReserve T c ((1-w)*x+w*y) := by
  have h := V82.reserveConcave (T/2) (c*x/2) (c*y/2) w hw hw1
  have h1 := mul_le_mul_of_nonneg_left h (show 0≤(2:Rat)/c by positivity)
  have he : (1-w)*(c*x/2)+w*(c*y/2)=c*((1-w)*x+w*y)/2 := by ring
  rw [he] at h1
  unfold rankReserve
  nlinarith

theorem rankReserveFormula (T c Z : Rat) (hc : 0<c) :
    rankReserve T c Z=(T*T-(max 0 (T-2*c*Z))^2)/(4*c) := by
  have h := V82.scaledReserve T (c*Z/2)
  have he : T-4*(c*Z/2)=T-2*c*Z := by ring
  rw [he] at h
  unfold rankReserve
  apply (eq_div_iff (show 4*c≠0 by positivity)).mpr
  calc
    ((2/c)*V82.reserve (T/2) (c*Z/2))*(4*c)
        = 8*V82.reserve (T/2) (c*Z/2) := by field_simp [ne_of_gt hc]; ring
    _ = _ := h

/-- Maximizing over the sampled mass, not over graph configurations,
    gives the stated capped reserve. -/
theorem rankReservePay (T c Z S : Rat)
    (hc : 0<c) (hT : 0≤T) (hZ : 0≤Z)
    (hpay : ∀ w : Rat,0≤w→w≤Z→T*w-c*w*w≤S) :
    rankReserve T c Z≤S := by
  rw [rankReserveFormula T c Z hc]
  by_cases he : T≤2*c*Z
  · rw [max_eq_left (sub_nonpos.mpr he)]
    have h2c : 0<2*c := by positivity
    have hh := hpay (T/(2*c)) (div_nonneg hT h2c.le)
      ((div_le_iff₀ h2c).mpr (by nlinarith))
    have hEq : (T*T-(0:Rat)^2)/(4*c)=
      T*(T/(2*c))-c*(T/(2*c))*(T/(2*c)) := by
      field_simp [ne_of_gt hc]; ring
    rw [hEq]
    exact hh
  · rw [max_eq_right (show 0≤T-2*c*Z by linarith)]
    have hEq : (T*T-(T-2*c*Z)^2)/(4*c)=T*Z-c*Z*Z := by
      field_simp [ne_of_gt hc]; ring
    rw [hEq]
    exact hpay Z hZ le_rfl

variable {V L : Type} [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L]

/-- Every tight independent replacement disjoint from an anchor
    dominates the original private clique through its OWN vertices,
    not through any of the untouched pivots. -/
theorem privateDomination (adj : V→V→Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V,V56.Independent adj S→S.card≤Fintype.card L)
    (i : L) (A T : Finset V) (U : Finset L)
    (hi : i∈U) (hA : V65.privateVertices adj p i⊆A)
    (hd : Disjoint T A) (ht : V56.Independent adj T)
    (htc : T.card=U.card) (hs : ∀ x∈T,V56.supports adj p x⊆U) :
    (V65.privateVertices adj p i).card≤
       ∑ x∈T,(A.filter (fun y=>adj x y)).card := by
  classical
  let Q := T.biUnion (fun x=>A.filter (fun y=>adj x y))
  have hsub : V65.privateVertices adj p i⊆Q := by
    intro y hy
    by_contra hn
    have hyA := hA hy
    have hyT : y∉T := fun h=>(Finset.disjoint_left.mp hd) h hyA
    have hdis : Disjoint T ({y}:Finset V) := by
      apply Finset.disjoint_left.mpr
      intro z hz hzy
      have he := Finset.mem_singleton.mp hzy
      subst z
      exact hyT hz
    have hcross : ∀ x∈T,∀ z∈({y}:Finset V),¬adj x z := by
      intro x hx z hz ha
      have he := Finset.mem_singleton.mp hz
      subst z
      exact hn (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hyA,ha⟩⟩)
    have hys : ∀ z∈({y}:Finset V),V56.supports adj p z⊆U := by
      intro z hz
      have he := Finset.mem_singleton.mp hz
      subst z
      rw [(V65.mem_private adj p i y).mp hy]
      exact Finset.singleton_subset_iff.mpr hi
    have hh := V65.noExtension adj sym p hp hmax T {y} U ht
      (V65.singletonIndependent adj y) hdis hcross hs hys
    rw [htc,Finset.card_singleton] at hh
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- The stronger tail anchor constraint uses the quota on the anchor
    plus the tight pair, instead of only a per-vertex contact cap. -/
theorem pairAnchorCost (r b m contacts : Nat) (hr : 1≤r)
    (hdom : r≤b+contacts)
    (hquota : 4*(r-1)+2*contacts≤2*m+4*r+2) :
    r≤b+m+3 := by omega

/-- Scalar overfill exclusion for exact doubles. A positive maximum
    minimum miss gives a two-pivot replacement outside the cheap
    b-vertex anchor; if all are zero the r+1 quota suffices. -/
theorem cheapTail (r b m X : Nat) (_hpos : 1≤b)
    (hcost : 2*m≤2*b*X+b*(b-1))
    (hgap : 2*b+2*b*X+b*(b-1)+6<2*r)
    (hanchor : r≤b+m+3) : False := by omega

#print axioms massShift
#print axioms momentMonotone
#print axioms momentCap
#print axioms rankReserveConcave
#print axioms rankReserveFormula
#print axioms rankReservePay
#print axioms privateDomination
#print axioms pairAnchorCost
#print axioms cheapTail
end V86

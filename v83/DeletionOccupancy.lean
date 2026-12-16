import IncidencePayment
open Finset
open scoped BigOperators
namespace V83
set_option linter.unusedSectionVars false
variable {V L : Type} [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L]

/-- Count a disjoint removed set with unit or larger excess against
    the full finite nonnegative mass. -/
theorem removedMass (A Z : Finset V) (w : V→Nat)
    (hd : Disjoint A Z) (hz : ∀ x∈Z,1≤w x) :
    (∑ x∈A,w x)+Z.card≤∑ x : V,w x := by
  classical
  have hzsum := V56.sumNatMono Z (fun _=>1) w hz
  have hzcard : Z.card≤∑ x∈Z,w x := by simpa using hzsum
  let Q := A∪Z
  have hQ : (∑ x∈Q,w x)=(∑ x∈A,w x)+∑ x∈Z,w x := by
    exact Finset.sum_union hd
  have hcover : Q∪((Finset.univ : Finset V)\Q)=Finset.univ := by
    ext x
    simp
  have hdis : Disjoint Q ((Finset.univ : Finset V)\Q) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 hx
  have h := Finset.sum_union (f:=w) hdis
  rw [hcover,hQ] at h
  omega

/-- A common neighbour of distinct pivots contributes at least one
    unit to the support excess removed on deleting either pivot. -/
theorem commonFee (adj : V→V→Prop)
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (i j : L) (hij : i≠j) (x : V)
    (hi : adj (p i) x) (hj : adj (p j) x) :
    1≤(V56.supports adj p x).card-1 := by
  have hs : ({i,j}:Finset L)⊆V56.supports adj p x := by
    intro k hk
    rcases Finset.mem_insert.mp hk with he|he
    · subst k
      exact (V56.mem_supports adj p x i).mpr (Or.inr (sym hi))
    · have h := Finset.mem_singleton.mp he
      subst k
      exact (V56.mem_supports adj p x j).mpr (Or.inr (sym hj))
  have hc := Finset.card_le_card hs
  have h2 : ({i,j}:Finset L).card=2 := by simp [hij]
  rw [h2] at hc
  omega

/-- Weighted analogue of V66.tightDeletion. Excess removed with a
    certified loss Z is available before testing the residual cap.
    The new pivot family need not be the original one or minimize
    any degree sum. -/
theorem weightedDeletion (adj : V→V→Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V,V56.Independent adj S→S.card≤Fintype.card L)
    (i : L) (r : Nat) (hr : 1≤r)
    (hsize : Fintype.card V=Fintype.card L*r+1)
    (hsmall : ((Finset.univ : Finset V).filter (fun x=>adj (p i) x)).card<r)
    (Z : Finset V) (hz : ∀ x∈Z,adj (p i) x)
    (hfee : ∀ x∈Z,1≤(V56.supports adj p x).card-1)
    (hbudget : (∑ x : V,((V56.supports adj p x).card-1))≤r+Z.card) :
    ∃ X : Finset V,
      X⊆V66.residual adj {p i} ∧
      (V66.active ({i}:Finset L)).map p⊆X ∧
      X.card=(Fintype.card L-1)*r+1 ∧
      (∀ S : Finset V,S⊆X→V56.Independent adj S→S.card≤Fintype.card L-1) ∧
      (∀ x∈X,1≤(V56.supports adj p x\{i}).card) ∧
      (∑ x∈X,((V56.supports adj p x\{i}).card-1))≤r := by
  classical
  let T : Finset V := {p i}
  let U : Finset L := {i}
  let N := (Finset.univ : Finset V).filter (fun x=>adj (p i) x)
  let C := T∪N
  let Q := V66.residual adj T
  have hts : ∀ x∈T,V56.supports adj p x⊆U := by
    intro x hx j hj
    have he : x=p i := Finset.mem_singleton.mp hx
    subst x
    apply Finset.mem_singleton.mpr
    rcases (V56.mem_supports adj p (p i) j).mp hj with he|ha
    · exact (p.injective he).symm
    · by_contra hn
      have hbad := hp (p i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        (p j) (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
        (fun h=>hn (p.injective h).symm)
      exact hbad ha
  have hT : V56.Independent adj T := V65.singletonIndependent adj (p i)
  have hc : C.card≤r := by
    have hh := Finset.card_union_le T N
    have hTc : T.card=1 := by simp [T]
    change N.card<r at hsmall
    change (T∪N).card≤r
    omega
  have hQ : Q=(Finset.univ : Finset V)\C := by
    ext x
    simp [Q,C,T,N,V66.mem_residual]
  have hsum : Q.card+C.card=Fintype.card V := by
    rw [hQ,Finset.card_sdiff_of_subset (Finset.subset_univ C),Finset.card_univ]
    have h := Finset.card_le_card (Finset.subset_univ C)
    rw [Finset.card_univ] at h
    omega
  have hL : 1≤Fintype.card L := by
    have h : 0<(Finset.univ : Finset L).card := Finset.card_pos.mpr ⟨i,Finset.mem_univ _⟩
    have hh : 0<Fintype.card L := by simpa using h
    omega
  have hQc : (Fintype.card L-1)*r+1≤Q.card :=
    V66.sizeAfterDeletion (Fintype.card L) r 1 (Fintype.card V) C.card Q.card hsize hL
      (by simpa using hc) hsum
  let P := (V66.active U).map p
  have hPc : P.card=Fintype.card L-1 := by
    change ((Finset.univ\U).map p).card=_
    rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ]
    simp [U]
  have hPQ : P⊆Q := V66.untouchedSurvive adj p T U hts
  have hPbound : P.card≤(Fintype.card L-1)*r+1 := by
    rw [hPc]
    have hh := Nat.mul_le_mul_left (Fintype.card L-1) hr
    omega
  obtain ⟨X,hPX,hX,hXc⟩ := V66.trimContaining P Q _ hPQ hPbound hQc
  have hdis : Disjoint X Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hxz
    exact ((V66.mem_residual adj T x).mp (hX hx)).2 (p i) (by simp [T]) (hz x hxz)
  let w : V→Nat := fun x=>(V56.supports adj p x).card-1
  have hmass := removedMass X Z w hdis hfee
  change (∑ x∈X,w x)+Z.card≤∑ x : V,w x at hmass
  have hbudget' : (∑ x : V,w x)≤r+Z.card := hbudget
  have hmono := V56.sumNatMono X (fun x=>(V56.supports adj p x\U).card-1) w (by
    intro x _
    dsimp [w]
    have h := Finset.card_le_card (Finset.sdiff_subset : V56.supports adj p x\U⊆V56.supports adj p x)
    omega)
  refine ⟨X,hX,hPX,hXc,?_,?_,?_⟩
  · intro S hSX hS
    have h := V66.residualRank adj sym hmax T S hT hS (hSX.trans hX)
    simpa [T] using h
  · intro x hx
    have h := V66.survivingSupport adj sym p hp hmax T U hT hts (by simp [T,U]) x (hX hx)
    exact Finset.card_pos.mpr h
  · change (∑ x∈X,((V56.supports adj p x\U).card-1))≤r
    omega

/-- Scalar form of the stronger swap inequality. The new excess after
    the swap and the deleted common-neighbour mass are explicit. -/
theorem deletionSwap (r E Enew loss d v wi wj : Int)
    (hnew : Enew=E+d+v-wi-wj)
    (hminimal : r+loss<Enew) :
    wi+wj+(r-E)+loss+1≤d+v := by omega

/-- Every routed vertex is owned by exactly one row. The eligible
    exterior owner sets are disjoint from the receiver's own vertices.
    This is the finite cardinality form of Z<=a-o. -/
theorem occupancyCount (A O : Finset V) (I : Finset L) (Y : L→Finset V)
    (hO : O⊆A) (hsub : ∀ i∈I,Y i⊆A\O)
    (hdis : ∀ i∈I,∀ j∈I,i≠j→Disjoint (Y i) (Y j)) :
    (∑ i∈I,(Y i).card)+O.card≤A.card := by
  have h := V81.disjointWeightBudget I (A\O) Y (fun _=>1) (fun i=>(Y i).card)
    hsub hdis (by intro i _;simp)
  have hones : (∑ _x∈A\O,(1:Nat))=(A\O).card := by simp
  rw [hones] at h
  have he := Finset.card_sdiff_of_subset hO
  have hl := Finset.card_le_card hO
  omega

/-- The receiving row and the incoming routed mass share one capacity.
    The quadratic sampling penalty cancels the actual owned mass. -/
theorem occupancyPay (T0 o a Z beta cost S : Rat)
    (hZ : 0≤Z) (hcap : Z+o≤a)
    (hbeta : beta+2*a≤T0) (hcost : cost≤beta*Z)
    (hquota : (T0-2*o)*Z-2*Z*Z≤S) :
    cost≤S := by
  have hh := mul_nonneg hZ (show 0≤T0-2*o-2*Z-beta by linarith)
  nlinarith

theorem occupancyUniform (e c X P o a Z cost S : Rat)
    (hZ : 0≤Z) (ha : a≤c) (hcap : Z+o≤a)
    (hbudget : 3*c+X+P+e≤1)
    (hcost : cost≤(c+X)*Z)
    (hquota : (1-e-P-2*o)*Z-2*Z*Z≤S) :
    cost≤S :=
  occupancyPay (1-e-P) o a Z (c+X) cost S hZ hcap (by linarith) hcost hquota

theorem occupancyTwo (R a o Z cost S : Rat)
    (hR : 997≤R) (ha : a≤241*R/1000) (hZ : 0≤Z) (hcap : Z+o≤a)
    (hcost : cost≤(482*R/1000+1)*Z)
    (hquota : (R-1-R/30-2*o)*Z-2*Z*Z≤S) :
    cost≤S := by
  apply occupancyPay (R-1-R/30) o a Z (482*R/1000+1) cost S hZ hcap
  · linarith
  · exact hcost
  · exact hquota

def occupancyOK (q : Nat) (c X P : Rat) : Prop :=
  let e : Rat := 1/997
  let k : Rat := q
  let n : Rat := 2*k-2
  let K := c*c+e
  0≤c ∧ 0≤X ∧ 0≤P ∧
  min (k*(k-1)/2*K) (4*min ((k-1)*K) (c+(k-1)*e))≤X*X ∧
  min (n*(n-1)/2*K) (4*min ((n-1)*K) (c+(n-1)*e))≤P*P ∧
  3*c+X+P+e<1
instance (q : Nat) (c X P : Rat) : Decidable (occupancyOK q c X P) := by
  unfold occupancyOK
  infer_instance

theorem occupancyFamilies :
    occupancyOK 3 (137/1000) (243549/1000000) (344431/1000000) ∧
    occupancyOK 4 (103/1000) (263955/1000000) (417349/1000000) ∧
    occupancyOK 5 (82/1000) (277975/1000000) (465142/1000000) ∧
    occupancyOK 10 (50/1000) (355118/1000000) (488063/1000000) ∧
    occupancyOK 20 (30/1000) (380301/1000000) (518118/1000000) ∧
    occupancyOK 40 (7/1000) (405110/1000000) (569227/1000000) := by decide +kernel

#print axioms removedMass
#print axioms commonFee
#print axioms weightedDeletion
#print axioms deletionSwap
#print axioms occupancyCount
#print axioms occupancyPay
#print axioms occupancyUniform
#print axioms occupancyTwo
#print axioms occupancyFamilies
end V83

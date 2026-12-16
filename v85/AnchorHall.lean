import WeightedHall
open Finset
open scoped BigOperators
namespace V85
set_option linter.unusedSectionVars false
variable {V L : Type} [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L]

/-- An arbitrary r-vertex anchor which contains only one original pivot
    either has an exterior full independent set or yields a smaller
    exactly sized weighted frame. No two-support premise is used. -/
theorem anchorAlternative (adj : V→V→Prop)
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x)
    (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V,V56.Independent adj S→S.card≤Fintype.card L)
    (r : Nat) (i : L) (A : Finset V)
    (hsize : Fintype.card V=Fintype.card L*r+1)
    (hA : A.card=r)
    (hkeep : ∀ j : L,j≠i→p j∉A)
    (hE : (∑ x : V,((V56.supports adj p x).card-1))≤r) :
    (∃ S : Finset V,S⊆Finset.univ\A ∧ V56.Independent adj S ∧
        S.card=Fintype.card L) ∨
    (let X := (Finset.univ : Finset V)\A
     let J := (Finset.univ : Finset L)\{i}
     J.map p⊆X ∧ X.card=(Fintype.card L-1)*r+1 ∧
       (∀ S : Finset V,S⊆X→V56.Independent adj S→S.card≤Fintype.card L-1) ∧
       (∀ x∈X,1≤(V56.supports adj p x∩J).card) ∧
       (∑ x∈X,((V56.supports adj p x∩J).card-1))≤r) := by
  classical
  by_cases he : ∃ S : Finset V,S⊆Finset.univ\A ∧ V56.Independent adj S ∧
      S.card=Fintype.card L
  · exact Or.inl he
  · right
    let X := (Finset.univ : Finset V)\A
    let J := (Finset.univ : Finset L)\{i}
    let P := J.map p
    have hL : 0<Fintype.card L := by
      have hh : 0<(Finset.univ : Finset L).card := Finset.card_pos.mpr ⟨i,Finset.mem_univ _⟩
      simpa using hh
    have hJ : J.card=Fintype.card L-1 := by
      change ((Finset.univ : Finset L)\{i}).card=_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Finset.card_singleton]
    have hP : P⊆X := by
      intro x hx
      obtain ⟨j,hj,hxj⟩ := Finset.mem_map.mp hx
      subst x
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        hkeep j (by
          intro hj'
          subst j
          exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton_self _))⟩
    have hc : X.card=(Fintype.card L-1)*r+1 := by
      change ((Finset.univ : Finset V)\A).card=_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hsize,hA]
      have h := Nat.sub_add_cancel (show 1≤Fintype.card L by omega)
      have hh := congrArg (fun n : Nat=>n*r) h
      rw [Nat.add_mul,one_mul] at hh
      omega
    have hbound : ∀ S : Finset V,S⊆X→V56.Independent adj S→S.card≤Fintype.card L-1 := by
      intro S hSX hS
      have hh := hmax S hS
      by_contra hn
      have hEq : S.card=Fintype.card L := by omega
      exact he ⟨S,hSX,hS,hEq⟩
    have hPi : V56.Independent adj P := by
      apply V56.independent_mono adj hp
      intro x hx
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩
    have hnempty : ∀ x∈X,1≤(V56.supports adj p x∩J).card := by
      intro x hx
      by_contra hn
      have hn' : V56.supports adj p x∩J=∅ := Finset.card_eq_zero.mp (by omega)
      have hxP : x∉P := by
        intro hxp
        obtain ⟨j,hj,hjx⟩ := Finset.mem_map.mp hxp
        have hj' : j∈V56.supports adj p x∩J := Finset.mem_inter.mpr
          ⟨(V56.mem_supports adj p x j).mpr (Or.inl hjx.symm),hj⟩
        rw [hn'] at hj'
        simp at hj'
      have hcross : ∀ u∈P,∀ v∈({x}:Finset V),¬adj u v := by
        intro u hu v hv hav
        have hve := Finset.mem_singleton.mp hv
        subst v
        obtain ⟨j,hj,hju⟩ := Finset.mem_map.mp hu
        subst u
        have hj' : j∈V56.supports adj p x∩J := Finset.mem_inter.mpr
          ⟨(V56.mem_supports adj p x j).mpr (Or.inr (sym hav)),hj⟩
        rw [hn'] at hj'
        exact Finset.notMem_empty _ hj'
      have hS := V56.independent_union adj sym P {x} hPi (V65.singletonIndependent adj x) hcross
      have hdis : Disjoint P ({x}:Finset V) := by
        apply Finset.disjoint_left.mpr
        intro z hz hzx
        have h := Finset.mem_singleton.mp hzx
        subst z
        exact hxP hz
      have hsub : P∪{x}⊆X := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · exact hP hz
        · have hz' := Finset.mem_singleton.mp hz
          subst z
          exact hx
      have hb := hbound (P∪{x}) hsub hS
      have hPc : P.card=Fintype.card L-1 := by
        change (J.map p).card=_
        rw [Finset.card_map,hJ]
      rw [Finset.card_union_of_disjoint hdis,hPc,Finset.card_singleton] at hb
      omega
    let w : V→Nat := fun x=>(V56.supports adj p x).card-1
    have hmass := V83.removedMass X (∅ : Finset V) w (by simp) (by simp)
    simp only [Finset.card_empty,Nat.add_zero] at hmass
    have hmono := V56.sumNatMono X (fun x=>(V56.supports adj p x∩J).card-1) w (by
      intro x _
      have h := Finset.card_le_card (Finset.inter_subset_left :
        V56.supports adj p x∩J⊆V56.supports adj p x)
      dsimp [w]
      omega)
    exact ⟨hP,hc,hbound,hnempty,hmono.trans (hmass.trans hE)⟩

/-- A light-label group with controlled minimum-miss cost cannot
    fill the b private-deficit slots, by the r-vertex anchor bound.
    The actual graph cost and foreign-colour tangent are premises. -/
theorem anchorCapacity (r h b k m a X : Int)
    (hb : 1≤b) (hbk : b≤k) (hX : 0≤X) (ha : 1≤a)
    (hbound : 2*a*(r-h)-h*(h-1)≤m*a*(a+1))
    (hcost : 2*m≤2*b*X+b*(b-1))
    (hgap : (2*k*X+k*(k-1))*a*(a+1)<
       2*(2*a*(r-h)-h*(h-1))) : False := by
  have hh := mul_le_mul_of_nonneg_left hbk hX
  have h2 := mul_le_mul hbk (show b-1≤k-1 by omega)
    (show 0≤b-1 by omega) (show 0≤k by omega)
  have he : 2*m≤2*k*X+k*(k-1) := by nlinarith
  have hm := mul_le_mul_of_nonneg_right he (show 0≤a*(a+1) by positivity)
  nlinarith

/-- Weighted higher supports can account for only a bounded number
    of exceptions to a cheap-subfamily capacity. -/
theorem weightedLightCapacity (D B l cheap exceptional F q : Nat)
    (hD : D=cheap+exceptional)
    (hc : cheap+l≤B)
    (hfee : exceptional*(q-1)≤F) :
    (D+l)*(q-1)≤B*(q-1)+F := by
  have hh := Nat.mul_le_mul_right (q-1) hc
  calc
    (D+l)*(q-1) = (cheap+l)*(q-1)+exceptional*(q-1) := by rw [hD];ring
    _ ≤ B*(q-1)+F := Nat.add_le_add hh hfee

/-- Every proper light set requires boundary vertices, after paying
    for the high-support exceptions with their weighted excess. -/
theorem boundaryCapacity (D B BJ BK DJ DK cross l exceptions : Nat)
    (hD : D=B+1) (hB : B=BJ+BK)
    (hpartition : D=DJ+DK+cross)
    (hJ : DJ+l≤BJ+exceptions) (hK : DK≤BK) :
    l+1≤cross+exceptions := by omega

theorem residual40 : ¬((418:Nat)+37≤447) := by decide

theorem light13Tangent :
    (2*(13:Int)*13+13*(13-1))*2*(2+1)<
       2*(2*2*(998-40)-40*(40-1)) := by decide

#print axioms anchorAlternative
#print axioms anchorCapacity
#print axioms weightedLightCapacity
#print axioms boundaryCapacity
#print axioms residual40
#print axioms light13Tangent
end V85

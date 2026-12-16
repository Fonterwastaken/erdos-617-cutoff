import WeightedReceiver
open Finset
open scoped BigOperators
namespace V87
set_option linter.unusedSectionVars false
variable {V L : Type} [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L]

/-- General weighted anchor reduction, with any number of retained pivots.
    The cardinal premise is what allows an exactly sized smaller core. -/
theorem multiAnchorAlternative (adj : V→V→Prop)
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (r : Nat) (hr : 1≤r) (A : Finset V) (J : Finset L)
    (hkeep : J.map p⊆Finset.univ\A)
    (hsize : J.card*r+1≤((Finset.univ : Finset V)\A).card)
    (hE : (∑ x : V,((V56.supports adj p x).card-1))≤r) :
    (∃ S : Finset V,S⊆Finset.univ\A ∧ V56.Independent adj S ∧
        S.card=J.card+1) ∨
    (∃ X : Finset V,X⊆Finset.univ\A ∧ J.map p⊆X ∧
       X.card=J.card*r+1 ∧
       (∀ S : Finset V,S⊆X→V56.Independent adj S→S.card≤J.card) ∧
       (∀ x∈X,1≤(V56.supports adj p x∩J).card) ∧
       (∑ x∈X,((V56.supports adj p x∩J).card-1))≤r) := by
  classical
  by_cases he : ∃ S : Finset V,S⊆Finset.univ\A ∧ V56.Independent adj S ∧
      S.card=J.card+1
  · exact Or.inl he
  · right
    let P := J.map p
    have hc : P.card≤J.card*r+1 := by
      change (J.map p).card≤_
      rw [Finset.card_map]
      have hh := Nat.mul_le_mul_left J.card hr
      omega
    obtain ⟨X,hPX,hX,hXc⟩ := V66.trimContaining P (Finset.univ\A)
      (J.card*r+1) hkeep hc hsize
    have hbound : ∀ S : Finset V,S⊆X→V56.Independent adj S→S.card≤J.card := by
      intro S hSX hS
      by_contra hn
      obtain ⟨T,hTS,hTc⟩ := Finset.exists_subset_card_eq (show J.card+1≤S.card by omega)
      exact he ⟨T,hTS.trans (hSX.trans hX),V56.independent_mono adj hS hTS,hTc⟩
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
        have he := Finset.mem_singleton.mp hzx
        subst z
        exact hxP hz
      have hsub : P∪{x}⊆X := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · exact hPX hz
        · have hz' := Finset.mem_singleton.mp hz
          subst z
          exact hx
      have hb := hbound (P∪{x}) hsub hS
      have hPc : P.card=J.card := by simp [P]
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
    exact ⟨X,hX,hPX,hXc,hbound,hnempty,hmono.trans (hmass.trans hE)⟩

/-- An outside independent family spends the anchor's tangent edge
    excess according to the number of its contacts, not just absence. -/
theorem tangentTransfer (q n r e N a u contacts : Int)
    (hq : 0≤q)
    (hN : n-contacts≤N) (ha : a≤r-u)
    (he : 2*q*N-q*(q+1)*a≤2*e) :
    q*(q+1)*u-2*q*contacts≤2*e-2*q*n+q*(q+1)*r := by
  have hn := mul_le_mul_of_nonneg_left hN (show 0≤2*q by omega)
  have hc := mul_le_mul_of_nonneg_left ha (show 0≤q*(q+1) by positivity)
  nlinarith

theorem balancedDeficiency (r e N a u z : Int)
    (hN : 2*r-u+z≤N) (ha : a≤r-u)
    (he : 2*N-3*a≤e) :
    u+2*z≤e-r := by omega

/-- Two-level contact deficiency, with rational lower bound 19/11 on
    sqrt(3). The weighted independent-set and Cauchy sums are premises. -/
theorem rationalMoment (d z H E : Int)
    (hM : (11*d-3*z)^2≤121*E*(H+d-z)) :
    (19*d+3*(d-2*z))^2≤242*E*(2*H+d+(d-2*z)) := by nlinarith

/-- A uniform consequence of the joint moment. All terms are exact
    integers; no square-root or division approximation is needed. -/
theorem halfDeficitBound (d d0 z H E : Int)
    (hd0 : 0<d0) (hd : d0≤d) (hz : 2*z≤d)
    (hH : 0≤H) (hscale : 13*d0≤12*H)
    (hm : (11*d-3*z)^2≤121*E*(H+d-z)) :
    361*d0^2≤242*E*(2*H+d0) := by
  let v := d-d0
  let u := d-2*z
  let A := 2*H+d0
  have hv : 0≤v := by dsimp [v];omega
  have hu : 0≤u := by dsimp [u];omega
  have hA : 0<A := by dsimp [A];omega
  have hsc : 0≤12*H-13*d0 := by omega
  have he : (19*d+3*u)^2*A-361*d0^2*(2*H+d+u) =
      361*v*d0*(4*H+d0)+361*v^2*A+
      19*u*d0*(12*H-13*d0)+114*v*u*A+9*u^2*A := by
    dsimp [u,v,A]
    ring
  have hnon : 0≤(19*d+3*u)^2*A-361*d0^2*(2*H+d+u) := by
    rw [he]
    positivity
  have h1 := rationalMoment d z H E hm
  change (19*d+3*u)^2≤242*E*(2*H+d+u) at h1
  have h2 := mul_le_mul_of_nonneg_right h1 hA.le
  have hpos : 0<2*H+d+u := by omega
  by_contra hn
  have hp := mul_lt_mul_of_pos_right (show 242*E*A<361*d0^2 by
    dsimp [A];omega) hpos
  nlinarith

theorem rank40Anchor (E : Int)
    (hm : 361*921^2≤242*E*(2*1482+921)) :
    326≤E := by omega

theorem rank50Anchor (E : Int)
    (hm : 361*901^2≤242*E*(2*2352+901)) :
    217≤E := by omega

#print axioms multiAnchorAlternative
#print axioms tangentTransfer
#print axioms balancedDeficiency
#print axioms rationalMoment
#print axioms halfDeficitBound
#print axioms rank40Anchor
#print axioms rank50Anchor
end V87

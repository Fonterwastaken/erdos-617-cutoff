import HighRank
open Finset
open scoped BigOperators
namespace V90
set_option linter.unusedSectionVars false
variable {V L : Type} [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L]

/-- Every pair of missed private vertices of an exact double is
    joined in the selected colour. The actual support exchange
    is used, not a scalar product bound. -/
theorem missedJoin (adj : V→V→Prop)
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V,V56.Independent adj S→S.card≤Fintype.card L)
    (i j : L) (hij : i≠j) (v x y : V)
    (hv : V56.supports adj p v=({i,j}:Finset L))
    (hx : x∈V65.privateVertices adj p j)
    (hy : y∈V65.privateVertices adj p i)
    (hvx : v≠x) (hvy : v≠y) (hxy : x≠y)
    (hnvx : ¬adj v x) (hnvy : ¬adj v y) : adj x y := by
  classical
  by_contra hn
  have hts : ∀ z∈({v,x}:Finset V),V56.supports adj p z⊆({i,j}:Finset L) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with he|he
    · subst z
      rw [hv]
    · have he' := Finset.mem_singleton.mp he
      subst z
      rw [(V65.mem_private adj p j x).mp hx]
      exact Finset.singleton_subset_iff.mpr (by simp)
  have he := V65.oneListEmpty adj sym p hp hmax {v,x} {i,j} i
    (by simp) (V65.pairIndependent adj sym v x hnvx) hts (by simp [hij,hvx])
  have hm : y∈V65.missed adj p {v,x} i := by
    apply (V65.mem_missed adj p {v,x} i y).mpr
    refine ⟨(V65.mem_private adj p i y).mp hy,?_,?_⟩
    · simp [Ne.symm hvy,Ne.symm hxy]
    · intro z hz
      rcases Finset.mem_insert.mp hz with hh|hh
      · subst z
        exact hnvy
      · have hh' := Finset.mem_singleton.mp hh
        subst z
        exact hn
  rw [he] at hm
  simp at hm

/-- A fixed outside tight pair protects a unit private clique against
    all exterior vertices other than the two members of that pair.
    The missing-edge count on the r-anchor is r-1-contacts. -/
theorem protectedContact (r m contacts : Nat)
    (hr : 1≤r) (hanchor : r≤1+m+3) (hm : m+contacts=r-1) :
    contacts≤3 := by omega

/-- Two low-contact vertices cannot jointly dominate a large private
    clique. This is the finite graph step in the star exclusion. -/
theorem starFromContacts (adj : V→V→Prop) [DecidableRel adj]
    (C : Finset V) (v x : V)
    (hsize : 6<C.card)
    (hv : (C.filter (fun y=>adj v y)).card≤3)
    (hx : (C.filter (fun y=>adj x y)).card≤3)
    (hjoin : ∀ y∈C,¬adj v y→adj x y) : False := by
  let A := C.filter (fun y=>adj v y)
  let B := C.filter (fun y=>adj x y)
  have hcov : C⊆A∪B := by
    intro y hy
    by_cases h : adj v y
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy,h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy,hjoin y hy h⟩))
  have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le A B)
  change A.card≤3 at hv
  change B.card≤3 at hx
  omega

/-- A near-complete attachment clique of b+1 vertices cannot exist:
    the anchor plus one has at most b+1 missing pairs. -/
theorem nearAttachmentCap (r b n : Nat)
    (hsmall : b+1<r-1)
    (hquota : b+1≤n → r-1≤b+1) : n≤b := by omega

/-- A saturated near-complete anchor forbids any further complete
    attachment, even if it is nonadjacent to all its extra vertices. -/
theorem saturatedNoExtra (r b : Nat)
    (hsmall : 2*b<r-1)
    (hquota : r-1≤2*b) : False := by omega

/-- The matching removes all exceptional private representatives
    except one per protected row. Two exterior vertices and all
    earlier representatives still leave a nonempty missed list. -/
theorem protectedRoom (r h D E F q : Nat)
    (hr : 998≤r) (hh : 3*r≤4*h)
    (hD : h+1≤D) (hE : E≤r)
    (hF : E=D+F) (hq : q≤F+2) :
    3*(q-1)<r-8 := by omega

/-- Count both endpoints of each unit-unit edge. All counted
    attachments form cliques on their receiving private rows. -/
theorem matchingBudget
    (r h D E F t l k z p m n Iu In C A sat : Int)
    (hl : l=z+2*p) (hh : h=l+k)
    (hneed : 2*z+2*p≤m+Iu)
    (hD : D=p+m+n+t)
    (hF : E=D+F) (ht : t≤F) (hE : E≤r)
    (hI : Iu+In=2*t+F)
    (hA : A=D-1-l-2*k)
    (hprotect : 2*p≤C+F)
    (hcap : C≤D-1-h+sat)
    (hsat : sat≤n+In) :
    9*h+5+4*A+n+In+2*F≤7*r := by omega

theorem matchingBudgetExact
    (h D E F t l k z p m n Iu In C A sat : Int)
    (hl : l=z+2*p) (hh : h=l+k)
    (hneed : 2*z+2*p≤m+Iu)
    (hD : D=p+m+n+t)
    (hF : E=D+F)
    (hI : Iu+In=2*t+F)
    (hA : A=D-1-l-2*k)
    (hprotect : 2*p≤C+F)
    (hcap : C≤D-1-h+sat)
    (hsat : sat≤n+In) :
    9*h+5+4*A+n+In+4*F≤7*E+2*t := by omega

theorem globalRank (r h : Int) (hr : 998≤r)
    (hlarge : 3*r≤4*h→9*h+5≤7*r) :
    9*h+5≤7*r := by
  by_cases hh : 3*r≤4*h
  · exact hlarge hh
  · omega

theorem rank998 (h : Nat) (hh : 9*h+5≤7*998) : h≤775 := by omega

theorem extreme998 (E F A n In : Nat)
    (hE : E≤998) (hb : 9*775+5+4*A+n+In+2*F≤7*E) :
    E=998 ∧ 4*A+n+In+2*F≤6 := by omega

#print axioms missedJoin
#print axioms protectedContact
#print axioms starFromContacts
#print axioms nearAttachmentCap
#print axioms saturatedNoExtra
#print axioms protectedRoom
#print axioms matchingBudget
#print axioms matchingBudgetExact
#print axioms globalRank
#print axioms rank998
#print axioms extreme998
end V90

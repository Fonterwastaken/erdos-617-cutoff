import TransversalCuts
open Finset
open scoped BigOperators
namespace V71
set_option linter.unusedSectionVars false
variable {V L : Type} [DecidableEq V] [DecidableEq L]

/-- After the first rank drop, any full clique can be removed. The graph
    hypothesis on outside contacts follows from the original quota. -/
theorem fullCliqueDrop (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x)
    (X C S : Finset V) (r h : Nat)
    (hC : C⊆X) (hc : C.card=r) (hhr : h<r)
    (hmax : ∀ Q : Finset V, Q⊆X → V56.Independent adj Q → Q.card≤h)
    (hcontact : ∀ x∈X\C, (C.filter (fun y=>adj x y)).card≤1)
    (hS : S⊆X\C) (hs : V56.Independent adj S) :
    S.card<h := by
  classical
  have hSX : S⊆X := fun x hx => (Finset.mem_sdiff.mp (hS hx)).1
  have hbound := hmax S hSX hs
  by_contra hn
  have hcard : S.card=h := by omega
  let A := S.biUnion (fun x => C.filter (fun y=>adj x y))
  have hA : A.card≤S.card := by
    calc
      A.card ≤ ∑ x∈S, (C.filter (fun y=>adj x y)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _x∈S, (1:Nat) :=
        V56.sumNatMono _ _ _ (fun x hx=>hcontact x (hS hx))
      _ = S.card := by simp
  have hex : ∃ y∈C, y∉A := by
    by_contra hno
    have hsub : C⊆A := by
      intro y hy
      by_contra hh
      exact hno ⟨y,hy,hh⟩
    have hh := Finset.card_le_card hsub
    omega
  obtain ⟨y,hy,hya⟩ := hex
  have hnot : y∉S := fun hyS => (Finset.mem_sdiff.mp (hS hyS)).2 hy
  have hcross : ∀ x∈S, ∀ z∈({y}:Finset V), ¬adj x z := by
    intro x hx z hz haz
    have he := Finset.mem_singleton.mp hz
    subst z
    exact hya (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hy,haz⟩⟩)
  have hu := V56.independent_union adj sym S {y} hs
    (V65.singletonIndependent adj y) hcross
  have hsub : S∪{y}⊆X := Finset.union_subset hSX
    (Finset.singleton_subset_iff.mpr (hC hy))
  have hd : Disjoint S ({y}:Finset V) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxy
    have he := Finset.mem_singleton.mp hxy
    subst x
    exact hnot hx
  have hh := hmax (S∪{y}) hsub hu
  rw [Finset.card_union_of_disjoint hd,Finset.card_singleton] at hh
  omega

/-- No double with a support in a full row can miss any vertex of the
    other private row. This is the shifted-product consequence, with
    the full-clique outside-contact cap handled separately. -/
theorem fullSupportMiss (r x y cross : Int)
    (hr : 4≤r) (hx : r-1≤x) (hy : 0≤y)
    (hjoin : x*y≤cross) (hcross : cross≤r) : y≤1 := by
  by_contra hn
  have hy2 : 2≤y := by omega
  have hm := mul_le_mul hx hy2 (by omega : 0≤(2:Int)) (by omega : 0≤x)
  nlinarith

/-- With both deficits bounded by k>=2, the shifted bound forces at
    least one of the two integer missing counts to be at most k. -/
theorem smallAssignedMiss (a b k x y : Int)
    (ha : 1≤a) (hb : 1≤b) (hak : a≤k) (hbk : b≤k) (hk : 2≤k)
    (hprod : (x-1)*(y-1)≤(a-1)*(b-1)+1) : x≤k ∨ y≤k := by
  by_contra hn
  have hx : k≤x-1 := by
    by_contra hh
    exact hn (Or.inl (by omega))
  have hy : k≤y-1 := by
    by_contra hh
    exact hn (Or.inr (by omega))
  have h1 := mul_le_mul hx hy (by omega : 0≤k) (by omega : 0≤x-1)
  have h2 := mul_le_mul (show a-1≤k-1 by omega) (show b-1≤k-1 by omega)
    (by omega : 0≤b-1) (by omega : 0≤k-1)
  nlinarith

/-- At the target cutoff, at most 25 missing private neighbors per
    double cannot overfill any row of deficit at most 25. -/
theorem smallRowNoOverfill (r b m : Int)
    (hr : 998≤r) (hb : 0≤b) (hb25 : b≤25)
    (hquota : r-1≤m)
    (hmiss : 2*m≤50*(b+1)+b*(b+1)) : False := by
  have h1 := mul_le_mul hb25 (show b+1≤26 by omega) (by omega : 0≤b+1)
    (by norm_num : (0:Int)≤25)
  nlinarith

/-- Summing owner counts against capacity contradicts the one surplus. -/
theorem capacityContradiction (S : Finset L) (b owned : L→Nat)
    (haccount : (∑ i∈S, b i)+1=∑ i∈S, owned i)
    (hcap : ∀ i∈S, owned i≤b i) : False := by
  have hh := V56.sumNatMono S owned b hcap
  omega

/-- If the original deficit sum is <=r-1 and a single deficit is >=26,
    at least 26 of the original r private rows are full. -/
theorem initialFullRows (S : Finset L) (b : L→Nat) (r : Nat) (i : L)
    (hi : i∈S) (hr : S.card=r) (hb : (∑ j∈S, b j)≤r-1)
    (hbig : 26≤b i) (hrpos : 1≤r) :
    26≤(S.filter (fun j=>b j=0)).card := by
  classical
  let P := S.filter (fun j=>b j≠0)
  have hip : i∈P := Finset.mem_filter.mpr ⟨hi,by omega⟩
  have hpos : ∀ j∈P.erase i, 1≤b j := by
    intro j hj
    have h := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    omega
  have hsum : (∑ j∈P, b j)≤∑ j∈S,b j := by
    have he : (∑ j∈P,b j)=∑ j∈S,(if b j≠0 then b j else 0) := by
      rw [←Finset.sum_filter]
    rw [he]
    apply V56.sumNatMono
    intro j _
    split <;> omega
  have hsplit : (∑ j∈P,b j)=b i+∑ j∈P.erase i,b j := by
    have he := Finset.insert_erase hip
    conv_lhs => rw [←he]
    rw [Finset.sum_insert (by simp)]
  have hone : (P.erase i).card≤∑ j∈P.erase i,b j := by
    calc
      (P.erase i).card = ∑ _j∈P.erase i,(1:Nat) := by simp
      _ ≤ _ := V56.sumNatMono _ _ _ hpos
  have hc := Finset.card_erase_of_mem hip
  have hpart : (S.filter (fun j=>b j=0)).card+P.card=S.card := by
    have hd : Disjoint (S.filter (fun j=>b j=0)) P := by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      exact (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hj).2
    have he : (S.filter (fun j=>b j=0))∪P=S := by
      ext j
      simp only [P,Finset.mem_union,Finset.mem_filter]
      by_cases hh : b j=0 <;> simp [hh]
    rw [←Finset.card_union_of_disjoint hd,he]
  omega

#print axioms fullCliqueDrop
#print axioms fullSupportMiss
#print axioms smallAssignedMiss
#print axioms smallRowNoOverfill
#print axioms capacityContradiction
#print axioms initialFullRows
end V71

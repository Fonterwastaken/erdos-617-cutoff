import MinimalRow
open Finset
open scoped BigOperators
namespace V76
set_option linter.unusedSectionVars false
variable {V L : Type} [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L]

/-- Pad a tight independent replacement with the untouched pivots.
    The untouched pivots can dominate only Z inside the anchor A.
    This is a union bound, not a sum over possibly repeated contacts. -/
theorem replacementBound (adj : V→V→Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄, adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V,V56.Independent adj S→S.card≤Fintype.card L)
    (A Z T : Finset V) (U : Finset L) (c : Nat)
    (ht : V56.Independent adj T) (hTA : Disjoint T A)
    (htc : T.card=U.card) (hs : ∀ x∈T,V56.supports adj p x⊆U)
    (hpA : ∀ j, j∉U→p j∉A)
    (hpZ : ∀ j, j∉U→∀ x∈A,adj (p j) x→x∈Z)
    (hcontact : ∀ x, x∉A→(A.filter (fun y=>adj x y)).card≤c) :
    A.card≤U.card*c+Z.card := by
  classical
  let P := ((Finset.univ : Finset L)\U).map p
  let N := T.biUnion (fun x=>A.filter (fun y=>adj x y))
  have hPi : V56.Independent adj P := by
    apply V56.independent_mono adj hp
    intro x hx
    obtain ⟨j,_,he⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,he⟩
  have hTP : Disjoint T P := by
    apply Finset.disjoint_left.mpr
    intro x hx hxP
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hxP
    exact (Finset.mem_sdiff.mp hj).2
      (hs x hx ((V56.mem_supports adj p x j).mpr (Or.inl he.symm)))
  have hcross : ∀ x∈T,∀ y∈P,¬adj x y := by
    intro x hx y hy ha
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hy
    subst y
    exact (Finset.mem_sdiff.mp hj).2
      (hs x hx ((V56.mem_supports adj p x j).mpr (Or.inr ha)))
  have hS := V56.independent_union adj sym T P ht hPi hcross
  have hSc : (T∪P).card=Fintype.card L := by
    have hc : P.card=Fintype.card L-U.card := by
      change ((Finset.univ\U).map p).card=_
      rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ]
    have hu : U.card≤Fintype.card L := by
      simpa using Finset.card_le_card (Finset.subset_univ U)
    rw [Finset.card_union_of_disjoint hTP,htc,hc]
    omega
  have hsub : A⊆N∪Z := by
    intro y hy
    by_contra hn
    have hyN : y∉N := fun h=>hn (Finset.mem_union.mpr (Or.inl h))
    have hyZ : y∉Z := fun h=>hn (Finset.mem_union.mpr (Or.inr h))
    have hnot : y∉T∪P := by
      intro h
      rcases Finset.mem_union.mp h with ht'|hp'
      · exact (Finset.disjoint_left.mp hTA) ht' hy
      · obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hp'
        subst y
        exact hpA j (Finset.mem_sdiff.mp hj).2 hy
    have hSx : ∀ x∈T∪P,∀ z∈({y}:Finset V),¬adj x z := by
      intro x hx z hz ha
      have he := Finset.mem_singleton.mp hz
      subst z
      rcases Finset.mem_union.mp hx with hxT|hxP
      · exact hyN (Finset.mem_biUnion.mpr ⟨x,hxT,Finset.mem_filter.mpr ⟨hy,ha⟩⟩)
      · obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hxP
        subst x
        exact hyZ (hpZ j (Finset.mem_sdiff.mp hj).2 y hy ha)
    have hSi := V56.independent_union adj sym (T∪P) {y} hS
      (V65.singletonIndependent adj y) hSx
    have hd : Disjoint (T∪P) ({y}:Finset V) := by
      apply Finset.disjoint_left.mpr
      intro x hx hxy
      have he := Finset.mem_singleton.mp hxy
      subst x
      exact hnot hx
    have hh := hmax ((T∪P)∪{y}) hSi
    rw [Finset.card_union_of_disjoint hd,Finset.card_singleton,hSc] at hh
    omega
  have hN : N.card≤T.card*c := by
    calc
      N.card ≤ ∑ x∈T,(A.filter (fun y=>adj x y)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x∈T,c := V56.sumNatMono _ _ _ (fun x hx=>
        hcontact x (fun ha=>(Finset.disjoint_left.mp hTA) hx ha))
      _ = T.card*c := by simp
  have hA := (Finset.card_le_card hsub).trans (Finset.card_union_le N Z)
  rw [htc] at hN
  omega

/-- An anchor consists of the private clique of i plus nonpivot extras.
    Untouched pivots have no contacts to the private clique. -/
theorem privateAnchorBound (adj : V→V→Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V,V56.Independent adj S→S.card≤Fintype.card L)
    (i : L) (Z T : Finset V) (U : Finset L) (c : Nat)
    (hi : i∈U) (hZ : ∀ j,p j∉Z)
    (ht : V56.Independent adj T)
    (hd : Disjoint T (V65.privateVertices adj p i∪Z))
    (htc : T.card=U.card) (hs : ∀ x∈T,V56.supports adj p x⊆U)
    (hcontact : ∀ x,x∉V65.privateVertices adj p i∪Z →
      ((V65.privateVertices adj p i∪Z).filter (fun y=>adj x y)).card≤c) :
    (V65.privateVertices adj p i∪Z).card≤U.card*c+Z.card := by
  classical
  apply replacementBound adj sym p hp hmax (V65.privateVertices adj p i∪Z) Z T U c
    ht hd htc hs
  · intro j hj h
    rcases Finset.mem_union.mp h with hprivate|hz
    · have hself := (V56.mem_supports adj p (p j) j).mpr (Or.inl rfl)
      rw [(V65.mem_private adj p i (p j)).mp hprivate] at hself
      have he := Finset.mem_singleton.mp hself
      subst j
      exact hj hi
    · exact hZ j hz
  · intro j hj x hx h
    rcases Finset.mem_union.mp hx with hprivate|hz
    · have hsup := (V56.mem_supports adj p x j).mpr (Or.inr (sym h))
      rw [(V65.mem_private adj p i x).mp hprivate] at hsup
      have he := Finset.mem_singleton.mp hsup
      subst j
      exact False.elim (hj hi)
    · exact hz
  · exact hcontact

/-- The two-label replacement is impossible if an almost-clique anchor
    is too large to be dominated by two replacement vertices and its
    extra vertices. Therefore every available double is complete to
    its alternate private row. -/
theorem otherDoubleComplete (adj : V→V→Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V,V56.Independent adj S→S.card≤Fintype.card L)
    (i j : L) (hij : i≠j) (Z : Finset V) (v : V) (c : Nat)
    (hZ : ∀ k,p k∉Z)
    (hv : V56.supports adj p v=({i,j}:Finset L))
    (hvZ : v∉Z)
    (hZj : Disjoint Z (V65.privateVertices adj p j))
    (hbig : 2*c+Z.card<(V65.privateVertices adj p i∪Z).card)
    (hcontact : ∀ x,x∉V65.privateVertices adj p i∪Z →
      ((V65.privateVertices adj p i∪Z).filter (fun y=>adj x y)).card≤c) :
    ∀ y∈V65.privateVertices adj p j,adj v y := by
  classical
  intro y hy
  by_contra hn
  have hsy := (V65.mem_private adj p j y).mp hy
  have hv2 : (V56.supports adj p v).card=2 := by rw [hv];simp [hij]
  have hvy : v≠y := by
    intro he
    have hh := congrArg Finset.card hsy
    rw [←he,hv2,Finset.card_singleton] at hh
    omega
  have hvi : v∉V65.privateVertices adj p i := by
    intro he
    have hh := congrArg Finset.card ((V65.mem_private adj p i v).mp he)
    rw [hv2,Finset.card_singleton] at hh
    omega
  have hyi : y∉V65.privateVertices adj p i := by
    intro he
    have hh := ((V65.mem_private adj p i y).mp he).symm.trans hsy
    exact hij (by simpa using hh)
  have hyZ : y∉Z := fun hz=>(Finset.disjoint_left.mp hZj) hz hy
  have hd : Disjoint ({v,y}:Finset V) (V65.privateVertices adj p i∪Z) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxa
    rcases Finset.mem_insert.mp hx with e|hx
    · subst x
      rcases Finset.mem_union.mp hxa with hh|hh
      · exact hvi hh
      · exact hvZ hh
    · have e := Finset.mem_singleton.mp hx
      subst x
      rcases Finset.mem_union.mp hxa with hh|hh
      · exact hyi hh
      · exact hyZ hh
  have htc : ({v,y}:Finset V).card=({i,j}:Finset L).card := by simp [hvy,hij]
  have hs : ∀ x∈({v,y}:Finset V),V56.supports adj p x⊆({i,j}:Finset L) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with e|hx
    · subst x;rw [hv]
    · have e := Finset.mem_singleton.mp hx
      subst x
      rw [hsy]
      simp
  have hh := privateAnchorBound adj sym p hp hmax i Z {v,y} {i,j} c
    (by simp) hZ (V65.pairIndependent adj sym v y hn) hd htc hs hcontact
  have hc : ({i,j}:Finset L).card=2 := by simp [hij]
  rw [hc] at hh
  omega

/-- The shifted product gives a cheap endpoint on a double with two
    deficit-one supports. -/
theorem cheapEndpoint (x y : Int) (_hx : 1≤x) (_hy : 1≤y)
    (hp : (x-1)*(y-1)≤1) : x≤2 ∨ y≤2 := by
  by_contra hn
  have h1 : 2≤x-1 := by
    by_contra h
    exact hn (Or.inl (by omega))
  have h2 : 2≤y-1 := by
    by_contra h
    exact hn (Or.inr (by omega))
  have h := mul_le_mul h1 h2 (by omega : 0≤(2:Int)) (by omega : 0≤x-1)
  omega

/-- Every run of low labels has length at most three. A finite list
    with this run condition has at most 4*k+3 elements, where k is
    the number of high labels. The initial counter is explicit. -/
def runsOK : Nat → List Bool → Bool
  | _, [] => true
  | _, false::xs => runsOK 0 xs
  | n, true::xs => (n<3) && runsOK (n+1) xs

def highCount : List Bool → Nat
  | [] => 0
  | false::xs => highCount xs+1
  | true::xs => highCount xs

theorem runBound (xs : List Bool) (n : Nat)
    (hn : n≤3) (hok : runsOK n xs=true) :
    xs.length+n≤4*highCount xs+3 := by
  induction xs generalizing n with
  | nil => simpa [highCount] using hn
  | cons x xs ih =>
    cases x with
    | false =>
      have h := ih 0 (by omega) (by simpa [runsOK] using hok)
      simp only [List.length_cons,highCount]
      omega
    | true =>
      simp only [runsOK,Bool.and_eq_true,decide_eq_true_eq] at hok
      have h := ih (n+1) (by omega) hok.2
      simp only [List.length_cons,highCount]
      omega

/-- Scalar terminal for the sparse-nonunit family. Path extraction
    and the star-forest condition provide the bound on u. -/
theorem nonunitBound (r k u c : Nat)
    (hc : c≤3) (hu : u≤4*k+3) (hr : r≤u*c+1) :
    r≤12*k+10 := by
  have h1 := Nat.mul_le_mul_right c hu
  have h2 := Nat.mul_le_mul_left (4*k+3) hc
  omega

theorem profile998Excluded (D l k : Nat)
    (hD : D≤998) (hl : 527≤l) (hk : k≤4)
    (hinc : D≥2*l ∨ 998≤12*k+10) : False := by omega


/-- Hall assigns every member of an independent maximum set to a
    different actual support. Equal cardinality makes this assignment
    onto. We obtain the inverse direction, labels to vertices. -/
theorem representatives (adj : V→V→Prop)
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V,V56.Independent adj S→S.card≤Fintype.card L)
    (T : Finset V) (ht : V56.Independent adj T)
    (hc : T.card=Fintype.card L) :
    ∃ f : L→V, Function.Injective f ∧
      (∀ i,f i∈T) ∧ (∀ i,i∈V56.supports adj p (f i)) := by
  classical
  let e : (↥T) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let q : (↥T)→Finset L := fun x=>V56.supports adj p x.val
  have hh : ∀ A : Finset (↥T), A.card≤(A.biUnion q).card := by
    intro A
    have hsub : A.map e⊆T := by
      intro x hx
      obtain ⟨y,_,he⟩ := Finset.mem_map.mp hx
      rw [←he]
      exact y.property
    have hi := V56.independent_mono adj ht hsub
    have hsup : ∀ x∈A.map e,V56.supports adj p x⊆A.biUnion q := by
      intro x hx j hj
      obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
      subst x
      exact Finset.mem_biUnion.mpr ⟨y,hy,hj⟩
    have hb := V65.supportBound adj sym p hp hmax (A.map e) (A.biUnion q) hi hsup
    rwa [Finset.card_map] at hb
  obtain ⟨g,hg,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' q).mp hh
  have hcard : Fintype.card (↥T)=Fintype.card L := by
    rw [Fintype.card_coe,hc]
  have hsurj : Function.Surjective g := by
    by_contra hn
    have hh := Fintype.card_lt_of_injective_not_surjective g hg hn
    omega
  let equiv : (↥T) ≃ L := Equiv.ofBijective g ⟨hg,hsurj⟩
  refine ⟨fun i=>(equiv.symm i).val,Subtype.val_injective.comp equiv.symm.injective,?_,?_⟩
  · intro i
    exact (equiv.symm i).property
  · intro i
    have h := hmem (equiv.symm i)
    have he : g (equiv.symm i)=i := equiv.apply_symm_apply i
    rw [he] at h
    exact h

/-- Count a union of isolated unit labels, isolated unit edges and
    nontrivial stars. The external incident edges are distinct because
    their other endpoint is not a unit label. -/
theorem starIncidenceBound (D l z p d c : Nat)
    (hl : l=z+2*p+d+c) (hd : 2*c≤d)
    (hD : 2*z+3*p+2*d≤D) : 4*l≤3*D := by omega

theorem globalRankBound (r h l k B D : Nat)
    (hh : h=l+k) (hb : l+2*k≤B) (hd : D=B+1) (hr : D≤r)
    (hl : 4*l≤3*D) : 8*h+4≤7*r := by omega

theorem sparseNonunitExclusion (r D l k : Nat)
    (hD : D≤r) (hl : r<2*l) (hk : 12*k+10<r)
    (hinc : D≥2*l ∨ r≤12*k+10) : False := by omega

theorem sparseMiss998 (m : Nat) (h : 998≤9*(m+1)+1) : 110≤m := by omega

#print axioms representatives
#print axioms starIncidenceBound
#print axioms globalRankBound
#print axioms sparseNonunitExclusion
#print axioms sparseMiss998
#print axioms replacementBound
#print axioms privateAnchorBound
#print axioms otherDoubleComplete
#print axioms cheapEndpoint
#print axioms runBound
#print axioms nonunitBound
#print axioms profile998Excluded
end V76

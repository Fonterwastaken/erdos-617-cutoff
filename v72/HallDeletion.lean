import CoreReduction
open Finset
namespace V72
set_option linter.unusedSectionVars false
variable {L V : Type} [DecidableEq L] [DecidableEq V]

/-- At most one blocked candidate per selected vertex leaves a representative. -/
theorem avoidOne (adj : V → V → Prop) [DecidableRel adj] (S C : Finset V)
    (hsize : S.card<C.card)
    (hcontact : ∀ x∈S, (C.filter (fun y=>adj x y)).card≤1) :
    ∃ y∈C, ∀ x∈S, ¬adj x y := by
  classical
  let A := S.biUnion (fun x => C.filter (fun y=>adj x y))
  have hA : A.card≤S.card := by
    calc
      A.card ≤ ∑ x∈S, (C.filter (fun y=>adj x y)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x∈S, (1:Nat) := V56.sumNatMono _ _ _ hcontact
      _ = S.card := by simp
  by_contra hn
  have hsub : C⊆A := by
    intro y hy
    by_contra hya
    apply hn
    refine ⟨y,hy,?_⟩
    intro x hx hxy
    exact hya (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hy,hxy⟩⟩)
  have hc := Finset.card_le_card hsub
  omega

/-- Greedy representatives in disjoint full rows. Each vertex outside a row
    forbids at most one candidate in that row. -/
theorem greedyRows (adj : V → V → Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x)
    (C : L→Finset V) (T : Finset V) (J : Finset L) (r : Nat)
    (hsize : T.card+J.card≤r)
    (hrow : ∀ i∈J, (C i).card=r)
    (hdis : ∀ i∈J, Disjoint T (C i))
    (hpair : ∀ i∈J, ∀ j∈J, i≠j → Disjoint (C i) (C j))
    (hcontact : ∀ i∈J, ∀ x, x∉C i → ((C i).filter (fun y=>adj x y)).card≤1) :
    ∃ R : Finset V, R.card=J.card ∧ Disjoint T R ∧
      V56.Independent adj R ∧ (∀ x∈T, ∀ y∈R, ¬adj x y) ∧
      (∀ y∈R, ∃ i∈J, y∈C i) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp [V56.Independent],by simp,by simp⟩
  | @insert i J hi ih =>
    have hJ : J⊆insert i J := Finset.subset_insert _ _
    have hcard : (insert i J).card=J.card+1 := Finset.card_insert_of_notMem hi
    obtain ⟨R,hR,hd,hind,htr,hmem⟩ := ih (by omega)
      (fun j hj=>hrow j (hJ hj)) (fun j hj=>hdis j (hJ hj))
      (fun j hj k hk hn=>hpair j (hJ hj) k (hJ hk) hn)
      (fun j hj=>hcontact j (hJ hj))
    have hi' : i∈insert i J := Finset.mem_insert_self _ _
    have hRC : Disjoint R (C i) := by
      apply Finset.disjoint_left.mpr
      intro y hy hyi
      obtain ⟨j,hj,hyj⟩ := hmem y hy
      have hji : j≠i := by intro e; subst j; exact hi hj
      exact (Finset.disjoint_left.mp (hpair j (hJ hj) i hi' hji)) hyj hyi
    have hu : Disjoint (T∪R) (C i) := by
      apply Finset.disjoint_left.mpr
      intro y hy hc
      rcases Finset.mem_union.mp hy with ht|hr
      · exact (Finset.disjoint_left.mp (hdis i hi')) ht hc
      · exact (Finset.disjoint_left.mp hRC) hr hc
    have hsz : (T∪R).card<(C i).card := by
      rw [Finset.card_union_of_disjoint hd,hR,hrow i hi']
      omega
    obtain ⟨y,hy,havoid⟩ := avoidOne adj (T∪R) (C i) hsz
      (fun x hx=>hcontact i hi' x (fun hc=>(Finset.disjoint_left.mp hu) hx hc))
    have hyn : y∉R := fun hyr=>(Finset.disjoint_left.mp hRC) hyr hy
    have hyt : y∉T := fun hyt=>(Finset.disjoint_left.mp (hdis i hi')) hyt hy
    refine ⟨insert y R,by rw [Finset.card_insert_of_notMem hyn,hR,hcard],?_,?_,?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro z hz hzr
      rcases Finset.mem_insert.mp hzr with e|hr
      · subst z; exact hyt hz
      · exact (Finset.disjoint_left.mp hd) hz hr
    · intro a ha b hb hn
      rcases Finset.mem_insert.mp ha with ea|ha <;> rcases Finset.mem_insert.mp hb with eb|hb
      · subst a; subst b; exact False.elim (hn rfl)
      · subst a; exact fun h => havoid b (Finset.mem_union.mpr (Or.inr hb)) (sym h)
      · subst b; exact havoid a (Finset.mem_union.mpr (Or.inr ha))
      · exact hind a ha b hb hn
    · intro x hx z hz
      rcases Finset.mem_insert.mp hz with e|hz
      · subst z; exact havoid x (Finset.mem_union.mpr (Or.inl hx))
      · exact htr x hx z hz
    · intro z hz
      rcases Finset.mem_insert.mp hz with e|hz
      · subst z; exact ⟨i,hi',hy⟩
      · obtain ⟨j,hj,hzj⟩ := hmem z hz
        exact ⟨j,hJ hj,hzj⟩

/-- Abstract first-deletion theorem. The extension hypothesis is exactly
    what greedyRows and the original pivot exchange provide. -/
theorem hallRankDrop (q f : V→Finset L) (S : Finset V) (A F : Finset L) (r : Nat)
    (hr : A.card+F.card=r) (hF : 3≤F.card)
    (hq : ∀ x∈S, q x⊆A)
    (hf : ∀ x∈S, f x⊆F)
    (htwo : ∀ x∈S, 1≤(q x).card ∧ (q x).card+(f x).card≤2)
    (hext : ∀ T : Finset V, T⊆S → T.card+(T.biUnion f).card≤r →
      ¬V56.Deficient q T) :
    S.card≤A.card := by
  classical
  by_contra hn
  have hle : A.card+1≤S.card := by omega
  obtain ⟨W,hWS,hW⟩ := Finset.exists_subset_card_eq hle
  have hu : W.biUnion q⊆A := by
    intro i hi
    obtain ⟨x,hx,hix⟩ := Finset.mem_biUnion.mp hi
    exact hq x (hWS hx) hix
  have hd : V56.Deficient q W := by
    unfold V56.Deficient
    have hh := Finset.card_le_card hu
    omega
  have hfu (T : Finset V) (hTS : T⊆S) : T.biUnion f⊆F := by
    intro i hi
    obtain ⟨x,hx,hix⟩ := Finset.mem_biUnion.mp hi
    exact hf x (hTS hx) hix
  have hm : V56.MinimalDeficient q W := by
    refine ⟨hd,?_⟩
    intro T ht
    have htc := Finset.card_lt_card ht
    have hfc := Finset.card_le_card (hfu T (ht.le.trans hWS))
    exact hext T (ht.le.trans hWS) (by omega)
  have hall := V56.atMostTwoLight q f W hm (fun x hx=>htwo x (hWS hx))
  exact hext W hWS (by omega) hd

variable [Fintype L] [Fintype V]

/-- Actual graph first deletion: all selected full rows are avoided by
    the surviving set, and every surviving vertex keeps a support. -/
theorem firstDeletion (adj : V → V → Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (F : Finset L) (S : Finset V)
    (hF : 3≤F.card) (hs : V56.Independent adj S)
    (hrow : ∀ i∈F, (V65.privateVertices adj p i).card=Fintype.card L)
    (hcontact : ∀ i∈F, ∀ x, x∉V65.privateVertices adj p i →
       ((V65.privateVertices adj p i).filter (fun y=>adj x y)).card≤1)
    (havoid : ∀ i∈F, Disjoint S (V65.privateVertices adj p i))
    (hkeep : ∀ x∈S, 1≤(V56.supports adj p x\F).card)
    (htwo : ∀ x∈S, (V56.supports adj p x).card≤2) :
    S.card≤(Finset.univ\F).card := by
  classical
  let A := (Finset.univ : Finset L)\F
  let q := fun x=>V56.supports adj p x\F
  let f := fun x=>V56.supports adj p x∩F
  have hA : A.card+F.card=Fintype.card L := by
    dsimp [A]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F),Finset.card_univ]
    have hc := Finset.card_le_card (Finset.subset_univ F)
    simp only [Finset.card_univ] at hc
    omega
  apply hallRankDrop q f S A F (Fintype.card L) hA hF
  · intro x _ i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
  · intro x _ i hi
    exact (Finset.mem_inter.mp hi).2
  · intro x hx
    refine ⟨hkeep x hx,?_⟩
    have hd : Disjoint (q x) (f x) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2
    have he : q x∪f x=V56.supports adj p x := by
      ext i
      simp only [q,f,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
      by_cases hi : i∈F <;> simp [hi]
    rw [←Finset.card_union_of_disjoint hd,he]
    exact htwo x hx
  · intro T hTS hsize hdef
    let J := T.biUnion f
    let I := T.biUnion q
    have hJF : J⊆F := by
      intro i hi
      obtain ⟨x,hx,hix⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_inter.mp hix).2
    have hpair : ∀ i∈J, ∀ j∈J, i≠j →
        Disjoint (V65.privateVertices adj p i) (V65.privateVertices adj p j) := by
      intro i _ j _ hn
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have he := ((V65.mem_private adj p i x).mp hx).symm.trans ((V65.mem_private adj p j x).mp hy)
      exact hn (by simpa using he)
    obtain ⟨R,hR,hd,hi,htr,hmem⟩ := greedyRows adj sym (V65.privateVertices adj p) T J
      (Fintype.card L) hsize (fun i hi=>hrow i (hJF hi))
      (fun i hi=> Finset.disjoint_left.mpr (fun x hx hy=>
        (Finset.disjoint_left.mp (havoid i (hJF hi))) (hTS hx) hy))
      hpair (fun i hi=>hcontact i (hJF hi))
    have hT : ∀ x∈T, V56.supports adj p x⊆I∪J := by
      intro x hx i hi
      by_cases hf' : i∈F
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨x,hx,Finset.mem_inter.mpr ⟨hi,hf'⟩⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
          ⟨x,hx,Finset.mem_sdiff.mpr ⟨hi,hf'⟩⟩))
    have hRS : ∀ x∈R, V56.supports adj p x⊆I∪J := by
      intro x hx i hi
      obtain ⟨j,hj,hxj⟩ := hmem x hx
      rw [(V65.mem_private adj p j x).mp hxj] at hi
      have he := Finset.mem_singleton.mp hi
      subst i
      exact Finset.mem_union.mpr (Or.inr hj)
    have hc := V65.noExtension adj sym p hp hmax T R (I∪J) (V56.independent_mono adj hs hTS)
      hi hd htr hT hRS
    have hU := Finset.card_union_le I J
    change I.card<T.card at hdef
    omega


/-- A double supported on a full row is complete to the other private row.
    The proof selects actual non-neighbours and uses pivot exchange. -/
theorem fullAbsorption (adj : V → V → Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (i j : L) (hij : i≠j) (v : V)
    (hv : V56.supports adj p v=({i,j}:Finset L))
    (hrow : 2<(V65.privateVertices adj p i).card)
    (hcontact : ∀ x, x∉V65.privateVertices adj p i →
       ((V65.privateVertices adj p i).filter (fun y=>adj x y)).card≤1) :
    ∀ y∈V65.privateVertices adj p j, adj v y := by
  classical
  intro y hy
  by_contra hn
  have hcard : ({i,j}:Finset L).card=2 := by simp [hij]
  have hv2 : (V56.supports adj p v).card=2 := by rw [hv,hcard]
  have hyS := (V65.mem_private adj p j y).mp hy
  have hvn : v∉V65.privateVertices adj p i := by
    intro h
    have hc := congrArg Finset.card ((V65.mem_private adj p i v).mp h)
    rw [hv2,Finset.card_singleton] at hc
    omega
  have hyn : y∉V65.privateVertices adj p i := by
    intro h
    have he := ((V65.mem_private adj p i y).mp h).symm.trans hyS
    exact hij (by simpa using he)
  have hvy : v≠y := by
    intro e
    have hc := congrArg Finset.card hyS
    rw [←e,hv2,Finset.card_singleton] at hc
    omega
  have hs : ({v,y}:Finset V).card<(V65.privateVertices adj p i).card := by
    have hc : ({v,y}:Finset V).card=2 := by simp [hvy]
    omega
  obtain ⟨x,hx,havoid⟩ := avoidOne adj {v,y} (V65.privateVertices adj p i) hs
    (fun z hz=>by
      rcases Finset.mem_insert.mp hz with e|hz
      · subst z; exact hcontact v hvn
      · have e := Finset.mem_singleton.mp hz
        subst z; exact hcontact y hyn)
  have hxv : x≠v := by intro e; subst x; exact hvn hx
  have hmissx : x∈V65.missed adj p {v} i := by
    apply (V65.mem_missed adj p {v} i x).mpr
    refine ⟨(V65.mem_private adj p i x).mp hx,by simpa using hxv,?_⟩
    intro z hz
    have e := Finset.mem_singleton.mp hz
    subst z
    exact havoid v (by simp)
  have hmissy : y∈V65.missed adj p {v} j := by
    apply (V65.mem_missed adj p {v} j y).mpr
    refine ⟨hyS,by simpa using Ne.symm hvy,?_⟩
    intro z hz
    have e := Finset.mem_singleton.mp hz
    subst z
    exact hn
  have hsup : ∀ z∈({v}:Finset V), V56.supports adj p z⊆({i,j}:Finset L) := by
    intro z hz
    have e := Finset.mem_singleton.mp hz
    subst z
    rw [hv]
  have hjoin := V65.twoListsJoined adj sym p hp hmax {v} {i,j} i j (by simp) (by simp)
    hij (V65.singletonIndependent adj v) hsup (by simp [hij]) x hmissx y hmissy
  exact havoid y (by simp) (sym hjoin)

/-- Two full rows cannot share a double. -/
theorem noDoubleFull (adj : V → V → Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (i j : L) (hij : i≠j) (v : V)
    (hv : V56.supports adj p v=({i,j}:Finset L))
    (hrowi : 2<(V65.privateVertices adj p i).card)
    (hrowj : 1<(V65.privateVertices adj p j).card)
    (hci : ∀ x, x∉V65.privateVertices adj p i →
       ((V65.privateVertices adj p i).filter (fun y=>adj x y)).card≤1)
    (hcj : ∀ x, x∉V65.privateVertices adj p j →
       ((V65.privateVertices adj p j).filter (fun y=>adj x y)).card≤1) : False := by
  classical
  have hvn : v∉V65.privateVertices adj p j := by
    intro h
    have hc := congrArg Finset.card ((V65.mem_private adj p j v).mp h)
    rw [hv,Finset.card_singleton] at hc
    simp [hij] at hc
  obtain ⟨y,hy,hmiss⟩ := avoidOne adj {v} (V65.privateVertices adj p j)
    (by simpa using hrowj) (fun x hx=>by
      have e := Finset.mem_singleton.mp hx
      subst x
      exact hcj v hvn)
  exact hmiss v (by simp) (fullAbsorption adj sym p hp hmax i j hij v hv hrowi hci y hy)


/-- First deletion without a separately assumed surviving-support premise:
    a lost singleton was itself deleted, and a lost double is impossible. -/
theorem firstDeletionNoLost (adj : V → V → Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (F : Finset L) (S : Finset V)
    (hF : 3≤F.card) (hs : V56.Independent adj S)
    (hrow : ∀ i∈F, (V65.privateVertices adj p i).card=Fintype.card L)
    (hcontact : ∀ i∈F, ∀ x, x∉V65.privateVertices adj p i →
       ((V65.privateVertices adj p i).filter (fun y=>adj x y)).card≤1)
    (havoid : ∀ i∈F, Disjoint S (V65.privateVertices adj p i))
    (htwo : ∀ x∈S, (V56.supports adj p x).card≤2) :
    S.card≤(Finset.univ\F).card := by
  classical
  have hfsize : F.card≤Fintype.card L := by
    simpa using Finset.card_le_card (Finset.subset_univ F)
  apply firstDeletion adj sym p hp hmax F S hF hs hrow hcontact havoid _ htwo
  intro x hx
  by_contra hn
  let U := V56.supports adj p x
  have hsub : U⊆F := by
    intro i hi
    by_contra hif
    have hc : 0<(U\F).card := Finset.card_pos.mpr
      ⟨i,Finset.mem_sdiff.mpr ⟨hi,hif⟩⟩
    exact hn hc
  have hpos : 1≤U.card := by
    have h := V65.supportBound adj sym p hp hmax {x} U
      (V65.singletonIndependent adj x) (by
        intro z hz
        have e := Finset.mem_singleton.mp hz
        subst z
        exact Finset.Subset.rfl)
    simpa using h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  have hiF := hsub hi
  by_cases hone : U.card=1
  · have he : U=({i}:Finset L) := by
      ext j
      constructor
      · intro hj
        exact Finset.mem_singleton.mpr (Finset.card_le_one.mp (by omega : U.card≤1) j hj i hi)
      · intro hj
        have e := Finset.mem_singleton.mp hj
        subst j
        exact hi
    have hxi : x∈V65.privateVertices adj p i := (V65.mem_private adj p i x).mpr he
    exact (Finset.disjoint_left.mp (havoid i hiF)) hx hxi
  · have hupper : U.card≤2 := htwo x hx
    have h2 : U.card=2 := by omega
    have hEr : (U.erase i).card=1 := by rw [Finset.card_erase_of_mem hi,h2]
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0<(U.erase i).card)
    have hji := (Finset.mem_erase.mp hj).1
    have hjU := (Finset.mem_erase.mp hj).2
    have hjF := hsub hjU
    have hij := Ne.symm hji
    have he : U=({i,j}:Finset L) := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        rcases Finset.mem_insert.mp hk with e|hk
        · subst k; exact hi
        · have e := Finset.mem_singleton.mp hk
          subst k; exact hjU
      · rw [h2]
        simp [hij]
    exact noDoubleFull adj sym p hp hmax i j hij x he
      (by rw [hrow i hiF]; omega) (by rw [hrow j hjF]; omega)
      (hcontact i hiF) (hcontact j hjF)

#print axioms firstDeletionNoLost
#print axioms fullAbsorption
#print axioms noDoubleFull
#print axioms avoidOne
#print axioms greedyRows
#print axioms hallRankDrop
#print axioms firstDeletion
end V72

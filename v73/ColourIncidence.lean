import HallDeletion
open Finset
open scoped BigOperators
namespace V73
set_option linter.unusedSectionVars false
variable {V K : Type} [DecidableEq V] [DecidableEq K]

/-- Every r+1 set sees every colour. A clique of colour j with r-1
    vertices forces the colour of an outside pair missing k on both stars. -/
theorem absentPairForced (paint : V→V→K) (r : Nat) (C : Finset V)
    (j k : K) (x y : V)
    (sym : ∀ a b, paint a b=paint b a)
    (hcap : ∀ S : Finset V, S.card=r+1 → ∀ l : K,
      ∃ a∈S, ∃ b∈S, a≠b ∧ paint a b=l)
    (hC : C.card+1=r) (hmono : ∀ a∈C, ∀ b∈C, a≠b → paint a b=j)
    (hk : k≠j) (hx : x∉C) (hy : y∉C) (hxy : x≠y)
    (hxk : ∀ z∈C, paint x z≠k) (hyk : ∀ z∈C, paint y z≠k) :
    paint x y=k := by
  classical
  have hn : x∉insert y C := by simp [hx,hxy]
  have hsize : (insert x (insert y C)).card=r+1 := by
    rw [Finset.card_insert_of_notMem hn,Finset.card_insert_of_notMem hy]
    omega
  obtain ⟨a,ha,b,hb,hab,he⟩ := hcap (insert x (insert y C)) hsize k
  rcases Finset.mem_insert.mp ha with ea|ha <;>
    rcases Finset.mem_insert.mp hb with eb|hb
  · subst a; subst b; exact False.elim (hab rfl)
  · subst a
    rcases Finset.mem_insert.mp hb with e|hb
    · subst b; exact he
    · exact False.elim (hxk b hb he)
  · subst b
    rcases Finset.mem_insert.mp ha with e|ha
    · subst a; exact (sym x y).trans he
    · exact False.elim (hxk a ha ((sym x a).trans he))
  · rcases Finset.mem_insert.mp ha with ea|ha <;>
      rcases Finset.mem_insert.mp hb with eb|hb
    · subst a; subst b; exact False.elim (hab rfl)
    · subst a; exact False.elim (hyk b hb he)
    · subst b; exact False.elim (hyk a ha ((sym y a).trans he))
    · exact False.elim (hk (he.symm.trans (hmono a ha b hb hab)))

/-- The ordered pairs of outsiders sharing missing colour k. -/
noncomputable def colourPairs (W : Finset V) (q : V→Finset K) (k : K) : Finset (V×V) := by
  classical
  exact ((W.filter (fun x=>k∈q x)) ×ˢ (W.filter (fun x=>k∈q x))).filter
    (fun z=>z.1≠z.2)

theorem colourPairs_card (W : Finset V) (q : V→Finset K) (k : K) :
    (colourPairs W q k).card+(W.filter (fun x=>k∈q x)).card =
      (W.filter (fun x=>k∈q x)).card*(W.filter (fun x=>k∈q x)).card := by
  classical
  let U := W.filter (fun x=>k∈q x)
  let D := U.image (fun x=>(x,x))
  have hd : D⊆U×ˢU := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨hx,hx⟩
  have he : colourPairs W q k=(U×ˢU)\D := by
    ext z
    simp only [colourPairs,Finset.mem_filter,Finset.mem_sdiff]
    change (z∈U×ˢU ∧ z.1≠z.2) ↔ (z∈U×ˢU ∧ z∉D)
    constructor
    · rintro ⟨hz,hn⟩
      refine ⟨hz,?_⟩
      intro h
      obtain ⟨x,_,e⟩ := Finset.mem_image.mp h
      exact hn (by rw [←e])
    · rintro ⟨hz,hn⟩
      refine ⟨hz,?_⟩
      intro e
      exact hn (Finset.mem_image.mpr ⟨z.1,(Finset.mem_product.mp hz).1,Prod.ext rfl e⟩)
  have hc : D.card=U.card := by
    apply Finset.card_image_of_injective
    intro x y e
    exact congrArg Prod.fst e
  change (colourPairs W q k).card+U.card=U.card*U.card
  rw [he,Finset.card_sdiff_of_subset hd,Finset.card_product,hc]
  by_cases hz : U.card=0
  · simp [hz]
  · have hh := Nat.mul_le_mul_left U.card (show 1≤U.card by omega)
    simp only [Nat.mul_one] at hh
    omega

/-- Pairwise disjoint finite families fit in their common container. -/
theorem disjointBudget {A B : Type} [DecidableEq A] [DecidableEq B]
    (I : Finset A) (f : A→Finset B) (E : Finset B)
    (hsub : ∀ i∈I, f i⊆E)
    (hdis : ∀ i∈I, ∀ j∈I, i≠j → Disjoint (f i) (f j)) :
    (∑ i∈I, (f i).card)≤E.card := by
  classical
  have he : (I.biUnion f).card=∑ i∈I, (f i).card := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      have hI : I⊆insert i I := Finset.subset_insert _ _
      have hi' : i∈insert i I := Finset.mem_insert_self _ _
      have hd : Disjoint (f i) (I.biUnion f) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        obtain ⟨j,hj,hzj⟩ := Finset.mem_biUnion.mp hz'
        have hn : i≠j := by intro e; subst j; exact hi hj
        exact (Finset.disjoint_left.mp (hdis i hi' j (hI hj) hn)) hz hzj
      rw [Finset.biUnion_insert,Finset.card_union_of_disjoint hd,Finset.sum_insert hi,
        ih (fun j hj=>hsub j (hI hj)) (fun j hj k hk hn=>hdis j (hI hj) k (hI hk) hn)]
  rw [←he]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨i,hi,hzi⟩ := Finset.mem_biUnion.mp hz
  exact hsub i hi hzi

/-- Exact incidence budget. If an outside pair sharing a missing colour
    must have that colour, each ordered pair is counted at most once. -/
theorem momentBudget (paint : V→V→K) (W : Finset V) (J : Finset K)
    (q : V→Finset K) (own : K)
    (hforeign : ∀ k∈J, k≠own)
    (hforce : ∀ k∈J, ∀ x∈W, ∀ y∈W, x≠y → k∈q x → k∈q y → paint x y=k) :
    (∑ k∈J, (colourPairs W q k).card) ≤
      ((W×ˢW).filter (fun z=>z.1≠z.2 ∧ paint z.1 z.2≠own)).card := by
  classical
  apply disjointBudget
  · intro k hk z hz
    simp only [colourPairs,Finset.mem_filter,Finset.mem_product] at hz
    have hc := hforce k hk z.1 hz.1.1.1 z.2 hz.1.2.1 hz.2 hz.1.1.2 hz.1.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz.1.1.1,hz.1.2.1⟩,
      hz.2,by rw [hc];exact hforeign k hk⟩
  · intro k hk l hl hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [colourPairs,Finset.mem_filter,Finset.mem_product] at hz hz'
    have h1 := hforce k hk z.1 hz.1.1.1 z.2 hz.1.2.1 hz.2 hz.1.1.2 hz.1.2.2
    have h2 := hforce l hl z.1 hz'.1.1.1 z.2 hz'.1.2.1 hz'.2 hz'.1.1.2 hz'.1.2.2
    exact hne (h1.symm.trans h2)

/-- Tangent to n(n-1) at consecutive integers a,a+1. -/
theorem integerMoment (n a : Int) :
    2*a*n-a*(a+1)≤n*(n-1) := by
  by_cases h : n≤a
  · have hh := mul_nonneg (show 0≤a-n by omega) (show 0≤a+1-n by omega)
    nlinarith
  · have hh := mul_nonneg (show 0≤n-a by omega) (show 0≤n-a-1 by omega)
    nlinarith

theorem diagnosticImpossible (M P : Int)
    (hM : 4000≤M) (hP : P≤9900)
    (htangent : 8*M-20*997≤P) : False := by omega


/-- Actual set of foreign colours omitted from the star into C. -/
noncomputable def missingColours [Fintype K] (paint : V→V→K)
    (C : Finset V) (own : K) (x : V) : Finset K := by
  classical
  exact Finset.univ.filter (fun k=>k≠own ∧ ∀ z∈C, paint x z≠k)

/-- A deficit-one clique gives a direct ordered-pair incidence inequality
    with no unproved force-colour hypothesis. -/
theorem actualMoment [Fintype K] (paint : V→V→K) (r : Nat)
    (C W : Finset V) (own : K)
    (sym : ∀ a b, paint a b=paint b a)
    (hcap : ∀ S : Finset V, S.card=r+1 → ∀ k : K,
      ∃ a∈S, ∃ b∈S, a≠b ∧ paint a b=k)
    (hC : C.card+1=r) (hmono : ∀ a∈C, ∀ b∈C, a≠b → paint a b=own)
    (hd : Disjoint C W) :
    (∑ k∈(Finset.univ.erase own), (colourPairs W (missingColours paint C own) k).card) ≤
      ((W×ˢW).filter (fun z=>z.1≠z.2 ∧ paint z.1 z.2≠own)).card := by
  classical
  apply momentBudget paint W (Finset.univ.erase own) (missingColours paint C own) own
  · intro k hk
    exact (Finset.mem_erase.mp hk).1
  · intro k hk x hx y hy hxy hxk hyk
    have hxC : x∉C := fun hxC=>(Finset.disjoint_left.mp hd) hxC hx
    have hyC : y∉C := fun hyC=>(Finset.disjoint_left.mp hd) hyC hy
    have hxm := (Finset.mem_filter.mp hxk).2.2
    have hym := (Finset.mem_filter.mp hyk).2.2
    exact absentPairForced paint r C own k x y sym hcap hC hmono
      (Finset.mem_erase.mp hk).1 hxC hyC hxy hxm hym

/-- Each vertex's absent foreign-colour count is at least its G-contact
    count, plus the private clique deficit minus one. -/
theorem missingCard [Fintype K] (paint : V→V→K) (C : Finset V)
    (own : K) (x : V) :
    Fintype.card K + (C.filter (fun z=>paint x z=own)).card ≤
      (missingColours paint C own x).card+C.card+1 := by
  classical
  let A := C.filter (fun z=>paint x z≠own)
  let B := A.image (paint x)
  let Q := missingColours paint C own x
  let J := (Finset.univ : Finset K).erase own
  have he : J\B=Q := by
    ext k
    simp only [J,B,A,Q,missingColours,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_univ,
      and_true,Finset.mem_filter,Finset.mem_image,true_and]
    constructor
    · rintro ⟨hne,hn⟩
      refine ⟨hne,?_⟩
      intro z hz h
      exact hn ⟨z,⟨hz,fun e=>hne (h.symm.trans e)⟩,h⟩
    · rintro ⟨hne,hn⟩
      exact ⟨hne,fun h=>by obtain ⟨z,hz,he⟩ := h; exact hn z hz.1 he⟩
  have hBJ : B⊆J := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2,Finset.mem_univ _⟩
  have hQ : Q.card+B.card=J.card := by
    rw [←he,Finset.card_sdiff_of_subset hBJ]
    have h := Finset.card_le_card hBJ
    omega
  have hJ : J.card+1=Fintype.card K := by
    dsimp [J]
    rw [Finset.card_erase_of_mem (Finset.mem_univ own),Finset.card_univ]
    have h : 0<Fintype.card K := Fintype.card_pos_iff.mpr ⟨own⟩
    omega
  have hB : B.card≤A.card := Finset.card_image_le
  have hA : A.card+(C.filter (fun z=>paint x z=own)).card=C.card := by
    have he : A=C\(C.filter (fun z=>paint x z=own)) := by
      ext z
      simp only [A,Finset.mem_filter,Finset.mem_sdiff]
      tauto
    rw [he,Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    have h := Finset.card_le_card (Finset.filter_subset (fun z=>paint x z=own) C)
    omega
  change Fintype.card K + (C.filter (fun z=>paint x z=own)).card ≤ Q.card+C.card+1
  omega

#print axioms actualMoment
#print axioms missingCard
#print axioms absentPairForced
#print axioms colourPairs_card
#print axioms disjointBudget
#print axioms momentBudget
#print axioms integerMoment
#print axioms diagnosticImpossible
end V73

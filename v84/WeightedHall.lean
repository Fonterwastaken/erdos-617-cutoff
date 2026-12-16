import JointGroup
open Finset
open scoped BigOperators
namespace V84Hall
set_option linter.unusedSectionVars false
variable {V L : Type} [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L]

noncomputable def block (adj : V→V→Prop) (p : L ↪ V) (J : Finset L) : Finset V := by
  classical
  exact Finset.univ.filter (fun x=>V56.supports adj p x⊆J)

theorem mem_block (adj : V→V→Prop) (p : L ↪ V) (J : Finset L) (x : V) :
    x∈block adj p J ↔ V56.supports adj p x⊆J := by
  classical
  simp [block]

theorem pivotSupport (adj : V→V→Prop) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p)) (i : L) :
    V56.supports adj p (p i)=({i}:Finset L) := by
  ext j
  constructor
  · intro hj
    apply Finset.mem_singleton.mpr
    rcases (V56.mem_supports adj p (p i) j).mp hj with he|ha
    · exact (p.injective he).symm
    · by_contra hn
      exact hp (p i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        (p j) (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
        (fun h=>hn (p.injective h).symm) ha
  · intro hj
    have he := Finset.mem_singleton.mp hj
    subst j
    exact (V56.mem_supports adj p (p i) i).mpr (Or.inl rfl)

/-- A support block which exceeds its rank capacity yields an actual
    smaller induced candidate with arbitrary support cardinalities.
    The original colouring and no-full-clique conditions are inherited
    by restriction; they are not needed for this finite construction. -/
theorem weightedBlockTrim (adj : V→V→Prop)
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V,V56.Independent adj S→S.card≤Fintype.card L)
    (r : Nat) (hr : 1≤r) (J : Finset L)
    (hsize : J.card*r+1≤(block adj p J).card)
    (hE : (∑ x : V,((V56.supports adj p x).card-1))≤r) :
    ∃ X : Finset V,
      X⊆block adj p J ∧ J.map p⊆X ∧ X.card=J.card*r+1 ∧
      (∀ S : Finset V,S⊆X→V56.Independent adj S→S.card≤J.card) ∧
      (∀ x∈X,1≤(V56.supports adj p x).card ∧ V56.supports adj p x⊆J) ∧
      (∑ x∈X,((V56.supports adj p x).card-1))≤r := by
  classical
  have hP : J.map p⊆block adj p J := by
    intro x hx
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hx
    subst x
    apply (mem_block adj p J (p i)).mpr
    rw [pivotSupport adj p hp i]
    exact Finset.singleton_subset_iff.mpr hi
  have hc : (J.map p).card≤J.card*r+1 := by
    rw [Finset.card_map]
    have hh := Nat.mul_le_mul_left J.card hr
    omega
  obtain ⟨X,hPX,hX,hXc⟩ := V66.trimContaining (J.map p) (block adj p J)
    (J.card*r+1) hP hc hsize
  refine ⟨X,hX,hPX,hXc,?_,?_,?_⟩
  · intro S hSX hS
    exact V65.supportBound adj sym p hp hmax S J hS
      (fun x hx=>(mem_block adj p J x).mp (hX (hSX hx)))
  · intro x hx
    have hs := (mem_block adj p J x).mp (hX hx)
    have h1 := V65.supportBound adj sym p hp hmax {x}
      (V56.supports adj p x) (V65.singletonIndependent adj x) (by
        intro y hy
        have he := Finset.mem_singleton.mp hy
        subst y
        exact Finset.Subset.rfl)
    rw [Finset.card_singleton] at h1
    exact ⟨h1,hs⟩
  · let w : V→Nat := fun x=>(V56.supports adj p x).card-1
    have hh := V83.removedMass X (∅ : Finset V) w (by simp) (by simp)
    simp only [Finset.card_empty,Nat.add_zero] at hh
    exact hh.trans hE

/-- For an abstract minimal positive-excess support family, any
    prescribed label can receive the unique surplus slot.
    This is Hall on the actual hypergraph, including high supports. -/
theorem prescribedSurplus {D : Type} [DecidableEq D] [Fintype D]
    (b : L→Nat) (q : D→Finset L) (i0 : L)
    (hD : Fintype.card D=(∑ i : L,b i)+1)
    (hproper : ∀ J : Finset L,J≠Finset.univ→
      ((Finset.univ : Finset D).filter (fun x=>q x⊆J)).card≤∑ i∈J,b i) :
    ∃ f : D→(Σ i : L,Fin (b i+if i=i0 then 1 else 0)),
      Function.Injective f ∧ ∀ x,(f x).1∈q x := by
  classical
  let c : L→Nat := fun i=>b i+if i=i0 then 1 else 0
  change ∃ f : D→(Σ i : L,Fin (c i)),Function.Injective f ∧ ∀ x,(f x).1∈q x
  apply V56.capacityAllocation c q
  intro J
  by_cases he : J=Finset.univ
  · subst J
    have hh : (∑ i : L,c i)=(∑ i : L,b i)+1 := by
      unfold c
      rw [Finset.sum_add_distrib]
      have he : (∑ i : L,(if i=i0 then (1:Nat) else 0))=1 := by
        rw [←Finset.sum_filter]
        have hset : (Finset.univ : Finset L).filter (fun i=>i=i0)={i0} := by
          ext i
          simp
        rw [hset,Finset.sum_singleton]
      rw [he]
    rw [hh,←hD]
    exact Finset.card_le_univ _
  · exact (hproper J he).trans (V56.sumNatMono J b c (by
      intro i _
      dsimp [c]
      omega))

#print axioms mem_block
#print axioms pivotSupport
#print axioms weightedBlockTrim
#print axioms prescribedSurplus
end V84Hall

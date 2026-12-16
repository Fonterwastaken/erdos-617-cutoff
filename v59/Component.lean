import HallSelector
import Mathlib.Data.Finset.Prod
open Finset
namespace V59
set_option linter.unusedSectionVars false
variable {V L : Type} [DecidableEq V] [DecidableEq L]

/-- Two singleton members on the same label already form a minimal
    deficient family. -/
theorem sameSingleton (q : V → Finset L) (T : Finset V)
    (hm : V56.MinimalDeficient q T) (x y : V)
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y)
    (hxy : q x=q y) (hc : (q x).card=1) :
    T=({x,y} : Finset V) := by
  classical
  let P : Finset V := {x,y}
  have hP : P ⊆ T := by
    intro z hz
    simp [P] at hz
    rcases hz with h | h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hy
  have hU : P.biUnion q=q x := by
    ext l
    constructor
    · intro hl
      obtain ⟨z,hz,hlz⟩ := Finset.mem_biUnion.mp hl
      simp [P] at hz
      rcases hz with h | h
      · simpa [h] using hlz
      · simpa [h, ← hxy] using hlz
    · intro hl
      exact Finset.mem_biUnion.mpr ⟨x,by simp [P],hl⟩
  have hd : V56.Deficient q P := by
    unfold V56.Deficient
    rw [hU,hc]
    simp [P,hne]
  change T=P
  by_contra hn
  have hs : P ⊂ T := Finset.ssubset_iff_subset_ne.mpr
    ⟨hP,fun he => hn he.symm⟩
  exact hm.2 P hs hd

/-- A minimal deficient family cannot be separated into two nonempty
    families with disjoint label unions. -/
theorem noSplit (q : V → Finset L) (T A B : Finset V)
    (hm : V56.MinimalDeficient q T)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) (hT : A∪B=T)
    (hs : Disjoint (A.biUnion q) (B.biUnion q)) : False := by
  classical
  have haT : A ⊆ T := by
    intro x hx
    rw [← hT]
    exact Finset.mem_union.mpr (Or.inl hx)
  have hbT : B ⊆ T := by
    intro x hx
    rw [← hT]
    exact Finset.mem_union.mpr (Or.inr hx)
  have hap : A ⊂ T := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨haT,?_⟩
    intro he
    obtain ⟨x,hx⟩ := hb
    exact (Finset.disjoint_left.mp hd) (he.symm ▸ hbT hx) hx
  have hbp : B ⊂ T := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hbT,?_⟩
    intro he
    obtain ⟨x,hx⟩ := ha
    exact (Finset.disjoint_left.mp hd) hx (he.symm ▸ haT hx)
  have hUA : A.card≤(A.biUnion q).card := by
    have hh := hm.2 A hap
    unfold V56.Deficient at hh
    omega
  have hUB : B.card≤(B.biUnion q).card := by
    have hh := hm.2 B hbp
    unfold V56.Deficient at hh
    omega
  have hU : T.biUnion q = (A.biUnion q)∪(B.biUnion q) := by
    rw [← hT]
    ext l
    simp only [Finset.mem_biUnion,Finset.mem_union]
    constructor
    · rintro ⟨x,hx,hl⟩
      rcases hx with hx | hx
      · exact Or.inl ⟨x,hx,hl⟩
      · exact Or.inr ⟨x,hx,hl⟩
    · intro h
      rcases h with ⟨x,hx,hl⟩ | ⟨x,hx,hl⟩
      · exact ⟨x,Or.inl hx,hl⟩
      · exact ⟨x,Or.inr hx,hl⟩
  have hcard : T.card=A.card+B.card := by
    rw [← hT,Finset.card_union_of_disjoint hd]
  have hucard := Finset.card_union_of_disjoint hs
  have hdef := hm.1
  unfold V56.Deficient at hdef
  rw [hU,hucard,hcard] at hdef
  omega

noncomputable def crossEdges (adj : V → V → Prop) (A B : Finset V) :
    Finset (V × V) := by
  classical
  exact (A ×ˢ B).filter (fun xy => adj xy.1 xy.2)

theorem crossAlternative (adj : V → V → Prop) (A B : Finset V)
    (h : (crossEdges adj A B).card<A.card*B.card) :
    ∃ x ∈ A, ∃ y ∈ B, ¬ adj x y := by
  classical
  by_contra hn
  have he : crossEdges adj A B = A ×ˢ B := by
    ext xy
    simp only [crossEdges,Finset.mem_filter,Finset.mem_product]
    constructor
    · exact fun hz => hz.1
    · intro hz
      refine ⟨hz,?_⟩
      by_contra hno
      exact hn ⟨xy.1,hz.1,xy.2,hz.2,hno⟩
  rw [he,Finset.card_product] at h
  omega

def Clique (adj : V → V → Prop) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x≠y → adj x y

theorem unionAlternative (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x)
    (A B : Finset V) (r : Nat) (hd : Disjoint A B)
    (ha : Clique adj A) (hb : Clique adj B)
    (hcap : ∀ S : Finset V, Clique adj S → S.card<r)
    (h : r≤A.card+B.card) :
    ∃ x ∈ A, ∃ y ∈ B, ¬ adj x y := by
  classical
  by_contra hn
  have hcross : ∀ x ∈ A, ∀ y ∈ B, adj x y := by
    intro x hx y hy
    by_contra hno
    exact hn ⟨x,hx,y,hy,hno⟩
  have hc : Clique adj (A∪B) := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact ha x hx y hy hne
    · exact hcross x hx y hy
    · exact sym (hcross y hy x hx)
    · exact hb x hx y hy hne
  have hh := hcap (A∪B) hc
  rw [Finset.card_union_of_disjoint hd] at hh
  omega

/-- Any independent region larger than its set of heavy labels supplies
    a minimal deficient family, independently of other components.
    The existence of S from a local-rank theorem is a separate hypothesis. -/
theorem componentExtract (adj : V → V → Prop) (q : V → Finset L)
    (S : Finset V) (A : Finset L)
    (hi : V56.Independent adj S)
    (hs : ∀ x ∈ S, q x ⊆ A) (hcard : A.card<S.card) :
    ∃ T : Finset V, T ⊆ S ∧ V56.Independent adj T ∧
      V56.MinimalDeficient q T ∧ T.card≤A.card+1 := by
  classical
  have hu : S.biUnion q ⊆ A := by
    intro l hl
    obtain ⟨x,hx,hlx⟩ := Finset.mem_biUnion.mp hl
    exact hs x hx hlx
  have hc := Finset.card_le_card hu
  have hdef : V56.Deficient q S := by
    unfold V56.Deficient
    omega
  obtain ⟨T,ht,hm⟩ := V56.minimalDeficient_exists q S hdef
  have htu : T.biUnion q ⊆ A := by
    intro l hl
    obtain ⟨x,hx,hlx⟩ := Finset.mem_biUnion.mp hl
    exact hs x (ht hx) hlx
  have htc := Finset.card_le_card htu
  have he := V56.unitDeficiency q T hm
  exact ⟨T,ht,V56.independent_mono adj hi ht,hm,by omega⟩

theorem componentRank1 : (998:Nat)-46-55-3=894 := by decide +kernel
theorem componentRank17 : (998:Nat)-46-55-171=726 := by decide +kernel
theorem asymmetricPair :
    (949:Nat)*4>3022 ∧ 781*4>3022 ∧ 949-4=945 ∧ 781-4=777 := by decide +kernel
theorem commonList (R b m f : Rat) (hb : b≤47/1000*R)
    (hm : m≤896/1000*R+1-f) :
    57/1000*R≤R+1-b-m-f := by linarith
#print axioms sameSingleton
#print axioms noSplit
#print axioms crossAlternative
#print axioms unionAlternative
#print axioms componentExtract
#print axioms componentRank1
#print axioms componentRank17
#print axioms asymmetricPair
#print axioms commonList
end V59

import HallSelector
import Mathlib.Data.Fintype.Option
open Finset
open scoped BigOperators
namespace V64
set_option linter.unusedSectionVars false
variable {L D : Type} [DecidableEq L] [Fintype L] [Fintype D]

def someEmb : L ↪ Option L := ⟨some, fun _ _ h => Option.some.inj h⟩
def cap (b : L → Nat) (k : Nat) : Option L → Nat
  | none => k
  | some j => b j
def choices (q : D → Finset L) (x : D) : Finset (Option L) :=
  insert none ((q x).map someEmb)
noncomputable def forced (q : D → Finset L) (I : Finset L) : Nat := by
  classical
  exact ((Finset.univ : Finset D).filter (fun x => q x ⊆ I)).card
noncomputable def count {A : Type} [DecidableEq A] (f : D → A) (j : A) : Nat := by
  classical
  exact ((Finset.univ : Finset D).filter (fun x => f x=j)).card

theorem fiberCap {A : Type} [DecidableEq A] (b : A → Nat)
    (f : D → (Σ j, Fin (b j))) (hf : Function.Injective f) (j : A) :
    count (fun x => (f x).1) j ≤ b j := by
  classical
  let T := (Finset.univ : Finset D).filter (fun x => (f x).1=j)
  let emb : D ↪ (Σ j, Fin (b j)) := ⟨f,hf⟩
  have hs : T.map emb ⊆ V56.slots b ({j} : Finset A) := by
    intro x hx
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hx
    have hlabel := (Finset.mem_filter.mp hv).2
    rw [← he]
    rcases hfv : f v with ⟨i,k⟩
    have hi : i=j := by simpa [hfv] using hlabel
    have hmem : (⟨i,k⟩ : Σ j, Fin (b j)) ∈ V56.slots b ({j} : Finset A) := by
      simp [V56.slots,hi]
    simpa [emb,hfv] using hmem
  have hh := Finset.card_le_card hs
  rw [Finset.card_map,V56.slots_card,Finset.sum_singleton] at hh
  exact hh

theorem optionSet (I : Finset (Option L)) (hn : none ∈ I) :
    I = insert none (((Finset.univ : Finset L).filter (fun j => some j ∈ I)).map someEmb) := by
  classical
  ext j
  cases j with
  | none => simp [hn]
  | some j => simp [someEmb]

theorem optionCapSum (b : L → Nat) (k : Nat) (I : Finset (Option L))
    (hn : none ∈ I) :
    (∑ j ∈ I, cap b k j) =
      k+∑ j ∈ (Finset.univ : Finset L).filter (fun j => some j ∈ I), b j := by
  classical
  let J := (Finset.univ : Finset L).filter (fun j => some j ∈ I)
  have he : I=insert none (J.map someEmb) := optionSet I hn
  change _=k+∑ j ∈ J, b j
  rw [he,Finset.sum_insert (by simp [someEmb]),Finset.sum_map]
  rfl

theorem choicesSubset (q : D → Finset L) (I : Finset (Option L)) (hn : none ∈ I)
    (x : D) :
    choices q x ⊆ I ↔ q x ⊆ (Finset.univ : Finset L).filter (fun j => some j ∈ I) := by
  classical
  constructor
  · intro hs j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs (by simp [choices,someEmb,hj])⟩
  · intro hs j hj
    cases j with
    | none => exact hn
    | some j =>
      have hh : j ∈ q x := by simpa [choices,someEmb] using hj
      exact (Finset.mem_filter.mp (hs hh)).2

/-- Adding k universal slots yields a cut exceeding genuine capacity by k+1
    whenever even that enlarged allocation is impossible. -/
theorem dummyCut (b : L → Nat) (q : D → Finset L) (k : Nat)
    (hno : ¬ ∃ f : D → (Σ j : Option L, Fin (cap b k j)),
      Function.Injective f ∧ ∀ x, (f x).1 ∈ choices q x) :
    ∃ I : Finset L, (∑ j ∈ I, b j)+k+1 ≤ forced q I := by
  classical
  obtain ⟨I,hI⟩ := V56.capacityObstruction (cap b k) (choices q) hno
  have hn : none ∈ I := by
    by_contra hnone
    have hz : ((Finset.univ : Finset D).filter (fun x => choices q x ⊆ I))=∅ := by
      ext x
      constructor
      · intro hx
        have hs := (Finset.mem_filter.mp hx).2
        exact False.elim (hnone (hs (by simp [choices])))
      · intro hx
        exact False.elim (by simpa using hx)
    rw [hz,Finset.card_empty] at hI
    omega
  let J := (Finset.univ : Finset L).filter (fun j => some j ∈ I)
  have hf : ((Finset.univ : Finset D).filter (fun x => choices q x ⊆ I)).card =
      forced q J := by
    unfold forced
    congr 1
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact choicesSubset q I hn x
  rw [optionCapSum b k I hn,hf] at hI
  change k+(∑ j ∈ J, b j)<forced q J at hI
  exact ⟨J,by omega⟩

/-- Exact accounting across real recipients and the dummy receiver. -/
theorem countTotal (f : D → Option L) :
    Fintype.card D = count f none+∑ j : L, count f (some j) := by
  classical
  have hs : (Finset.univ : Finset (Option L)) =
      insert none ((Finset.univ : Finset L).map someEmb) := by
    ext j
    cases j <;> simp [someEmb]
  have hh : Fintype.card D = ∑ j : Option L, count f j := by
    simpa [count] using (Finset.card_eq_sum_card_fiberwise
      (f := f) (s := (Finset.univ : Finset D))
      (t := (Finset.univ : Finset (Option L))) (fun _ _ => Finset.mem_univ _))
  rw [hs,Finset.sum_insert (by simp [someEmb]),Finset.sum_map] at hh
  exact hh

/-- Payment is a graph-level hypothesis: any eligible routing respecting the
    chosen capacities pays its actual fiber counts out of the reserves.
    The positive global deficit then forces a cut overloaded by at least R. -/
theorem reserveObstruction (b s : L → Nat) (q : D → Finset L) (R : Nat)
    (hR : 0<R) (haccount : (∑ j : L,s j)+R=Fintype.card D)
    (hpay : ∀ f : D → Option L,
      (∀ x, f x ∈ choices q x) →
      (∀ j, count f (some j)≤b j) →
      ∀ j, count f (some j)≤s j) :
    ∃ I : Finset L, (∑ j ∈ I,b j)+R≤forced q I := by
  classical
  have hn : ¬ ∃ f : D → (Σ j : Option L, Fin (cap b (R-1) j)),
      Function.Injective f ∧ ∀ x, (f x).1 ∈ choices q x := by
    rintro ⟨f,hf,hm⟩
    let g : D → Option L := fun x => (f x).1
    have hd : count g none≤R-1 := fiberCap (cap b (R-1)) f hf none
    have hg : ∀ j, count g (some j)≤b j := fun j =>
      fiberCap (cap b (R-1)) f hf (some j)
    have hp := hpay g hm hg
    have hsum : (∑ j : L,count g (some j))≤∑ j : L,s j :=
      V56.sumNatMono _ _ _ (fun j _ => hp j)
    have ht := countTotal g
    omega
  obtain ⟨I,hI⟩ := dummyCut b q (R-1) hn
  exact ⟨I,by omega⟩

#print axioms fiberCap
#print axioms optionSet
#print axioms optionCapSum
#print axioms choicesSubset
#print axioms dummyCut
#print axioms countTotal
#print axioms reserveObstruction
end V64

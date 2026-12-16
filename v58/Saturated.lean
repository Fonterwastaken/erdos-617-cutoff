import HallSelector
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
open Finset
open scoped BigOperators
namespace V58
variable {L D : Type} [DecidableEq L] [Fintype L] [Fintype D]
def raised (b : L → Nat) (p : L) (i : L) : Nat := b i + if i=p then 1 else 0
theorem raisedSum (b : L → Nat) (p : L) :
    (∑ i : L, raised b p i) = (∑ i : L, b i)+1 := by
  classical
  have he : (∑ i : L, if i=p then (1:Nat) else 0) = 1 := by
    calc
      _ = (if p=p then (1:Nat) else 0) := Finset.sum_eq_single p
        (by intro i hi hne; simp [hne]) (by simp)
      _ = 1 := by simp
  simp only [raised, Finset.sum_add_distrib, he]

/-- An inclusion-minimal positive support core has an exactly saturated
    orientation, with just one extra slot at any prescribed label. -/
theorem saturatedAllocation (b : L → Nat) (p : L) (q : D → Finset L)
    (hproper : ∀ I : Finset L, I ≠ Finset.univ →
      ((Finset.univ : Finset D).filter (fun x => q x ⊆ I)).card ≤ ∑ i ∈ I, b i)
    (htotal : Fintype.card D = (∑ i : L, b i)+1) :
    ∃ f : D → (Σ i, Fin (raised b p i)), Function.Bijective f ∧ ∀ x, (f x).1 ∈ q x := by
  classical
  have cap : ∀ I : Finset L,
      ((Finset.univ : Finset D).filter (fun x => q x ⊆ I)).card ≤ ∑ i ∈ I, raised b p i := by
    intro I
    by_cases hI : I=Finset.univ
    · subst I
      rw [raisedSum, ← htotal]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    · apply le_trans (hproper I hI)
      apply V56.sumNatMono
      intro i hi
      unfold raised
      omega
  obtain ⟨f,hinj,hm⟩ := V56.capacityAllocation (raised b p) q cap
  have hcard : Fintype.card (Σ i, Fin (raised b p i)) = Fintype.card D := by
    have hs : V56.slots (raised b p) (Finset.univ : Finset L) = Finset.univ := by
      ext x
      rcases x with ⟨i,k⟩
      simp [V56.slots]
    have hc := V56.slots_card (raised b p) (Finset.univ : Finset L)
    rw [hs, Finset.card_univ, raisedSum, ← htotal] at hc
    exact hc
  have hsurj : Function.Surjective f := by
    by_contra hn
    have hh := Fintype.card_lt_of_injective_not_surjective f hinj hn
    omega
  exact ⟨f,⟨hinj,hsurj⟩,hm⟩
#print axioms raisedSum
#print axioms saturatedAllocation
end V58

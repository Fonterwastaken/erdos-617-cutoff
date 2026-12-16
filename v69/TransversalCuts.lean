import RankTwo
open Finset
namespace V69
set_option linter.unusedSectionVars false
variable {L V : Type} [DecidableEq L] [DecidableEq V] [Fintype L] [Fintype V]

/-- Every surviving boundary double and every surviving private vertex in
    the target label belong to a single clique. This holds for arbitrary
    rank of the exchanged tight family. -/
theorem receiverCut (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (T A B : Finset V) (I : Finset L) (j : L)
    (ht : V56.Independent adj T) (htight : T.card=I.card)
    (hT : ∀ x∈T, V56.supports adj p x⊆I)
    (hA : ∀ x∈A, V56.supports adj p x⊆insert j I)
    (hB : ∀ x∈B, V56.supports adj p x⊆insert j I)
    (ha : A⊆V66.residual adj T) (hb : B⊆V66.residual adj T)
    (hd : Disjoint A B) (r : Nat)
    (hcap : ∀ S : Finset V, V59.Clique adj S → S.card<r) :
    A.card+B.card<r := by
  classical
  have hU : (insert j I).card≤T.card+1 := by
    by_cases hj : j∈I
    · rw [Finset.insert_eq_of_mem hj,htight]
      omega
    · rw [Finset.card_insert_of_notMem hj,htight]
  have hc := V67.slackOneClique adj sym p hp hmax T (A∪B) (insert j I) ht
    (fun x hx => (hT x hx).trans (Finset.subset_insert j I))
    (fun x hx => by
      rcases Finset.mem_union.mp hx with hx|hx
      · exact hA x hx
      · exact hB x hx)
    (Finset.union_subset ha hb) hU
  have hh := hcap (A∪B) hc
  rwa [Finset.card_union_of_disjoint hd] at hh

/-- Deleting the cheaper endpoint of every forbidden pair costs at most
    the sum of its cheaper endpoint weights. There is no assumption
    about conflict sparsity or disjointness. -/
theorem weightedConflictDeletion (S : Finset V) (E : Finset (V×V))
    (w : V → Nat) :
    ∃ U : Finset V, U⊆S ∧
      (∀ e∈E, ¬(e.1∈U ∧ e.2∈U)) ∧
      (∑ x∈S, w x) ≤ (∑ x∈U, w x) + ∑ e∈E, min (w e.1) (w e.2) := by
  classical
  induction E using Finset.induction_on generalizing S with
  | empty =>
    exact ⟨S,Finset.Subset.rfl,by simp,by simp⟩
  | @insert e E he ih =>
    let x := if w e.1≤w e.2 then e.1 else e.2
    have hx : x=e.1 ∨ x=e.2 := by
      dsimp [x]
      split <;> simp
    have hw : w x=min (w e.1) (w e.2) := by
      dsimp [x]
      split
      · rw [min_eq_left (by assumption)]
      · rw [min_eq_right (by omega)]
    obtain ⟨U,hUS,hUE,hcost⟩ := ih (S.erase x)
    refine ⟨U,hUS.trans (Finset.erase_subset _ _),?_,?_⟩
    · intro a ha hboth
      rcases Finset.mem_insert.mp ha with ha|ha
      · subst a
        have hnot : x∉S.erase x := by simp
        rcases hx with hx|hx
        · exact hnot (hUS (hx.symm ▸ hboth.1))
        · exact hnot (hUS (hx.symm ▸ hboth.2))
      · exact hUE a ha hboth
    · have hsum : (∑ y∈S, w y) ≤ (∑ y∈S.erase x, w y)+w x := by
        by_cases hm : x∈S
        · have hh : insert x (S.erase x)=S := Finset.insert_erase hm
          have hn : x∉S.erase x := by simp
          calc
            (∑ y∈S, w y) = ∑ y∈insert x (S.erase x), w y := by rw [hh]
            _ = w x + ∑ y∈S.erase x, w y := Finset.sum_insert hn
            _ ≤ _ := by omega
        · rw [Finset.erase_eq_of_notMem hm]
          omega
      rw [Finset.sum_insert he]
      omega

/-- Abstract combination of weighted conflict deletion with the universal
    independent-set budget, in exact natural-number arithmetic. -/
theorem globalBudget (S : Finset V) (E : Finset (V×V)) (w : V → Nat)
    (b penalty : Nat)
    (hlocal : ∀ U : Finset V, U⊆S →
      (∀ e∈E, ¬(e.1∈U ∧ e.2∈U)) →
      (∑ x∈U, w x)≤b+penalty) :
    (∑ x∈S, w x)≤b+penalty+∑ e∈E, min (w e.1) (w e.2) := by
  obtain ⟨U,hU,hfree,hcost⟩ := weightedConflictDeletion S E w
  have hh := hlocal U hU hfree
  omega

#print axioms receiverCut
#print axioms weightedConflictDeletion
#print axioms globalBudget
end V69

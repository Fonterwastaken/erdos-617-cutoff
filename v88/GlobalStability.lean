import JointAnchor
open Finset
open scoped BigOperators
namespace V88
set_option linter.unusedSectionVars false
variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]

/-- Every monochromatic clique in a foreign colour is an independent
    set of the selected colour. This is the second extremal constraint
    in the stability argument. -/
theorem foreignCliqueRank (paint : V→V→K) (own k : K) (hk : k≠own)
    (h : Nat)
    (hmax : ∀ S : Finset V,V56.Independent (fun x y=>paint x y=own) S→S.card≤h)
    (A : Finset V)
    (hclique : V59.Clique (fun x y=>paint x y=k) A) :
    A.card≤h := by
  apply hmax
  intro x hx y hy hne he
  exact hk ((hclique x hx y hy hne).symm.trans he)

/-- The complement of a foreign colour cannot be r-partite, since
    even a covering by r foreign cliques would have size <= rh. -/
theorem noForeignPartition (paint : V→V→K) (own k : K) (hk : k≠own)
    (h r : Nat) (hsize : Fintype.card V=h*r+1)
    (hmax : ∀ S : Finset V,V56.Independent (fun x y=>paint x y=own) S→S.card≤h)
    (A : Fin r→Finset V)
    (hclique : ∀ i,V59.Clique (fun x y=>paint x y=k) (A i))
    (hcover : ∀ x : V,∃ i,x∈A i) :
    False := by
  classical
  have hs : (Finset.univ : Finset V)⊆(Finset.univ : Finset (Fin r)).biUnion A := by
    intro x _
    obtain ⟨i,hi⟩ := hcover x
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hm := V56.sumNatMono (Finset.univ : Finset (Fin r))
    (fun i=>(A i).card) (fun _=>h)
    (by intro i _; exact foreignCliqueRank paint own k hk h hmax (A i) (hclique i))
  have hone : (∑ _i : Fin r,h)=r*h := by simp
  rw [Finset.card_univ,hsize] at hc
  rw [hone] at hm
  have he : h*r=r*h := Nat.mul_comm _ _
  omega

/-- The extra contribution of the final small greedy block. The graph
    min-degree partition and its edge sums are written separately. -/
theorem greedyLastGap (e base h s : Int)
    (hh : 1≤h) (hs : s≤h)
    (hbound : 2*base+(h-s)*(h-s+1)+s*(h-s+1)≤2*e) :
    2*base+h≤2*e := by
  have hp := mul_nonneg (show 0≤h by omega) (show 0≤h-s by omega)
  nlinarith

/-- Nonnegative edge penalty in the integer Turan tangent. -/
theorem integerPenalty (a : Int) : 0≤a*(a-1) := by
  by_cases ha : 1≤a
  · exact mul_nonneg (by omega) (by omega)
  · have hh := mul_nonneg (show 0≤-a by omega) (show 0≤1-a by omega)
    nlinarith

/-- Aggregate the improved per-colour gap (the Brouwer theorem itself
    is a separate written external dependency). -/
theorem stabilityBudget (r h old new : Int)
    (hnew : new=old-2*(r-1)*(h-1))
    (hold : old=h*r*(r-1)+r*h*(h-1)+2*h) :
    new=h*r*(r-1)+r*(h-1)*(h-2)+4*h-2 := by nlinarith

theorem stabilityC0 (r h D : Int) :
    r*D+D+2*r-1-r*h*(h-1)-2*h+2*(r-1)*(h-1)=
    r*D+D+2*r-r*(h-1)*(h-2)+1-4*h := by ring

/-- Exact rational thresholds for V83 shared occupancy at rank <=13,
    even when every support has unrestricted cardinality. -/
theorem lowRankConstants :
    (3/20:Rat)^2+52/997≤(136617/500000:Rat)^2 ∧
    3*(3/20:Rat)+2*(136617/500000:Rat)+1/997<1 := by decide +kernel

/-- Low-budget elimination leaves D/r >= .149, where the exact
    stability cover starts. No graph exclusion is assumed by this
    arithmetic bridge. -/
theorem lowRankScale (r D : Nat) (hr : 998≤r)
    (hD : 3*(r-1)<20*D) :
    149*r≤1000*D := by omega

/-- Terminal partition for rank <=13. Both mathematical branches are
    premises: do not mistake this for an original-statement theorem. -/
theorem rank13Gate (r D : Nat) (hr : 998≤r)
    (hlow : ¬20*D≤3*(r-1))
    (hhigh : ¬149*r≤1000*D) : False := by
  exact hhigh (lowRankScale r D hr (by omega))

#print axioms foreignCliqueRank
#print axioms noForeignPartition
#print axioms greedyLastGap
#print axioms integerPenalty
#print axioms stabilityBudget
#print axioms stabilityC0
#print axioms lowRankConstants
#print axioms lowRankScale
#print axioms rank13Gate
end V88

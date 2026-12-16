import HallSelector
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
namespace V57
set_option linter.unusedSectionVars false
variable {L V : Type} [DecidableEq L] [DecidableEq V] [Fintype L]

/-- Unlike V56.extendPivots, the support set may be enlarged beyond the
    labels originally touched by T. -/
theorem extendWithBlock (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (T R : Finset V) (U : Finset L)
    (hp : V56.Independent adj (Finset.univ.map p))
    (ht : V56.Independent adj T) (hr : V56.Independent adj R) (hd : Disjoint T R)
    (htr : ∀ x ∈ T, ∀ y ∈ R, ¬ adj x y)
    (hts : ∀ x ∈ T, V56.supports adj p x ⊆ U)
    (hrs : ∀ x ∈ R, V56.supports adj p x ⊆ U)
    (hexcess : U.card < T.card+R.card) :
    ∃ S : Finset V, V56.Independent adj S ∧ Fintype.card L < S.card := by
  classical
  let W := T ∪ R
  let P := (Finset.univ \ U).map p
  have hw : V56.Independent adj W := V56.independent_union adj sym T R ht hr htr
  have hws : ∀ x ∈ W, V56.supports adj p x ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hts x hx
    · exact hrs x hx
  have hps : P ⊆ Finset.univ.map p := by
    intro x hx
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩
  have hpi : V56.Independent adj P := V56.independent_mono adj hp hps
  have hwp : ∀ x ∈ W, ∀ y ∈ P, ¬ adj x y := by
    intro x hx y hy ha
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hy
    have hn : i ∉ U := (Finset.mem_sdiff.mp hi).2
    exact hn (hws x hx ((V56.mem_supports adj p x i).mpr (Or.inr (he.symm ▸ ha))))
  have hdis : Disjoint W P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hy
    have hn : i ∉ U := (Finset.mem_sdiff.mp hi).2
    exact hn (hws x hx ((V56.mem_supports adj p x i).mpr (Or.inl he.symm)))
  have hW : W.card = T.card + R.card := Finset.card_union_of_disjoint hd
  have hP : P.card = Fintype.card L - U.card := by
    change ((Finset.univ \ U).map p).card = _
    rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
  have hU : U.card ≤ Fintype.card L := by
    simpa using Finset.card_le_card (Finset.subset_univ U)
  refine ⟨W ∪ P, V56.independent_union adj sym W P hw hpi hwp,?_⟩
  rw [Finset.card_union_of_disjoint hdis,hW,hP]
  omega

/-- Formal selector interface: the local theorem is a hypothesis, not a
    proven statement about balanced colourings in this module. -/
theorem poolBound (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (r : Nat) (T Q : Finset V) (H J : Finset L)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card ≤ Fintype.card L)
    (ht : V56.Independent adj T) (hd : Disjoint T Q)
    (hHJ : Disjoint H J) (hc : T.card = H.card+1)
    (hJ : 1 ≤ J.card) (hJmax : J.card ≤ 18)
    (hts : ∀ x ∈ T, V56.supports adj p x ⊆ H ∪ J)
    (hqs : ∀ x ∈ Q, V56.supports adj p x ⊆ J)
    (htq : ∀ x ∈ T, ∀ y ∈ Q, ¬ adj x y)
    (localRank : ∀ X : Finset V, ∀ k : Nat, k ≤ 17 → k*r < X.card →
      ∃ R : Finset V, R ⊆ X ∧ V56.Independent adj R ∧ k < R.card) :
    Q.card ≤ (J.card-1)*r := by
  classical
  by_contra hn
  have hk : J.card-1 ≤ 17 := by omega
  have hq : (J.card-1)*r < Q.card := by omega
  obtain ⟨R,hRQ,hR,hsize⟩ := localRank Q (J.card-1) hk hq
  have hdR : Disjoint T R := Finset.disjoint_left.mpr (fun x hx hy =>
    (Finset.disjoint_left.mp hd) hx (hRQ hy))
  have hrs : ∀ x ∈ R, V56.supports adj p x ⊆ H ∪ J := by
    intro x hx i hi
    exact Finset.mem_union.mpr (Or.inr (hqs x (hRQ hx) hi))
  have hU : (H ∪ J).card = H.card+J.card := Finset.card_union_of_disjoint hHJ
  have hEx : (H ∪ J).card < T.card+R.card := by omega
  obtain ⟨S,hS,hlarge⟩ := extendWithBlock adj sym p T R (H ∪ J)
    hp ht hR hdR (fun x hx y hy => htq x hx y (hRQ hy)) hts hrs hEx
  exact (Nat.not_lt_of_ge (hmax S hS)) hlarge

/-- Algebra of the exact two-private-clique hereditary quota. -/
theorem pairDebt (r a b w miss cross inner : Int)
    (hq : (r-1)*(r-a-b+w) ≤ (r-a)*(r-b)-cross+miss+inner) :
    (r-1)*w-miss ≤ (a-1)*(b-1)+(r-1)-cross+inner := by
  nlinarith

theorem parallelUpper (r a b w miss cross inner sigma p : Int)
    (hq : (r-1)*(r-a-b+w) ≤ (r-a)*(r-b)-cross+miss+inner)
    (hm : miss ≤ sigma*w) (hp : p ≤ cross) :
    (r-1-sigma)*w ≤ (a-1)*(b-1)+(r-1)-p+inner := by
  have h := pairDebt r a b w miss cross inner hq
  nlinarith

theorem poolCost (r k n w z : Int) (h : n=r*k-w+z) :
    (k-1)*r < n ↔ w-z<r := by
  rw [h]
  constructor <;> intro hh <;> nlinarith

theorem correctedV56 (w : Nat) (hw : 2≤w) (hcap : w≤91) :
    (3022:Nat)-2000+w*w/4 < 877*w := by
  have hm : w*w≤91*w := Nat.mul_le_mul_right w hcap
  omega

theorem correctedV56Explicit : (877:Nat)*47=41219 ∧ 3022-2000+47*47/4=1574 := by decide +kernel

#print axioms extendWithBlock
#print axioms poolBound
#print axioms pairDebt
#print axioms parallelUpper
#print axioms poolCost
#print axioms correctedV56
#print axioms correctedV56Explicit
end V57

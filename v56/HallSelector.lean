import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
open scoped BigOperators
namespace V56

-- Suppress only the stylistic linter on redundant section typeclasses.
set_option linter.unusedSectionVars false

variable {L D : Type} [DecidableEq L]

/-- Every label has a finite set of distinct slots. -/
def slots (b : L → Nat) (I : Finset L) : Finset (Σ i, Fin (b i)) :=
  I.sigma (fun i => (Finset.univ : Finset (Fin (b i))))

theorem slots_card (b : L → Nat) (I : Finset L) :
    (slots b I).card = ∑ i ∈ I, b i := by
  simp [slots, Finset.card_sigma]

theorem slot_union (b : L → Nat) (q : D → Finset L) (A : Finset D) :
    (A.biUnion (fun x => slots b (q x))) = slots b (A.biUnion q) := by
  classical
  ext s
  rcases s with ⟨i,k⟩
  simp [slots, Finset.mem_biUnion]

/-- Slot Hall condition in terms of support-label subsets, not subsets of doubles. -/
theorem capacityAllocation [Fintype D] (b : L → Nat) (q : D → Finset L)
    (cap : ∀ I : Finset L,
      ((Finset.univ : Finset D).filter (fun x => q x ⊆ I)).card ≤ ∑ i ∈ I, b i) :
    ∃ f : D → (Σ i, Fin (b i)), Function.Injective f ∧ ∀ x, (f x).1 ∈ q x := by
  classical
  have hh : ∀ A : Finset D, A.card ≤ (A.biUnion (fun x => slots b (q x))).card := by
    intro A
    rw [slot_union, slots_card]
    apply le_trans (Finset.card_le_card ?_) (cap (A.biUnion q))
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨x,hx,hi⟩
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun x : D => slots b (q x))).mp hh
  refine ⟨f,hf,?_⟩
  intro x
  have hx := hm x
  rcases hfx : f x with ⟨i,k⟩
  rw [hfx] at hx
  simpa [slots] using hx

variable {V : Type} [DecidableEq V]

def Deficient (q : V → Finset L) (T : Finset V) : Prop :=
  (T.biUnion q).card < T.card

def MinimalDeficient (q : V → Finset L) (T : Finset V) : Prop :=
  Deficient q T ∧ ∀ U : Finset V, U ⊂ T → ¬ Deficient q U

theorem minimalDeficient_exists (q : V → Finset L) (S : Finset V)
    (h : Deficient q S) :
    ∃ T : Finset V, T ⊆ S ∧ MinimalDeficient q T := by
  classical
  refine Finset.strongInductionOn (p := fun S =>
    Deficient q S → ∃ T : Finset V, T ⊆ S ∧ MinimalDeficient q T) S ?_ h
  intro S ih h
  by_cases hm : ∀ U : Finset V, U ⊂ S → ¬ Deficient q U
  · exact ⟨S,Finset.Subset.rfl, h, hm⟩
  · have hex : ∃ U : Finset V, U ⊂ S ∧ Deficient q U := by
      by_contra hn
      apply hm
      intro U hu hd
      exact hn ⟨U,hu,hd⟩
    obtain ⟨U,hu,hdef⟩ := hex
    obtain ⟨T,ht,hmin⟩ := ih U hu hdef
    exact ⟨T,ht.trans hu.le,hmin⟩

/-- Deleting any one member of a minimal deficient family proves unit excess. -/
theorem unitDeficiency (q : V → Finset L) (T : Finset V)
    (hm : MinimalDeficient q T) :
    (T.biUnion q).card + 1 = T.card := by
  classical
  have hd : (T.biUnion q).card < T.card := hm.1
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := hn
  have hs : T.erase x ⊂ T := Finset.erase_ssubset hx
  have hnd := hm.2 (T.erase x) hs
  have hle : (T.erase x).card ≤ ((T.erase x).biUnion q).card := by
    unfold Deficient at hnd
    omega
  have hsub : (T.erase x).biUnion q ⊆ T.biUnion q := by
    intro l hl
    obtain ⟨v,hv,hlv⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_of_mem_erase hv,hlv⟩
  have hc := Finset.card_le_card hsub
  have he := Finset.card_erase_of_mem hx
  omega

/-- No label occurs only once: otherwise deleting its unique member preserves deficiency. -/
theorem labelTwice (q : V → Finset L) (T : Finset V)
    (hm : MinimalDeficient q T) (l : L) (hl : l ∈ T.biUnion q) :
    2 ≤ (T.filter (fun x => l ∈ q x)).card := by
  classical
  by_contra hn
  have hsmall : (T.filter (fun x => l ∈ q x)).card ≤ 1 := by omega
  obtain ⟨x,hx,hlx⟩ := Finset.mem_biUnion.mp hl
  have hxf : x ∈ T.filter (fun v => l ∈ q v) := Finset.mem_filter.mpr ⟨hx,hlx⟩
  have hnot : l ∉ (T.erase x).biUnion q := by
    intro hh
    obtain ⟨y,hy,hly⟩ := Finset.mem_biUnion.mp hh
    have hyf : y ∈ T.filter (fun v => l ∈ q v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy,hly⟩
    have heq : y = x := Finset.card_le_one.mp hsmall y hyf x hxf
    exact (Finset.mem_erase.mp hy).1 heq
  have hsub : (T.erase x).biUnion q ⊆ T.biUnion q := by
    intro a ha
    obtain ⟨v,hv,hav⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_of_mem_erase hv,hav⟩
  have hproper : (T.erase x).biUnion q ⊂ T.biUnion q := by
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => hnot (he ▸ hl)⟩
  have hc := Finset.card_lt_card hproper
  have hnd := hm.2 (T.erase x) (Finset.erase_ssubset hx)
  unfold Deficient at hnd
  have he := Finset.card_erase_of_mem hx
  have hunit := unitDeficiency q T hm
  omega

/-- Explicit incidence double count. -/
theorem incidence (q : V → Finset L) (T : Finset V) :
    (∑ x ∈ T, (q x).card) =
      ∑ l ∈ T.biUnion q, (T.filter (fun x => l ∈ q x)).card := by
  classical
  calc
    (∑ x ∈ T, (q x).card) =
        ∑ x ∈ T, ∑ l ∈ T.biUnion q, (if l ∈ q x then 1 else 0 : Nat) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter]
      have he : (T.biUnion q).filter (fun l => l ∈ q x) = q x := by
        ext l
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.mpr ⟨x,hx,h⟩,h⟩⟩
      rw [he]
      simp
    _ = ∑ l ∈ T.biUnion q, ∑ x ∈ T, (if l ∈ q x then 1 else 0 : Nat) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Finset.sum_filter]
      simp

/-- Elementary monotonicity of finite sums of natural numbers. -/
theorem sumNatMono {X : Type} (s : Finset X) (f g : X → Nat)
    (h : ∀ x ∈ s, f x ≤ g x) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ s, g x := by
  classical
  refine Finset.induction_on (motive := fun t => (∀ x ∈ t, f x ≤ g x) →
    (∑ x ∈ t, f x) ≤ ∑ x ∈ t, g x) s ?_ ?_ h
  · intro _
    simp
  · intro a t ha ih ht
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (ht a (by simp)) (ih (fun x hx => ht x (by simp [hx])))

/-- The at-most-two singleton lemma for an arbitrary finite minimal family. -/
theorem atMostTwoSingletons (q : V → Finset L) (T : Finset V)
    (hm : MinimalDeficient q T)
    (hq : ∀ x ∈ T, 1 ≤ (q x).card ∧ (q x).card ≤ 2) :
    (T.filter (fun x => (q x).card = 1)).card ≤ 2 := by
  classical
  have hlo : 2 * (T.biUnion q).card ≤ ∑ x ∈ T, (q x).card := by
    rw [incidence]
    calc
      2 * (T.biUnion q).card = ∑ l ∈ T.biUnion q, (2 : Nat) := by simp [Nat.mul_comm]
      _ ≤ _ := sumNatMono _ _ _ (fun l hl => labelTwice q T hm l hl)
  have hhi : (∑ x ∈ T, (q x).card) +
      (T.filter (fun x => (q x).card = 1)).card ≤ 2*T.card := by
    have hfilter : (T.filter (fun x => (q x).card=1)).card =
        ∑ x ∈ T, (if (q x).card=1 then 1 else 0 : Nat) := by
      rw [← Finset.sum_filter]
      simp
    rw [hfilter, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ x ∈ T, (2 : Nat) := by
        apply sumNatMono
        intro x hx
        have h := hq x hx
        split <;> omega
      _ = 2*T.card := by simp [Nat.mul_comm]
  have hu := unitDeficiency q T hm
  omega

/-- At most two distinct light labels are represented. -/
theorem atMostTwoLight {M : Type} [DecidableEq M] (q : V → Finset L)
    (light : V → Finset M) (T : Finset V) (hm : MinimalDeficient q T)
    (hq : ∀ x ∈ T, 1 ≤ (q x).card ∧ (q x).card+(light x).card≤2) :
    (T.biUnion light).card ≤ 2 := by
  classical
  have hs := atMostTwoSingletons q T hm (fun x hx => by
    obtain ⟨a,b⟩ := hq x hx
    exact ⟨a,by omega⟩)
  calc
    (T.biUnion light).card ≤ ∑ x ∈ T, (light x).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ T, (if (q x).card=1 then 1 else 0 : Nat) := by
      apply sumNatMono
      intro x hx
      obtain ⟨a,b⟩ := hq x hx
      split <;> omega
    _ = (T.filter (fun x => (q x).card=1)).card := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ 2 := hs

#print axioms slots_card
#print axioms slot_union
#print axioms capacityAllocation
#print axioms minimalDeficient_exists
#print axioms unitDeficiency
#print axioms labelTwice
#print axioms incidence
#print axioms atMostTwoSingletons
#print axioms atMostTwoLight

/-- Independence in the genuine graph, not in an augmented graph. -/
def Independent (adj : V → V → Prop) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ adj x y

theorem independent_mono (adj : V → V → Prop) {s t : Finset V}
    (ht : Independent adj t) (hst : s ⊆ t) : Independent adj s := by
  intro x hx y hy hxy
  exact ht x (hst hx) y (hst hy) hxy

theorem independent_union (adj : V → V → Prop) (sym : ∀ ⦃x y : V⦄, adj x y → adj y x)
    (s t : Finset V) (hs : Independent adj s) (ht : Independent adj t)
    (hc : ∀ x ∈ s, ∀ y ∈ t, ¬ adj x y) : Independent adj (s ∪ t) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hx | hx <;>
    rcases Finset.mem_union.mp hy with hy | hy
  · exact hs x hx y hy hxy
  · exact hc x hx y hy
  · intro h
    exact hc y hy x hx (sym h)
  · exact ht x hx y hy hxy

/-- Count a pivot itself as a support, as in the original frame. -/
noncomputable def supports [Fintype L] (adj : V → V → Prop) (p : L ↪ V)
    (x : V) : Finset L := by
  classical
  exact Finset.univ.filter (fun i => x=p i ∨ adj x (p i))

theorem mem_supports [Fintype L] (adj : V → V → Prop) (p : L ↪ V)
    (x : V) (i : L) : i ∈ supports adj p x ↔ x=p i ∨ adj x (p i) := by
  classical
  simp [supports]

/-- Add representatives and all untouched pivots. The hypotheses on R
    are exactly the remaining list-selection obligation; not proved here. -/
theorem extendPivots [Fintype L] (adj : V → V → Prop) (sym : ∀ ⦃x y : V⦄, adj x y → adj y x)
    (p : L ↪ V) (T R : Finset V)
    (hp : Independent adj (Finset.univ.map p))
    (ht : Independent adj T) (hr : Independent adj R) (hd : Disjoint T R)
    (htr : ∀ x ∈ T, ∀ y ∈ R, ¬ adj x y)
    (hrs : ∀ x ∈ R, supports adj p x ⊆ T.biUnion (supports adj p))
    (hexcess : (T.biUnion (supports adj p)).card < T.card+R.card) :
    ∃ S : Finset V, Independent adj S ∧ Fintype.card L < S.card := by
  classical
  let U := T.biUnion (supports adj p)
  let W := T ∪ R
  let P := (Finset.univ \ U).map p
  have hw : Independent adj W := independent_union adj sym T R ht hr htr
  have hws : ∀ x ∈ W, supports adj p x ⊆ U := by
    intro x hx i hi
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_biUnion.mpr ⟨x,hx,hi⟩
    · exact hrs x hx hi
  have hps : P ⊆ Finset.univ.map p := by
    intro x hx
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩
  have hpi : Independent adj P := independent_mono adj hp hps
  have hwp : ∀ x ∈ W, ∀ y ∈ P, ¬ adj x y := by
    intro x hx y hy ha
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hy
    have hn : i ∉ U := (Finset.mem_sdiff.mp hi).2
    exact hn (hws x hx ((mem_supports adj p x i).mpr (Or.inr (he.symm ▸ ha))))
  have hdis : Disjoint W P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hy
    have hn : i ∉ U := (Finset.mem_sdiff.mp hi).2
    exact hn (hws x hx ((mem_supports adj p x i).mpr (Or.inl he.symm)))
  have hW : W.card = T.card + R.card := Finset.card_union_of_disjoint hd
  have hP : P.card = Fintype.card L - U.card := by
    change ((Finset.univ \ U).map p).card = _
    rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
  have hU : U.card ≤ Fintype.card L := by
    simpa using Finset.card_le_card (Finset.subset_univ U)
  refine ⟨W ∪ P, independent_union adj sym W P hw hpi hwp,?_⟩
  rw [Finset.card_union_of_disjoint hdis,hW,hP]
  change U.card < T.card + R.card at hexcess
  omega

#print axioms independent_union
#print axioms mem_supports
#print axioms extendPivots


/-- Failure of a restricted (e.g. low-miss) assignment exposes a Hall cut. -/
theorem capacityObstruction [Fintype D] (b : L → Nat) (q : D → Finset L)
    (h : ¬ ∃ f : D → (Σ i, Fin (b i)), Function.Injective f ∧ ∀ x, (f x).1 ∈ q x) :
    ∃ I : Finset L, (∑ i ∈ I, b i) <
      ((Finset.univ : Finset D).filter (fun x => q x ⊆ I)).card := by
  classical
  by_contra hn
  apply h
  apply capacityAllocation b q
  intro I
  exact Nat.le_of_not_gt (fun hc => hn ⟨I,hc⟩)

#print axioms capacityObstruction

end V56

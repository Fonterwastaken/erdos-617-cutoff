import GraphExchange
open Finset
namespace V66
set_option linter.unusedSectionVars false
variable {L V : Type} [DecidableEq L] [DecidableEq V] [Fintype L] [Fintype V]

noncomputable def residual (adj : V → V → Prop) (T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v∉T ∧ ∀ x∈T, ¬ adj x v)

theorem mem_residual (adj : V → V → Prop) (T : Finset V) (v : V) :
    v∈residual adj T ↔ v∉T ∧ ∀ x∈T, ¬ adj x v := by
  classical
  simp [residual]

def active (U : Finset L) : Finset L := Finset.univ \ U

/-- All untouched pivots survive deletion of the closed neighbourhood of T. -/
theorem untouchedSurvive (adj : V → V → Prop) (p : L ↪ V)
    (T : Finset V) (U : Finset L)
    (hts : ∀ x∈T, V56.supports adj p x⊆U) :
    (active U).map p ⊆ residual adj T := by
  intro v hv
  obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hv
  subst v
  have hn : i∉U := (Finset.mem_sdiff.mp hi).2
  apply (mem_residual adj T (p i)).mpr
  constructor
  · intro hx
    exact hn (hts (p i) hx ((V56.mem_supports adj p (p i) i).mpr (Or.inl rfl)))
  · intro x hx ha
    exact hn (hts x hx ((V56.mem_supports adj p x i).mpr (Or.inr ha)))

/-- A support-tight independent set leaves at least one active support
    for every surviving vertex. This is the key bounded-double invariant. -/
theorem survivingSupport (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (T : Finset V) (U : Finset L)
    (ht : V56.Independent adj T)
    (hts : ∀ x∈T, V56.supports adj p x⊆U) (htight : U.card=T.card)
    (v : V) (hv : v∈residual adj T) :
    (V56.supports adj p v \ U).Nonempty := by
  classical
  obtain ⟨hvd,hvc⟩ := (mem_residual adj T v).mp hv
  by_contra hn
  have hsub : V56.supports adj p v⊆U := by
    intro i hi
    by_contra hni
    exact hn ⟨i,Finset.mem_sdiff.mpr ⟨hi,hni⟩⟩
  have hdis : Disjoint T ({v}:Finset V) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxv
    have he := Finset.mem_singleton.mp hxv
    subst x
    exact hvd hx
  have htr : ∀ x∈T, ∀ y∈({v}:Finset V), ¬adj x y := by
    intro x hx y hy
    have he := Finset.mem_singleton.mp hy
    subst y
    exact hvc x hx
  have hrs : ∀ y∈({v}:Finset V), V56.supports adj p y⊆U := by
    intro y hy
    have he := Finset.mem_singleton.mp hy
    subst y
    exact hsub
  have hh := V65.noExtension adj sym p hp hmax T {v} U ht
    (V65.singletonIndependent adj v) hdis htr hts hrs
  rw [Finset.card_singleton,htight] at hh
  omega

theorem residualRank (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x)
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (T S : Finset V) (ht : V56.Independent adj T)
    (hs : V56.Independent adj S) (hsub : S⊆residual adj T) :
    S.card≤Fintype.card L-T.card := by
  have hdis : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro v hv hvs
    exact ((mem_residual adj T v).mp (hsub hvs)).1 hv
  have hc : ∀ x∈T, ∀ y∈S, ¬adj x y := by
    intro x hx y hy
    exact ((mem_residual adj T y).mp (hsub hy)).2 x hx
  have hu := V56.independent_union adj sym T S ht hs hc
  have hh := hmax (T∪S) hu
  rw [Finset.card_union_of_disjoint hdis] at hh
  omega

theorem trimContaining {A : Type} [DecidableEq A] (P Q : Finset A) (n : Nat)
    (hPQ : P⊆Q) (hP : P.card≤n) (hQ : n≤Q.card) :
    ∃ X : Finset A, P⊆X ∧ X⊆Q ∧ X.card=n := by
  classical
  have hc := Finset.card_sdiff_of_subset hPQ
  have hle : n-P.card≤(Q\P).card := by omega
  obtain ⟨Y,hY,hcard⟩ := Finset.exists_subset_card_eq hle
  have hd : Disjoint P Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp (hY hy)).2 hx
  refine ⟨P∪Y,?_,?_,?_⟩
  · intro x hx
    exact Finset.mem_union.mpr (Or.inl hx)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hPQ hx
    · exact (Finset.mem_sdiff.mp (hY hx)).1
  · rw [Finset.card_union_of_disjoint hd,hcard]
    omega

noncomputable def doubles (adj : V → V → Prop) (p : L ↪ V)
    (X : Finset V) (U : Finset L) : Finset V := by
  classical
  exact X.filter (fun v => (V56.supports adj p v\U).card=2)

theorem doublesMonotone (adj : V → V → Prop) (p : L ↪ V)
    (X : Finset V) (U : Finset L)
    (htwo : ∀ v : V, (V56.supports adj p v).card≤2) :
    doubles adj p X U ⊆ doubles adj p (Finset.univ : Finset V) ∅ := by
  classical
  intro v hv
  have hv' := Finset.mem_filter.mp hv
  have hcard : (V56.supports adj p v\U).card=2 := hv'.2
  have hc := Finset.card_le_card (Finset.sdiff_subset : V56.supports adj p v\U⊆V56.supports adj p v)
  have hupper := htwo v
  have he : (V56.supports adj p v).card=2 := by omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  simpa only [Finset.sdiff_empty] using he

/-- Construct the smaller, exactly sized, two-supported frame with the
    remaining pivots. No new double vertices are introduced. -/
theorem tightDeletion (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (T : Finset V) (U : Finset L) (r : Nat) (hr : 1≤r)
    (ht : V56.Independent adj T)
    (hts : ∀ x∈T, V56.supports adj p x⊆U) (htight : U.card=T.card)
    (htwo : ∀ v : V, (V56.supports adj p v).card≤2)
    (hD : (doubles adj p (Finset.univ : Finset V) ∅).card≤r)
    (hsize : (Fintype.card L-T.card)*r+1≤(residual adj T).card) :
    ∃ X : Finset V, X⊆residual adj T ∧ (active U).map p⊆X ∧
      X.card=(active U).card*r+1 ∧
      (∀ S : Finset V, S⊆X → V56.Independent adj S → S.card≤(active U).card) ∧
      (∀ v∈X, 1≤(V56.supports adj p v\U).card ∧ (V56.supports adj p v\U).card≤2) ∧
      (doubles adj p X U).card≤r := by
  classical
  have ha : (active U).card=Fintype.card L-T.card := by
    unfold active
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ,htight]
  have hP : ((active U).map p).card≤(active U).card*r+1 := by
    rw [Finset.card_map]
    have hh := Nat.mul_le_mul_left (active U).card hr
    omega
  have hQ : (active U).card*r+1≤(residual adj T).card := by rw [ha]; exact hsize
  obtain ⟨X,hXP,hX,hXsize⟩ := trimContaining ((active U).map p)
    (residual adj T) ((active U).card*r+1) (untouchedSurvive adj p T U hts) hP hQ
  refine ⟨X,hX,hXP,hXsize,?_,?_,?_⟩
  · intro S hSX hS
    rw [ha]
    exact residualRank adj sym hmax T S ht hS (hSX.trans hX)
  · intro v hv
    have hne := survivingSupport adj sym p hp hmax T U ht hts htight v (hX hv)
    have hle := Finset.card_le_card (Finset.sdiff_subset : V56.supports adj p v\U⊆V56.supports adj p v)
    exact ⟨Finset.card_pos.mpr hne,hle.trans (htwo v)⟩
  · exact (Finset.card_le_card (doublesMonotone adj p X U htwo)).trans hD

/-- The arithmetic required to make the residual large enough. -/
theorem sizeAfterDeletion (h r t n c z : Nat)
    (hn : n=h*r+1) (ht : t≤h) (hc : c≤t*r) (hz : z+c=n) :
    (h-t)*r+1≤z := by
  have he : (h-t)*r+t*r=h*r := by
    rw [← Nat.add_mul,Nat.sub_add_cancel ht]
  omega

#print axioms mem_residual
#print axioms untouchedSurvive
#print axioms survivingSupport
#print axioms residualRank
#print axioms trimContaining
#print axioms doublesMonotone
#print axioms tightDeletion
#print axioms sizeAfterDeletion
end V66

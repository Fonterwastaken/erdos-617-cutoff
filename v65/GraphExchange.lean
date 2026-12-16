import BlockAugment
import Component
open Finset
namespace V65
set_option linter.unusedSectionVars false
variable {L V : Type} [DecidableEq L] [DecidableEq V] [Fintype L] [Fintype V]

/-- Every independent set fits within the union of its actual pivot supports. -/
theorem supportBound (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card ≤ Fintype.card L)
    (T : Finset V) (U : Finset L)
    (ht : V56.Independent adj T)
    (hs : ∀ x ∈ T, V56.supports adj p x ⊆ U) : T.card≤U.card := by
  classical
  by_contra hn
  have he : U.card<T.card+(∅ : Finset V).card := by simp; omega
  obtain ⟨S,hS,hbig⟩ := V57.extendWithBlock adj sym p T ∅ U hp ht
    (by simp [V56.Independent]) (by simp) (by simp) hs (by simp) he
  exact (not_lt_of_ge (hmax S hS)) hbig

theorem noExtension (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (T R : Finset V) (U : Finset L)
    (ht : V56.Independent adj T) (hr : V56.Independent adj R) (hd : Disjoint T R)
    (htr : ∀ x ∈ T, ∀ y ∈ R, ¬ adj x y)
    (hts : ∀ x ∈ T, V56.supports adj p x ⊆ U)
    (hrs : ∀ x ∈ R, V56.supports adj p x ⊆ U) :
    T.card+R.card≤U.card := by
  by_contra hn
  obtain ⟨S,hS,hbig⟩ := V57.extendWithBlock adj sym p T R U hp ht hr hd htr hts hrs
    (lt_of_not_ge hn)
  exact (not_lt_of_ge (hmax S hS)) hbig

theorem singletonIndependent (adj : V → V → Prop) (x : V) :
    V56.Independent adj ({x} : Finset V) := by
  intro u hu v hv hne
  have he : u=v := (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm
  exact False.elim (hne he)

theorem pairIndependent (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (x y : V) (hn : ¬ adj x y) :
    V56.Independent adj ({x,y} : Finset V) := by
  intro u hu v hv hne
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · subst u; subst v; exact False.elim (hne rfl)
  · subst u; subst v; exact hn
  · subst u; subst v; exact fun h => hn (sym h)
  · subst u; subst v; exact False.elim (hne rfl)

noncomputable def privateVertices (adj : V → V → Prop) (p : L ↪ V) (j : L) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => V56.supports adj p x = ({j} : Finset L))

theorem mem_private (adj : V → V → Prop) (p : L ↪ V) (j : L) (x : V) :
    x∈privateVertices adj p j ↔ V56.supports adj p x=({j} : Finset L) := by
  classical
  simp [privateVertices]

/-- The private cliques are derived, not postulated. -/
theorem privateClique (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (j : L) : V59.Clique adj (privateVertices adj p j) := by
  classical
  intro x hx y hy hne
  by_contra hn
  have hxs := (mem_privateVertices adj p j x).mp hx
  have hys := (mem_privateVertices adj p j y).mp hy
  have hs : ∀ v ∈ ({x,y}:Finset V), V56.supports adj p v⊆({j}:Finset L) := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with hv|hv
    · subst v; rw [hxs]
    · subst v; rw [hys]
  have hh := supportBound adj sym p hp hmax {x,y} {j} (pairIndependent adj sym x y hn) hs
  have htwo : ({x,y}:Finset V).card=2 := by simp [hne]
  rw [htwo,Finset.card_singleton] at hh
  omega

/-- A common missed list of actual private vertices. The disjointness
    condition is automatic in the routing application (different owner). -/
noncomputable def missed (adj : V → V → Prop) (p : L ↪ V)
    (T : Finset V) (j : L) : Finset V := by
  classical
  exact (privateVertices adj p j).filter (fun x => x∉T ∧ ∀ y∈T, ¬ adj y x)

theorem mem_missed (adj : V → V → Prop) (p : L ↪ V)
    (T : Finset V) (j : L) (x : V) :
    x∈missed adj p T j ↔
      V56.supports adj p x=({j}:Finset L) ∧ x∉T ∧ ∀ y∈T, ¬ adj y x := by
  classical
  rw [missed,Finset.mem_filter,mem_private]

theorem oneListEmpty (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (T : Finset V) (U : Finset L) (j : L) (hj : j∈U)
    (ht : V56.Independent adj T)
    (hts : ∀ x∈T, V56.supports adj p x⊆U)
    (hcard : U.card≤T.card) : missed adj p T j=∅ := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hs,hd,hcross⟩ := (mem_missed adj p T j x).mp hx
    have hdis : Disjoint T ({x}:Finset V) := by
      apply Finset.disjoint_left.mpr
      intro v hv hxv
      exact hd ((Finset.mem_singleton.mp hxv) ▸ hv)
    have htr : ∀ u∈T, ∀ v∈({x}:Finset V), ¬ adj u v := by
      intro u hu v hv
      have he := Finset.mem_singleton.mp hv
      subst v
      exact hcross u hu
    have hrs : ∀ v∈({x}:Finset V), V56.supports adj p v⊆U := by
      intro v hv
      have he := Finset.mem_singleton.mp hv
      subst v
      rw [hs]
      exact Finset.singleton_subset_iff.mpr hj
    have hh := noExtension adj sym p hp hmax T {x} U ht
      (singletonIndependent adj x) hdis htr hts hrs
    simp only [Finset.card_singleton] at hh
    exact False.elim (by omega)
  · intro hx
    simp at hx

/-- All two-list pairs are actual edges when two additional representatives
    would exceed the available pivot count. -/
theorem twoListsJoined (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (T : Finset V) (U : Finset L) (j k : L)
    (hj : j∈U) (hk : k∈U) (hjk : j≠k)
    (ht : V56.Independent adj T)
    (hts : ∀ x∈T, V56.supports adj p x⊆U)
    (hcard : U.card≤T.card+1) :
    ∀ x∈missed adj p T j, ∀ y∈missed adj p T k, adj x y := by
  classical
  intro x hx y hy
  obtain ⟨hxs,hxd,hxc⟩ := (mem_missed adj p T j x).mp hx
  obtain ⟨hys,hyd,hyc⟩ := (mem_missed adj p T k y).mp hy
  have hxy : x≠y := by
    intro he
    have hm : j∈V56.supports adj p x := by rw [hxs]; simp
    rw [he,hys] at hm
    exact hjk (Finset.mem_singleton.mp hm)
  by_contra hn
  have hdis : Disjoint T ({x,y}:Finset V) := by
    apply Finset.disjoint_left.mpr
    intro v hv hvr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hvr
    rcases hvr with he|he
    · subst v; exact hxd hv
    · subst v; exact hyd hv
  have htr : ∀ u∈T, ∀ v∈({x,y}:Finset V), ¬ adj u v := by
    intro u hu v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with he|he
    · subst v; exact hxc u hu
    · subst v; exact hyc u hu
  have hrs : ∀ v∈({x,y}:Finset V), V56.supports adj p v⊆U := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with he|he
    · subst v; rw [hxs]; exact Finset.singleton_subset_iff.mpr hj
    · subst v; rw [hys]; exact Finset.singleton_subset_iff.mpr hk
  have hh := noExtension adj sym p hp hmax T {x,y} U ht
    (pairIndependent adj sym x y hn) hdis htr hts hrs
  have htwo : ({x,y}:Finset V).card=2 := by simp [hxy]
  rw [htwo] at hh
  omega

/-- The complete-join theorem bounds the product by the true cross-edge
    count, without a numerical approximation. -/
theorem productOfMissed (adj : V → V → Prop)
    (A B : Finset V)
    (hjoin : ∀ x∈A, ∀ y∈B, adj x y) :
    A.card*B.card=(V59.crossEdges adj A B).card := by
  classical
  have he : V59.crossEdges adj A B=A ×ˢ B := by
    ext xy
    simp only [V59.crossEdges,Finset.mem_filter,Finset.mem_product]
    exact ⟨fun h=>h.1,fun h=>⟨h,hjoin xy.1 h.1 xy.2 h.2⟩⟩
  rw [he,Finset.card_product]

theorem routeSmall (x y P Q E : Nat) (h : x*y≤E) (hE : E≤P*Q) :
    x≤P ∨ y≤Q := by
  by_contra hn
  have hx : P<x := by omega
  have hy : Q<y := by omega
  have h1 := Nat.mul_le_mul (show P+1≤x by omega) (show Q+1≤y by omega)
  have he : (P+1)*(Q+1)>P*Q := by
    rw [Nat.add_mul,Nat.mul_add]
    omega
  omega

/-- The shifted private-miss product follows from the actual complete
    join and the hereditary quota on two private cliques and one double. -/
theorem shiftedQuota (r a b x y c : Int)
    (hjoin : x*y≤c)
    (hquota : (r-1)*(r-a-b+1)≤(r-a)*(r-b)-c+x+y) :
    (x-1)*(y-1)≤(a-1)*(b-1)+1 := by nlinarith

#print axioms supportBound
#print axioms noExtension
#print axioms singletonIndependent
#print axioms pairIndependent
#print axioms mem_private
#print axioms privateClique
#print axioms mem_missed
#print axioms oneListEmpty
#print axioms twoListsJoined
#print axioms productOfMissed
#print axioms routeSmall
#print axioms shiftedQuota
end V65

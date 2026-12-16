import TightDeletion
open Finset
namespace V67
set_option linter.unusedSectionVars false
variable {L V : Type} [DecidableEq L] [DecidableEq V] [Fintype L] [Fintype V]

/-- Every residual set supported in U has independence at most |U|-|T|. -/
theorem localResidualRank (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (T Q : Finset V) (U : Finset L)
    (ht : V56.Independent adj T) (hq : V56.Independent adj Q)
    (hT : ∀ x∈T, V56.supports adj p x⊆U)
    (hQ : ∀ x∈Q, V56.supports adj p x⊆U)
    (hres : Q⊆V66.residual adj T) :
    Q.card≤U.card-T.card := by
  have hd : Disjoint T Q := Finset.disjoint_left.mpr (fun x hx hy =>
    ((V66.mem_residual adj T x).mp (hres hy)).1 hx)
  have hc : ∀ x∈T, ∀ y∈Q, ¬ adj x y := by
    intro x hx y hy
    exact ((V66.mem_residual adj T y).mp (hres hy)).2 x hx
  have hh := V65.noExtension adj sym p hp hmax T Q U ht hq hd hc hT hQ
  omega

/-- With one unit of support slack, the entire residual block, including
    surviving doubles, is a genuine clique. -/
theorem slackOneClique (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (T Q : Finset V) (U : Finset L)
    (ht : V56.Independent adj T)
    (hT : ∀ x∈T, V56.supports adj p x⊆U)
    (hQ : ∀ x∈Q, V56.supports adj p x⊆U)
    (hres : Q⊆V66.residual adj T) (hslack : U.card≤T.card+1) :
    V59.Clique adj Q := by
  classical
  intro x hx y hy hne
  by_contra hn
  have hsub : ({x,y}:Finset V)⊆Q := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with hz|hz
    · simpa only [hz] using hx
    · simpa only [hz] using hy
  have hh := localResidualRank adj sym p hp hmax T {x,y} U ht
    (V65.pairIndependent adj sym x y hn) hT
    (fun z hz => hQ z (hsub hz)) (hsub.trans hres)
  have htwo : ({x,y}:Finset V).card=2 := by simp [hne]
  rw [htwo] at hh
  omega

/-- A support-tight set padded with untouched original pivots. Minimal
    rank is used only via its explicit V66 residual-cardinality consequence. -/
theorem paddedCut (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (r : Nat) (T Q : Finset V) (I J : Finset L)
    (ht : V56.Independent adj T) (hne : T.Nonempty)
    (hIJ : Disjoint I J) (htight : T.card=I.card)
    (hT : ∀ x∈T, V56.supports adj p x⊆I)
    (hQ : ∀ x∈Q, V56.supports adj p x⊆I∪J)
    (hres : Q⊆V66.residual adj T)
    (hmin : ∀ (S : Finset V) (W : Finset L), S.Nonempty →
      V56.Independent adj S → (∀ x∈S, V56.supports adj p x⊆W) →
      S.card=W.card → (V66.residual adj S).card≤(Fintype.card L-S.card)*r) :
    Q.card≤J.card*r := by
  classical
  let U := I∪J
  let P := (Finset.univ \ U).map p
  let W := (Finset.univ : Finset L) \ J
  have hPsub : P⊆Finset.univ.map p := by
    intro x hx
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩
  have hPi := V56.independent_mono adj hp hPsub
  have hTP : ∀ x∈T, ∀ y∈P, ¬ adj x y := by
    intro x hx y hy ha
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hy
    subst y
    have hn := (Finset.mem_sdiff.mp hi).2
    exact hn (Finset.mem_union.mpr (Or.inl (hT x hx
      ((V56.mem_supports adj p x i).mpr (Or.inr ha)))))
  have hd : Disjoint T P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hy
    subst x
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union.mpr (Or.inl
      (hT (p i) hx ((V56.mem_supports adj p (p i) i).mpr (Or.inl rfl)))))
  have hS := V56.independent_union adj sym T P ht hPi hTP
  have hsupp : ∀ x∈T∪P, V56.supports adj p x⊆W := by
    intro x hx j hj
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hjJ
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (Finset.disjoint_left.mp hIJ) (hT x hx hj) hjJ
    · obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hx
      subst x
      have hij : i≠j := by
        intro heq
        subst j
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union.mpr (Or.inr hjJ))
      rcases (V56.mem_supports adj p (p i) j).mp hj with heq|ha
      · exact hij (p.injective heq)
      · exact hp (p i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
          (p j) (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
          (fun heq => hij (p.injective heq)) ha
  have hUcard : U.card=I.card+J.card := Finset.card_union_of_disjoint hIJ
  have hUle : U.card≤Fintype.card L := by
    simpa using Finset.card_le_card (Finset.subset_univ U)
  have hPcard : P.card=Fintype.card L-U.card := by
    change ((Finset.univ \ U).map p).card=_
    rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ]
  have hWcard : W.card=Fintype.card L-J.card := by
    change ((Finset.univ : Finset L) \ J).card=_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J),Finset.card_univ]
  have hScard : (T∪P).card=W.card := by
    rw [Finset.card_union_of_disjoint hd,hPcard,hWcard,htight,hUcard]
    omega
  have hSnon : (T∪P).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,Finset.mem_union.mpr (Or.inl hx)⟩
  have hQr : Q⊆V66.residual adj (T∪P) := by
    intro x hx
    obtain ⟨hxT,hxadj⟩ := (V66.mem_residual adj T x).mp (hres hx)
    apply (V66.mem_residual adj (T∪P) x).mpr
    constructor
    · intro hxS
      rcases Finset.mem_union.mp hxS with hxS|hxS
      · exact hxT hxS
      · obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hxS
        exact (Finset.mem_sdiff.mp hi).2 (hQ x hx
          ((V56.mem_supports adj p x i).mpr (Or.inl he.symm)))
    · intro y hy ha
      rcases Finset.mem_union.mp hy with hy|hy
      · exact hxadj y hy ha
      · obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hy
        subst y
        exact (Finset.mem_sdiff.mp hi).2 (hQ x hx
          ((V56.mem_supports adj p x i).mpr (Or.inr (sym ha))))
  have hh := (Finset.card_le_card hQr).trans (hmin (T∪P) W hSnon hS hsupp hScard)
  have he : Fintype.card L-(T∪P).card=J.card := by
    rw [hScard,hWcard]
    have hj : J.card≤Fintype.card L := by
      simpa using Finset.card_le_card (Finset.subset_univ J)
    omega
  simpa only [he] using hh

/-- Exact arithmetic of the cut's surviving internal and boundary vertices. -/
theorem cutDebt (r k b d missed contacts pool : Int)
    (hsize : pool+contacts=r*k-b+d+missed) (hcap : pool≤r*k) :
    missed≤b-d+contacts := by linarith

theorem strictCutDebt (r k b d missed contacts pool : Int)
    (hsize : pool+contacts=r*k-b+d+missed) (hcap : pool<r*k) :
    missed≤b-d+contacts-1 := by omega

/-- Combine the rank-two clique cap with the parallel-group quota.
    The input hdegrees is the sum of complement degrees on the doubles. -/
theorem jointGroupBudget (r a b w miss cross inner delta : Int)
    (hq : (r-1)*(r-a-b+w)≤(r-a)*(r-b)-cross+miss+inner)
    (hdegrees : miss+2*inner+delta=(r-1)*w) :
    cross+inner+delta≤(a-1)*(b-1)+(r-1) := by
  have hh := V57.pairDebt r a b w miss cross inner hq
  linarith

#print axioms localResidualRank
#print axioms slackOneClique
#print axioms paddedCut
#print axioms cutDebt
#print axioms strictCutDebt
#print axioms jointGroupBudget
end V67

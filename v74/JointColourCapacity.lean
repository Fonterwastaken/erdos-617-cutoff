import ColourIncidence
open Finset
open scoped BigOperators
namespace V74
set_option linter.unusedSectionVars false
variable {V K : Type} [DecidableEq V] [DecidableEq K]

/-- Every independent set in any actual colour has size at most r. -/
theorem colourCap (paint : V→V→K) (r : Nat) (k : K)
    (hcap : ∀ S : Finset V, S.card=r+1 → ∀ l : K,
      ∃ a∈S, ∃ b∈S, a≠b ∧ paint a b=l)
    (S : Finset V) (hs : V56.Independent (fun x y=>paint x y=k) S) :
    S.card≤r := by
  by_contra hn
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (show r+1≤S.card by omega)
  obtain ⟨a,ha,b,hb,hab,he⟩ := hcap T hT k
  exact hs a (hTS ha) b (hTS hb) hab he

/-- An outside independent family missing colour k into an anchor set
    spends the remaining independence capacity of that colour. -/
theorem commonMissRank (paint : V→V→K) (r : Nat) (k : K)
    (sym : ∀ a b, paint a b=paint b a)
    (hcap : ∀ S : Finset V, S.card=r+1 → ∀ l : K,
      ∃ a∈S, ∃ b∈S, a≠b ∧ paint a b=l)
    (A W : Finset V) (hd : Disjoint A W)
    (ha : V56.Independent (fun x y=>paint x y=k) A)
    (hw : V56.Independent (fun x y=>paint x y=k) W)
    (hmiss : ∀ x∈W, ∀ y∈A, paint x y≠k) :
    A.card+W.card≤r := by
  have hc : ∀ x∈A, ∀ y∈W, ¬paint x y=k := by
    intro x hx y hy he
    exact hmiss y hy x hx ((sym y x).trans he)
  have hu := V56.independent_union (fun x y=>paint x y=k)
    (fun {x y} he => (sym y x).trans he) A W ha hw hc
  have h := colourCap paint r k hcap (A∪W) hu
  rwa [Finset.card_union_of_disjoint hd] at h

/-- Exact Hall-type inequality for each individual foreign colour and
    arbitrary subfamily T of one anchor. No matching theorem is assumed. -/
theorem anchorHall (paint : V→V→K) (r : Nat) (own k : K)
    (sym : ∀ a b, paint a b=paint b a)
    (hcap : ∀ S : Finset V, S.card=r+1 → ∀ l : K,
      ∃ a∈S, ∃ b∈S, a≠b ∧ paint a b=l)
    (A B T W : Finset V) (hAB : Disjoint A B)
    (hWA : Disjoint W A) (hWB : Disjoint W B)
    (ha : V59.Clique (fun x y=>paint x y=own) A)
    (hb : V59.Clique (fun x y=>paint x y=own) B)
    (hk : k≠own) (hT : T⊆A)
    (hw : V56.Independent (fun x y=>paint x y=k) W)
    (hmA : ∀ x∈W, ∀ y∈A, paint x y≠k)
    (hmB : ∀ x∈W, ∀ y∈B, paint x y≠k) :
    T.card+B.card+W.card≤r+
      (B.filter (fun y=>∃ x∈T,paint x y=k)).card := by
  classical
  let N := B.filter (fun y=>∃ x∈T,paint x y=k)
  let U := B\N
  have hN : N⊆B := Finset.filter_subset _ _
  have hUB : U⊆B := Finset.sdiff_subset
  have hTU : Disjoint T U := Finset.disjoint_left.mpr
    (fun x hx hy=>(Finset.disjoint_left.mp hAB) (hT hx) (hUB hy))
  have hiT : V56.Independent (fun x y=>paint x y=k) T := by
    intro x hx y hy hne h
    exact hk (h.symm.trans (ha x (hT hx) y (hT hy) hne))
  have hiU : V56.Independent (fun x y=>paint x y=k) U := by
    intro x hx y hy hne h
    exact hk (h.symm.trans (hb x (hUB hx) y (hUB hy) hne))
  have hcross : ∀ x∈T, ∀ y∈U, ¬paint x y=k := by
    intro x hx y hy he
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hUB hy,⟨x,hx,he⟩⟩)
  have hi := V56.independent_union (fun x y=>paint x y=k)
    (fun {x y} he=>(sym y x).trans he) T U hiT hiU hcross
  have hd : Disjoint (T∪U) W := by
    apply Finset.disjoint_left.mpr
    intro x hx hxW
    rcases Finset.mem_union.mp hx with ht|hu
    · exact (Finset.disjoint_left.mp hWA) hxW (hT ht)
    · exact (Finset.disjoint_left.mp hWB) hxW (hUB hu)
  have hmiss : ∀ x∈W, ∀ y∈T∪U, paint x y≠k := by
    intro x hx y hy
    rcases Finset.mem_union.mp hy with ht|hu
    · exact hmA x hx y (hT ht)
    · exact hmB x hx y (hUB hu)
  have hh := commonMissRank paint r k sym hcap (T∪U) W hd hi hw hmiss
  rw [Finset.card_union_of_disjoint hTU] at hh
  have hcard : U.card+N.card=B.card := by
    change (B\N).card+N.card=B.card
    rw [Finset.card_sdiff_of_subset hN]
    have hn := Finset.card_le_card hN
    omega
  change T.card+B.card+W.card≤r+N.card
  omega

/-- A common missing colour at one exterior vertex implies the complete
    Hall condition between two deficit-one cliques. -/
theorem deficitOneHall (paint : V→V→K) (r : Nat) (own k : K)
    (sym : ∀ a b, paint a b=paint b a)
    (hcap : ∀ S : Finset V, S.card=r+1 → ∀ l : K,
      ∃ a∈S, ∃ b∈S, a≠b ∧ paint a b=l)
    (A B T : Finset V) (x : V)
    (hAB : Disjoint A B) (hxA : x∉A) (hxB : x∉B)
    (ha : V59.Clique (fun x y=>paint x y=own) A)
    (hb : V59.Clique (fun x y=>paint x y=own) B)
    (hk : k≠own) (hT : T⊆A) (hB : B.card+1=r)
    (hmA : ∀ y∈A, paint x y≠k) (hmB : ∀ y∈B, paint x y≠k) :
    T.card≤(B.filter (fun y=>∃ z∈T,paint z y=k)).card := by
  classical
  have hdA : Disjoint ({x}:Finset V) A := by simpa using hxA
  have hdB : Disjoint ({x}:Finset V) B := by simpa using hxB
  have h := anchorHall paint r own k sym hcap A B T {x} hAB hdA hdB ha hb hk hT
    (by intro a ha b hb hn; have ea := Finset.mem_singleton.mp ha; have eb := Finset.mem_singleton.mp hb; exact False.elim (hn (ea.trans eb.symm)))
    (by intro y hy z hz; have e := Finset.mem_singleton.mp hy; subst y; exact hmA z hz)
    (by intro y hy z hz; have e := Finset.mem_singleton.mp hy; subst y; exact hmB z hz)
  rw [Finset.card_singleton] at h
  omega

/-- Sum of available independent-set slack across foreign colours.
    Integer subtraction is deliberate: no saturating Nat subtraction. -/
theorem slackBudget {I : Type} [DecidableEq I] (J : Finset I)
    (nA nB r E : Int) (s e : I→Int)
    (hpalette : (J.card:Int)=r-1)
    (hcost : ∑ k∈J,e k=nA*nB-E)
    (hslack : ∀ k∈J,s k≤r-nA-nB+e k) :
    ∑ k∈J,s k≤(r-1)+(r-nA-1)*(r-nB-1)-E := by
  classical
  have hm (U : Finset I) (hU : ∀ k∈U,s k≤r-nA-nB+e k) :
      ∑ k∈U,s k≤∑ k∈U,(r-nA-nB+e k) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert k U hk ih =>
      rw [Finset.sum_insert hk,Finset.sum_insert hk]
      have hh := ih (fun i hi=>hU i (Finset.mem_insert_of_mem hi))
      have hk' := hU k (Finset.mem_insert_self _ _)
      omega
  have hh := hm J hslack
  rw [Finset.sum_add_distrib,Finset.sum_const,hcost] at hh
  simp only [nsmul_eq_mul] at hh
  rw [hpalette] at hh
  nlinarith

/-- Weighted Cauchy step, stated as a division-free local square.
    Summation gives the joint moment inequality. -/
theorem weightedSquare (s n p M S : Int)
    (hs : 0≤s) (_hn : 0≤n) (hp : n*n≤s*(p+n)) (hpair : 0≤p+n) :
    2*S*M*n≤S*S*(p+n)+M*M*s := by
  by_cases hz : s=0
  · have hn0 : n=0 := by rw [hz,zero_mul] at hp; nlinarith
    have hprod := mul_nonneg (sq_nonneg S) hpair
    rw [hn0,hz] at *
    nlinarith
  · have hpos : 0<s := by omega
    have ha := mul_nonneg (sq_nonneg S) (show 0≤s*(p+n)-n*n by omega)
    have hb := sq_nonneg (S*n-M*s)
    have hc : 0≤s*(S*S*(p+n)+M*M*s-2*S*M*n) := by nlinarith
    by_contra hnneg
    have hneg := mul_neg_of_pos_of_neg hpos (show S*S*(p+n)+M*M*s-2*S*M*n<0 by omega)
    omega


/-- Three-anchor composition constraint. If b and c both have no k-edge
    into A except possibly to a, an exterior x missing k into A,b,c
    forces the edge b,c to have colour k. -/
theorem triangleForce (paint : V→V→K) (r : Nat) (k : K)
    (sym : ∀ a b, paint a b=paint b a)
    (hcap : ∀ S : Finset V, S.card=r+1 → ∀ l : K,
      ∃ a∈S, ∃ b∈S, a≠b ∧ paint a b=l)
    (A : Finset V) (a b c x : V) (ha : a∈A) (hsize : A.card+1=r)
    (hA : V56.Independent (fun u v=>paint u v=k) A)
    (hb : b∉A) (hc : c∉A) (hx : x∉A)
    (hbc : b≠c) (hxb : x≠b) (hxc : x≠c)
    (hmb : ∀ z∈A.erase a, paint b z≠k)
    (hmc : ∀ z∈A.erase a, paint c z≠k)
    (hmx : ∀ z∈A, paint x z≠k)
    (hxbk : paint x b≠k) (hxck : paint x c≠k) :
    paint b c=k := by
  classical
  by_contra hn
  let U := insert x (A.erase a)
  have hxn : x∉A.erase a := fun h=>hx (Finset.mem_of_mem_erase h)
  have hUcard : U.card=A.card := by
    change (insert x (A.erase a)).card=_
    rw [Finset.card_insert_of_notMem hxn,Finset.card_erase_of_mem ha]
    have hpos : 0<A.card := Finset.card_pos.mpr ⟨a,ha⟩
    omega
  have hiU : V56.Independent (fun u v=>paint u v=k) U := by
    intro u hu v hv hne h
    rcases Finset.mem_insert.mp hu with e|hu <;> rcases Finset.mem_insert.mp hv with f|hv
    · subst u; subst v; exact hne rfl
    · subst u; exact hmx v (Finset.mem_of_mem_erase hv) h
    · subst v; exact hmx u (Finset.mem_of_mem_erase hu) ((sym x u).trans h)
    · exact hA u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne h
  have hiW : V56.Independent (fun u v=>paint u v=k) ({b,c}:Finset V) := by
    intro u hu v hv hne h
    rcases Finset.mem_insert.mp hu with e|hu <;> rcases Finset.mem_insert.mp hv with f|hv
    · subst u; subst v; exact hne rfl
    · subst u; have e := Finset.mem_singleton.mp hv; subst v; exact hn h
    · subst v; have e := Finset.mem_singleton.mp hu; subst u; exact hn ((sym b c).trans h)
    · have e := Finset.mem_singleton.mp hu; have f := Finset.mem_singleton.mp hv
      subst u; subst v; exact hne rfl
  have hd : Disjoint U ({b,c}:Finset V) := by
    apply Finset.disjoint_left.mpr
    intro z hz hzw
    rcases Finset.mem_insert.mp hzw with e|hzw
    · subst z
      rcases Finset.mem_insert.mp hz with e|hz
      · exact hxb e.symm
      · exact hb (Finset.mem_of_mem_erase hz)
    · have e := Finset.mem_singleton.mp hzw
      subst z
      rcases Finset.mem_insert.mp hz with e|hz
      · exact hxc e.symm
      · exact hc (Finset.mem_of_mem_erase hz)
  have hmiss : ∀ y∈({b,c}:Finset V), ∀ z∈U, paint y z≠k := by
    intro y hy z hz h
    rcases Finset.mem_insert.mp hy with e|hy
    · subst y
      rcases Finset.mem_insert.mp hz with e|hz
      · subst z; exact hxbk ((sym x b).trans h)
      · exact hmb z hz h
    · have e := Finset.mem_singleton.mp hy
      subst y
      rcases Finset.mem_insert.mp hz with e|hz
      · subst z; exact hxck ((sym x c).trans h)
      · exact hmc z hz h
  have hh := commonMissRank paint r k sym hcap U {b,c} hd hiU hiW hmiss
  have htwo : ({b,c}:Finset V).card=2 := by simp [hbc]
  rw [hUcard,htwo] at hh
  omega

/-- Summation of colour-dependent capacities: the exact division-free
    weighted Cauchy inequality, including zero-capacity individual colours. -/
theorem jointMoment {I : Type} [DecidableEq I] (J : Finset I)
    (s n p : I→Int) (S M P : Int)
    (hS : 0<S) (hsumS : ∑ k∈J,s k=S)
    (hsumM : ∑ k∈J,n k=M) (hsumP : ∑ k∈J,p k=P)
    (hlocal : ∀ k∈J, 0≤s k ∧ 0≤n k ∧ 0≤p k+n k ∧
      n k*n k≤s k*(p k+n k)) :
    M*M≤S*(P+M) := by
  classical
  have hm (U : Finset I) (hU : U⊆J) :
      ∑ k∈U,2*S*M*n k≤∑ k∈U,(S*S*(p k+n k)+M*M*s k) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert k U hk ih =>
      rw [Finset.sum_insert hk,Finset.sum_insert hk]
      have h := hlocal k (hU (Finset.mem_insert_self _ _))
      have hh := weightedSquare (s k) (n k) (p k) M S h.1 h.2.1 h.2.2.2 h.2.2.1
      have hi := ih ((Finset.subset_insert k U).trans hU)
      omega
  have hh := hm J Finset.Subset.rfl
  have mulsum (c : Int) (f : I→Int) (U : Finset I) :
      (∑ k∈U,c*f k)=c*(∑ k∈U,f k) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert k U hk ih =>
      rw [Finset.sum_insert hk,Finset.sum_insert hk,ih]
      ring
  rw [mulsum (2*S*M) n J,Finset.sum_add_distrib,
    mulsum (S*S) (fun k=>p k+n k) J,mulsum (M*M) s J,
    Finset.sum_add_distrib,hsumS,hsumM,hsumP] at hh
  by_contra hn
  have hp := mul_neg_of_pos_of_neg hS (show S*(P+M)-M*M<0 by omega)
  nlinarith


/-- Hall-compatible ordered anchor pair. For equal-size anchors this
    is equivalent to existence of a perfect foreign-colour matching. -/
noncomputable def compatible (paint : V→V→K) (k : K) (A B : Finset V) : Prop := by
  classical
  exact ∀ T : Finset V, T⊆A → T.card≤(B.filter (fun y=>∃ x∈T,paint x y=k)).card

/-- All anchors into which one outside vertex misses the same foreign
    colour form a clique of Hall-compatible pairs. -/
theorem sharedAnchorClique {L : Type} [DecidableEq L] (paint : V→V→K)
    (r : Nat) (own k : K) (sym : ∀ a b, paint a b=paint b a)
    (hcap : ∀ S : Finset V, S.card=r+1 → ∀ l : K,
      ∃ a∈S, ∃ b∈S, a≠b ∧ paint a b=l)
    (C : L→Finset V) (J : Finset L) (x : V)
    (hrow : ∀ i∈J, (C i).card+1=r)
    (hmono : ∀ i∈J,V59.Clique (fun a b=>paint a b=own) (C i))
    (hdis : ∀ i∈J, ∀ j∈J, i≠j → Disjoint (C i) (C j))
    (hx : ∀ i∈J, x∉C i) (hk : k≠own)
    (hm : ∀ i∈J, ∀ y∈C i, paint x y≠k) :
    V59.Clique (fun i j=>compatible paint k (C i) (C j)) J := by
  classical
  intro i hi j hj hne
  unfold compatible
  intro T hT
  exact deficitOneHall paint r own k sym hcap (C i) (C j) T x
    (hdis i hi j hj hne) (hx i hi) (hx j hj) (hmono i hi) (hmono j hj)
    hk hT (hrow j hj) (hm i hi) (hm j hj)

/-- Generic finite multiplicity accounting: a pair may be used repeatedly
    only up to its actual compatibility cap. -/
theorem reuseBudget {L E : Type} [DecidableEq L] [DecidableEq E]
    (I : Finset L) (P : Finset E) (F : L→Finset E) (c : E→Nat)
    (hsub : ∀ i∈I,F i⊆P)
    (hcap : ∀ e∈P,(I.filter (fun i=>e∈F i)).card≤c e) :
    ∑ i∈I,(F i).card≤∑ e∈P,c e := by
  classical
  have he : ∑ i∈I,(F i).card=∑ e∈P,(I.filter (fun i=>e∈F i)).card := by
    calc
      ∑ i∈I,(F i).card = ∑ i∈I,∑ e∈P,(if e∈F i then 1 else 0 : Nat) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [←Finset.sum_filter]
        have hh : P.filter (fun e=>e∈F i)=F i := by
          ext e
          simp only [Finset.mem_filter]
          exact ⟨fun h=>h.2,fun h=>⟨hsub i hi h,h⟩⟩
        rw [hh]
        simp
      _ = ∑ e∈P,∑ i∈I,(if e∈F i then 1 else 0 : Nat) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        rw [←Finset.sum_filter]
        simp
  rw [he]
  exact V56.sumNatMono P _ c hcap


/-- The extra common-absence mass is exactly repeated foreign labels
    among the two contact stars. -/
theorem starRepeat {I : Type} [DecidableEq I] (J A B : Finset I)
    (x y : Nat) (ha : A⊆J) (hb : B⊆J)
    (hx : A.card≤x) (hy : B.card≤y) :
    (J\(A∪B)).card+x+y=J.card+(x+y-(A∪B).card) := by
  have hsub := Finset.union_subset ha hb
  have hcard := Finset.card_le_card hsub
  have hu := Finset.card_union_le A B
  rw [Finset.card_sdiff_of_subset hsub]
  omega

/-- Strengthen V57's parallel-group budget by the actual matching waste
    and repeated foreign labels. All quantities are integer counts. -/
theorem parallelColourBudget (E m delta waste eta M S K : Int)
    (hcommon : M=delta+2*m+eta)
    (hslack : S=K-E-waste)
    (hmissing : M-S≤m) :
    E+m+delta+waste+eta≤K := by omega

#print axioms starRepeat
#print axioms parallelColourBudget
#print axioms sharedAnchorClique
#print axioms reuseBudget
#print axioms triangleForce
#print axioms jointMoment
#print axioms colourCap
#print axioms commonMissRank
#print axioms anchorHall
#print axioms deficitOneHall
#print axioms slackBudget
#print axioms weightedSquare
end V74

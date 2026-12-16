import CutExchange
open Finset
namespace V68
set_option linter.unusedSectionVars false
variable {L V : Type} [DecidableEq L] [DecidableEq V] [Fintype L] [Fintype V]

noncomputable def blockMiss (adj : V → V → Prop) (X : Finset V) (x : V) : Finset V :=
  X ∩ V66.residual adj {x}

theorem mem_blockMiss (adj : V → V → Prop) (X : Finset V) (x y : V) :
    y∈blockMiss adj X x ↔ y∈X ∧ y≠x ∧ ¬adj x y := by
  classical
  simp [blockMiss,V66.mem_residual]

/-- Every complement neighbourhood in a two-support block is a clique. -/
theorem missClique (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (X : Finset V) (U : Finset L) (x : V) (hx : x∈X)
    (hX : ∀ y∈X, V56.supports adj p y⊆U) (hU : U.card≤2) :
    V59.Clique adj (blockMiss adj X x) := by
  classical
  apply V67.slackOneClique adj sym p hp hmax {x} (blockMiss adj X x) U
    (V65.singletonIndependent adj x)
  · intro y hy
    have h := Finset.mem_singleton.mp hy
    subst y
    exact hX x hx
  · intro y hy
    exact hX y ((mem_blockMiss adj X x y).mp hy).1
  · intro y hy
    exact (Finset.mem_inter.mp hy).2
  · simpa using hU

/-- The two complement neighbourhoods of a missing pair are disjoint. -/
theorem missDisjoint (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (X : Finset V) (U : Finset L) (x y : V) (hx : x∈X) (hy : y∈X)
    (hX : ∀ z∈X, V56.supports adj p z⊆U) (hU : U.card≤2)
    (hxy : x≠y) (hn : ¬adj x y) :
    Disjoint (blockMiss adj X x) (blockMiss adj X y) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have hy' := (mem_blockMiss adj X x y).mpr ⟨hy,Ne.symm hxy,hn⟩
  have hh := (mem_blockMiss adj X y z).mp hz'
  exact hh.2.2 (missClique adj sym p hp hmax X U x hx hX hU y hy' z hz (Ne.symm hh.2.1))

/-- Once a suitable missing pair has been selected, the actual two cliques
    and the bound on the number of exceptions follow in the graph kernel. -/
theorem twoCliqueCover (adj : V → V → Prop)
    (sym : ∀ ⦃x y : V⦄, adj x y → adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V, V56.Independent adj S → S.card≤Fintype.card L)
    (X : Finset V) (U : Finset L) (x y : V) (hx : x∈X) (hy : y∈X)
    (hX : ∀ z∈X, V56.supports adj p z⊆U) (hU : U.card≤2)
    (hxy : x≠y) (hn : ¬adj x y) (r s : Nat) (hr : 1≤r)
    (hsize : X.card+s=2*r)
    (hcap : ∀ S : Finset V, V59.Clique adj S → S.card<r)
    (hpair : 2*(r-1)≤(blockMiss adj X x).card+(blockMiss adj X y).card+s) :
    ∃ A B : Finset V, A⊆X ∧ B⊆X ∧ Disjoint A B ∧
      V59.Clique adj A ∧ V59.Clique adj B ∧
      r-1-s≤A.card ∧ r-1-s≤B.card ∧ (X\(A∪B)).card≤2 := by
  classical
  let A := blockMiss adj X x
  let B := blockMiss adj X y
  have ha : A⊆X := fun z hz => ((mem_blockMiss adj X x z).mp hz).1
  have hb : B⊆X := fun z hz => ((mem_blockMiss adj X y z).mp hz).1
  have hd := missDisjoint adj sym p hp hmax X U x y hx hy hX hU hxy hn
  have hca := missClique adj sym p hp hmax X U x hx hX hU
  have hcb := missClique adj sym p hp hmax X U y hy hX hU
  have h1 := hcap A hca
  have h2 := hcap B hcb
  change 2*(r-1)≤A.card+B.card+s at hpair
  have hu : A∪B⊆X := Finset.union_subset ha hb
  have hc : (X\(A∪B)).card=X.card-(A.card+B.card) := by
    rw [Finset.card_sdiff_of_subset hu,Finset.card_union_of_disjoint hd]
  refine ⟨A,B,ha,hb,hd,hca,hcb,?_,?_,?_⟩ <;> omega

/-- Arithmetic: the edge-weight average forces an endpoint slack sum <=s. -/
theorem averageContradiction (r s e fee : Int)
    (hs : 0≤s) (hrs : s*s<r)
    (he : (r-1)*(r-s)≤e)
    (hfee : fee≤(r-1)*(r-1)*s)
    (hbad : (s+1)*e≤fee) (hr2 : 2≤r) : False := by
  have hmul := mul_le_mul_of_nonneg_left he (show 0≤s+1 by omega)
  have hpos := mul_pos (show 0<r-1 by omega) (show 0<r-s*s by omega)
  have hid : (s+1)*((r-1)*(r-s))-(r-1)*(r-1)*s=(r-1)*(r-s*s) := by ring
  linarith

/-- A finite collection all of whose edge fees exceed s has fee sum
    at least (s+1) times its cardinality. -/
theorem sumFeeLower {E : Type} [DecidableEq E] (S : Finset E)
    (fee : E → Nat) (s : Nat) (h : ∀ v∈S, s<fee v) :
    (s+1)*S.card≤∑ v∈S, fee v := by
  classical
  revert h
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro h
    have hS : ∀ v∈S, s<fee v := fun v hv => h v (Finset.mem_insert_of_mem hv)
    have hA := h a (Finset.mem_insert_self a S)
    have hh := ih hS
    rw [Finset.card_insert_of_notMem ha,Finset.sum_insert ha,Nat.mul_succ]
    omega

/-- From exact edge-count and handshaking inequalities obtain a witness.
    Those two graph counting identities are proved in the written argument. -/
theorem feeWitness {E : Type} [DecidableEq E] (S : Finset E)
    (fee : E → Nat) (r s : Nat) (hr : 2≤r) (hsmall : s*s<r) (hs : s≤r)
    (he : (r-1)*(r-s)≤S.card)
    (hfee : (∑ v∈S, fee v)≤(r-1)*(r-1)*s) :
    ∃ v∈S, fee v≤s := by
  by_contra hn
  have hbad : ∀ v∈S, s<fee v := by
    intro v hv
    by_contra hv'
    exact hn ⟨v,hv,by omega⟩
  have hb := sumFeeLower S fee s hbad
  have he' : ((r:Int)-1)*((r:Int)-s)≤(S.card:Int) := by
    have h := (Int.ofNat_le.mpr he)
    push_cast [Nat.cast_sub (show 1≤r by omega),Nat.cast_sub hs] at h
    exact h
  have hf' : ((∑ v∈S, fee v : Nat):Int)≤((r:Int)-1)*((r:Int)-1)*s := by
    have h := (Int.ofNat_le.mpr hfee)
    push_cast [Nat.cast_sub (show 1≤r by omega)] at h
    exact h
  have hb' : ((s:Int)+1)*(S.card:Int)≤((∑ v∈S, fee v : Nat):Int) := by
    exact_mod_cast hb
  have hs' : (s:Int)*(s:Int)<(r:Int) := by exact_mod_cast hsmall
  have hr' : (2:Int)≤r := by exact_mod_cast hr
  exact averageContradiction (r:Int) (s:Int) (S.card:Int)
    (Int.ofNat (∑ v∈S, fee v)) (by omega) hs' he' hf' hb' hr'

#print axioms mem_blockMiss
#print axioms missClique
#print axioms missDisjoint
#print axioms twoCliqueCover
#print axioms averageContradiction
#print axioms sumFeeLower
#print axioms feeWitness
end V68

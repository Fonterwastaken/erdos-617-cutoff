import JointColourCapacity
open Finset
open scoped BigOperators
namespace V75
set_option linter.unusedSectionVars false
variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V]

/-- Every maximum independent set dominates its complement. The finite
    count uses actual graph contacts, not an orientation of doubles. -/
theorem dominationCount (adj : V→V→Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄, adj x y→adj y x)
    (C T : Finset V) (h : Nat) (hd : Disjoint T C)
    (ht : V56.Independent adj T) (hc : T.card=h)
    (hmax : ∀ S : Finset V, V56.Independent adj S→S.card≤h) :
    C.card≤∑ x∈T,(C.filter (fun y=>adj x y)).card := by
  classical
  let A := T.biUnion (fun x=>C.filter (fun y=>adj x y))
  have hs : C⊆A := by
    intro y hy
    by_contra hn
    have hcross : ∀ x∈T, ∀ z∈({y}:Finset V), ¬adj x z := by
      intro x hx z hz haz
      have e := Finset.mem_singleton.mp hz
      subst z
      exact hn (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hy,haz⟩⟩)
    have hdis : Disjoint T ({y}:Finset V) := by
      apply Finset.disjoint_left.mpr
      intro z hz hzy
      have e := Finset.mem_singleton.mp hzy
      subst z
      exact (Finset.disjoint_left.mp hd) hz hy
    have hu := V56.independent_union adj sym T {y} ht
      (V65.singletonIndependent adj y) hcross
    have hh := hmax (T∪{y}) hu
    rw [Finset.card_union_of_disjoint hdis,Finset.card_singleton,hc] at hh
    omega
  exact (Finset.card_le_card hs).trans Finset.card_biUnion_le

/-- An r-vertex anchor dominated by an exterior maximum independent set
    forces at least r-h absent foreign-colour incidences into it. -/
theorem actualMissingMass [Fintype K] (paint : V→V→K) (own : K)
    (sym : ∀ x y,paint x y=paint y x)
    (C T : Finset V) (r h : Nat) (hd : Disjoint T C)
    (hc : C.card=r) (hK : Fintype.card K=r)
    (ht : V56.Independent (fun x y=>paint x y=own) T)
    (hT : T.card=h)
    (hmax : ∀ S : Finset V, V56.Independent (fun x y=>paint x y=own) S→S.card≤h) :
    r≤(∑ x∈T,(V73.missingColours paint C own x).card)+h := by
  classical
  have hdg := dominationCount (fun x y=>paint x y=own)
    (fun {x y} he=>(sym y x).trans he) C T h hd ht hT hmax
  have hsum := V56.sumNatMono T
    (fun x=>(C.filter (fun y=>paint x y=own)).card)
    (fun x=>(V73.missingColours paint C own x).card+1) (by
      intro x _
      have hh := V73.missingCard paint C own x
      rw [hK,hc] at hh
      omega)
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.mul_one] at hsum
  rw [hT] at hsum
  omega

/-- Monotonicity of the joint moment for the exterior independent set,
    eliminating the actual incidence count M. -/
theorem rowMomentBound (r h M S m : Int)
    (hh : 1≤h) (hr : h<r) (hM : r-h≤M) (_hS : 0≤S) (hSm : S≤m)
    (hmoment : M*M≤S*(h*(h-1)+M)) :
    (r-h)*(r-h)≤m*(h*(h-1)+r-h) := by
  let d := r-h
  let H := h*(h-1)
  have hd : 0<d := by dsimp [d]; omega
  have hMd : d≤M := hM
  have hH : 0≤H := mul_nonneg (by omega) (by omega)
  have h0 : 0<H+M := by omega
  have h1 : M*M≤m*(H+M) := by
    exact hmoment.trans (mul_le_mul_of_nonneg_right hSm (by omega))
  have h2 : d*d*(H+M)≤M*M*(H+d) := by
    have hp : 0≤(M-d)*(H*(M+d)+M*d) :=
      mul_nonneg (by omega) (add_nonneg
        (mul_nonneg hH (by omega)) (mul_nonneg (by omega) (by omega)))
    have he : M*M*(H+d)-d*d*(H+M)=(M-d)*(H*(M+d)+M*d) := by ring
    omega
  have h3 := mul_le_mul_of_nonneg_right h1 (show 0≤H+d by omega)
  have h4 : d*d*(H+M)≤(m*(H+d))*(H+M) := by
    calc
      d*d*(H+M) ≤ M*M*(H+d) := h2
      _ ≤ m*(H+M)*(H+d) := h3
      _ = (m*(H+d))*(H+M) := by ring
  have h5 : d*d≤m*(H+d) := by
    by_contra hn
    have hz := mul_lt_mul_of_pos_right (show m*(H+d)<d*d by omega) h0
    omega
  change d*d≤m*(h*(h-1)+r-h)
  have he : h*(h-1)+r-h=H+d := by dsimp [H,d]; ring
  rw [he]
  exact h5

theorem rowTangentBound (r h M S m a : Int)
    (ha : 1≤a) (hM : r-h≤M) (hSm : S≤m)
    (ht : 2*a*M≤h*(h-1)+S*a*(a+1)) :
    2*a*(r-h)-h*(h-1)≤m*a*(a+1) := by
  have h1 := mul_le_mul_of_nonneg_left hM (show 0≤2*a by omega)
  have h2 := mul_le_mul_of_nonneg_right hSm (show 0≤a*a+a by nlinarith)
  nlinarith

/-- If the moment lower bound exceeds the cost of k cheap doubles,
    a saturated row is impossible. -/
theorem smallLightNoSaturation (b k m Q : Int)
    (hb : 1≤b) (hbk : b≤k) (hQ : 2*Q>3*k*k-k) (hm : Q≤m)
    (hcost : 2*m≤2*k*b+b*(b-1)) : False := by
  have h1 := mul_le_mul_of_nonneg_left hbk (show 0≤2*k by omega)
  have h2 := mul_le_mul hbk (show b-1≤k-1 by omega)
    (show 0≤b-1 by omega) (show 0≤k by omega)
  nlinarith

theorem deficitOneBand (h : Int) (hh : 1≤h) (hr : h≤413)
    (m : Int) (hm : (998-h)*(998-h)≤m*(h*(h-1)+998-h))
    (_hm0 : 0≤m) : 3≤m := by
  by_contra hn
  have hA : 0≤h*(h-1)+998-h := by
    have hh' := mul_nonneg (show 0≤h by omega) (show 0≤h-1 by omega)
    omega
  have h1 := mul_le_mul_of_nonneg_right (show m≤2 by omega) hA
  have h2 : 0≤(413-h)*(h+2405) := mul_nonneg (by omega) (by omega)
  nlinarith

#print axioms dominationCount
#print axioms actualMissingMass
#print axioms rowMomentBound
#print axioms rowTangentBound
#print axioms smallLightNoSaturation
#print axioms deficitOneBand
end V75

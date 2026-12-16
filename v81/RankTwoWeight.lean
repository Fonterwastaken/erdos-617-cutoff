import WeightedExchange
open Finset
open scoped BigOperators
namespace V81
set_option linter.unusedSectionVars false
variable {V L : Type} [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L]

/-- Every missing pair in a two-label block, not merely a double/private
    pair, is a tight replacement for the two pivots. -/
theorem missingPairWeight (adj : V→V→Prop)
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (w : V→Nat)
    (hmin : ∀ S : Finset V,V56.Independent adj S→S.card=Fintype.card L→
      (∑ x∈Finset.univ.map p,w x)≤∑ x∈S,w x)
    (i j : L) (hij : i≠j) (x y : V) (hne : x≠y)
    (hn : ¬adj x y)
    (hx : V56.supports adj p x⊆({i,j}:Finset L))
    (hy : V56.supports adj p y⊆({i,j}:Finset L)) :
    w (p i)+w (p j)≤w x+w y := by
  classical
  have hh := V77.tightWeight adj sym p hp w hmin {x,y} {i,j}
    (V65.pairIndependent adj sym x y hn) (by simp [hne,hij]) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with e|hz
      · subst z; exact hx
      · have e := Finset.mem_singleton.mp hz
        subst z; exact hy)
  simpa [hne,hij] using hh

theorem sumMul {A : Type} [DecidableEq A] (X : Finset A) (f : A→Nat) (c : Nat) :
    (∑ x∈X,f x*c)=(∑ x∈X,f x)*c := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x X hx ih =>
    rw [Finset.sum_insert hx,Finset.sum_insert hx,ih,Nat.add_mul]

/-- Actual weighted handshaking on a symmetric finite neighbour family. -/
theorem symmetricSum (X : Finset V) (N : V→Finset V) (w : V→Nat)
    (hsub : ∀ x∈X,N x⊆X)
    (hsym : ∀ x∈X,∀ y∈X,y∈N x ↔ x∈N y) :
    (∑ x∈X,∑ y∈N x,w y)=∑ x∈X,(N x).card*w x := by
  classical
  have hfilter (x : V) (hx : x∈X) : X.filter (fun y=>y∈N x)=N x := by
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨hsub x hx h,h⟩⟩
  calc
    _ = ∑ x∈X,∑ y∈X,(if y∈N x then w y else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [←Finset.sum_filter,hfilter x hx]
    _ = ∑ y∈X,∑ x∈X,(if y∈N x then w y else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      have he : X.filter (fun x=>y∈N x)=N y := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h=>(hsym x h.1 y hy).mp h.2,
          fun h=>⟨hsub y hy h,(hsym x (hsub y hy h) y hy).mpr h⟩⟩
      rw [←Finset.sum_filter,he]
      simp

/-- Finite weighted pair bound including a nonzero floor k on all
    vertex weights. N may be any symmetric neighbour family on X. -/
theorem pairMass (X : Finset V) (N : V→Finset V) (w : V→Nat)
    (R k q : Nat) (hR : 0<R) (hq : 2*k≤q)
    (hsub : ∀ x∈X,N x⊆X)
    (hsym : ∀ x∈X,∀ y∈X,y∈N x ↔ x∈N y)
    (hcap : ∀ x∈X,(N x).card≤R)
    (hfloor : ∀ x∈X,k≤w x)
    (hpair : ∀ x∈X,∀ y∈N x,q≤w x+w y)
    (hquota : 2*R*k≤∑ x∈X,(N x).card) :
    (q-2*k)*k+X.card*k≤∑ x∈X,w x := by
  classical
  let f : V→Nat := fun x=>w x-k
  have hl : ∀ x∈X,(N x).card*(q-2*k)≤
      ∑ y∈N x,(f x+f y) := by
    intro x hx
    have hh := V56.sumNatMono (N x) (fun _=>q-2*k) (fun y=>f x+f y) (by
      intro y hy
      have h1 := hfloor x hx
      have h2 := hfloor y (hsub x hx hy)
      have h3 := hpair x hx y hy
      dsimp [f]
      omega)
    simpa using hh
  have hh := V56.sumNatMono X _ _ hl
  have hrhs :
      (∑ x∈X,∑ y∈N x,(f x+f y)) =
        2*(∑ x∈X,(N x).card*f x) := by
    calc
      _ = ∑ x∈X,((N x).card*f x+∑ y∈N x,f y) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_add_distrib]
        simp
      _ = _ := by
        rw [Finset.sum_add_distrib,symmetricSum X N f hsub hsym]
        omega
  rw [sumMul X (fun x=>(N x).card) (q-2*k),hrhs] at hh
  have hcap' : (∑ x∈X,(N x).card*f x)≤(∑ x∈X,f x)*R := by
    rw [←sumMul X f R]
    apply V56.sumNatMono
    intro x hx
    have hp := Nat.mul_le_mul_right (f x) (hcap x hx)
    simpa [Nat.mul_comm] using hp
  have h1 := Nat.mul_le_mul_right (q-2*k) hquota
  have h2 := Nat.mul_le_mul_left 2 hcap'
  have hmul : (2*R)*((q-2*k)*k)≤(2*R)*(∑ x∈X,f x) := by
    calc
      _ = (2*R*k)*(q-2*k) := by ring
      _ ≤ (∑ x∈X,(N x).card)*(q-2*k) := h1
      _ ≤ 2*(∑ x∈X,(N x).card*f x) := hh
      _ ≤ 2*((∑ x∈X,f x)*R) := h2
      _ = _ := by ring
  have hf : (q-2*k)*k≤∑ x∈X,f x := by
    by_contra hn
    have hz := Nat.mul_lt_mul_of_pos_left (show (∑ x∈X,f x)<(q-2*k)*k by omega)
      (show 0<2*R by omega)
    omega
  have he : (∑ x∈X,w x)=(∑ x∈X,f x)+X.card*k := by
    calc
      _ = ∑ x∈X,(f x+k) := by
        apply Finset.sum_congr rfl
        intro x hx
        have h := hfloor x hx
        dsimp [f]
        omega
      _ = _ := by rw [Finset.sum_add_distrib];simp
  omega

/-- In a two-support block the absence of an r-clique gives an actual
    upper bound on complement degrees. -/
theorem blockMissCap (adj : V→V→Prop)
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V,V56.Independent adj S→S.card≤Fintype.card L)
    (X : Finset V) (U : Finset L) (hU : U.card≤2)
    (hX : ∀ x∈X,V56.supports adj p x⊆U)
    (r : Nat) (hclique : ∀ S : Finset V,V59.Clique adj S→S.card<r) :
    ∀ x∈X,(V68.blockMiss adj X x).card≤r-1 := by
  intro x hx
  have h := hclique _ (V68.missClique adj sym p hp hmax X U x hx hX hU)
  omega

/-- Actual total degree of a vertex in a rank-two block has the floor
    |X|-r, since every nonneighbour set is a clique of size <=r-1. -/
theorem blockDegreeFloor (adj : V→V→Prop) [DecidableRel adj]
    (X : Finset V) (x : V) (r s : Nat)
    (hs : X.card+s=2*r)
    (hcap : (V68.blockMiss adj X x).card≤r-1) :
    r-s≤((Finset.univ : Finset V).filter (fun y=>adj x y)).card := by
  classical
  let A := (Finset.univ : Finset V).filter (fun y=>adj x y)
  let N := V68.blockMiss adj X x
  have hu : X⊆({x}:Finset V)∪(A∪N) := by
    intro y hy
    by_cases hxy : y=x
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr hxy))
    · by_cases ha : adj x y
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inr ((V68.mem_blockMiss adj X x y).mpr ⟨hy,hxy,ha⟩))))
  have h1 := (Finset.card_le_card hu).trans (Finset.card_union_le {x} (A∪N))
  have h2 := Finset.card_union_le A N
  rw [Finset.card_singleton] at h1
  change r-s≤A.card
  change N.card≤r-1 at hcap
  omega

/-- The actual weighted block bound. The ordered-nonedge quota and the
    pivot degree lower bounds are explicit inherited hypotheses. -/
theorem rankTwoDegree (adj : V→V→Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (hmax : ∀ S : Finset V,V56.Independent adj S→S.card≤Fintype.card L)
    (i j : L) (hij : i≠j) (X : Finset V) (r s : Nat)
    (hr : 2≤r) (hs : s≤r) (hsize : X.card+s=2*r)
    (hX : ∀ x∈X,V56.supports adj p x⊆({i,j}:Finset L))
    (hclique : ∀ S : Finset V,V59.Clique adj S→S.card<r)
    (hquota : 2*(r-1)*(r-s)≤∑ x∈X,(V68.blockMiss adj X x).card)
    (hmin : ∀ S : Finset V,V56.Independent adj S→S.card=Fintype.card L→
      (∑ x∈Finset.univ.map p,((Finset.univ : Finset V).filter (fun y=>adj x y)).card)≤
       ∑ x∈S,((Finset.univ : Finset V).filter (fun y=>adj x y)).card)
    (hi : r≤((Finset.univ : Finset V).filter (fun y=>adj (p i) y)).card)
    (hj : r≤((Finset.univ : Finset V).filter (fun y=>adj (p j) y)).card) :
    ((((Finset.univ : Finset V).filter (fun y=>adj (p i) y)).card+
      ((Finset.univ : Finset V).filter (fun y=>adj (p j) y)).card+s)*(r-s))
       ≤∑ x∈X,((Finset.univ : Finset V).filter (fun y=>adj x y)).card := by
  classical
  let w : V→Nat := fun x=>((Finset.univ : Finset V).filter (fun y=>adj x y)).card
  let q := w (p i)+w (p j)
  have hc := blockMissCap adj sym p hp hmax X {i,j} (by simp [hij]) hX r hclique
  have hpair := pairMass X (V68.blockMiss adj X) w (r-1) (r-s) q
    (by omega) (by dsimp [q,w];omega)
    (fun x _ y hy=>((V68.mem_blockMiss adj X x y).mp hy).1)
    (by
      intro x hx y hy
      rw [V68.mem_blockMiss,V68.mem_blockMiss]
      exact ⟨fun h=>⟨hx,Ne.symm h.2.1,fun ha=>h.2.2 (sym ha)⟩,
        fun h=>⟨hy,Ne.symm h.2.1,fun ha=>h.2.2 (sym ha)⟩⟩)
    hc
    (fun x hx=>blockDegreeFloor adj X x r s hsize (hc x hx))
    (by
      intro x hx y hy
      have hh := (V68.mem_blockMiss adj X x y).mp hy
      exact missingPairWeight adj sym p hp w hmin i j hij x y (Ne.symm hh.2.1)
        hh.2.2 (hX x hx) (hX y hh.1))
    hquota
  have hq : 2*(r-s)≤q := by dsimp [q,w];omega
  have he : q-2*(r-s)+X.card=q+s := by omega
  rw [←Nat.add_mul,he] at hpair
  exact hpair

/-- Combine the block bound with the private baseline and the global
    degree quota. Written graph incidence identities are explicit. -/
theorem globalBlockBudget (r h B t s q block outside total : Int)
    (hblock : (q+s)*(r-s)≤block)
    (hout : r*((h-2)*r-(B-t))≤outside)
    (hdis : block+outside≤total)
    (hupper : total≤h*r*(r-1)+r*h*(h-1)+2*h) :
    (q+s)*(r-s)≤2*r*r+r*h*(h-2)+r*(B-t)+2*h := by
  nlinarith

theorem concentratedPairImpossible (r h B t s q : Int)
    (hr : 998≤r) (hh : 2≤h) (hh27 : h≤27)
    (hB : B≤r-1) (ht : 9*r≤10*t) (_hs : 0≤s) (hsmall : 40*s≤r)
    (hq : 2*r+t-2-2*s≤q)
    (hglobal : (q+s)*(r-s)≤2*r*r+r*h*(h-2)+r*(B-t)+2*h) :
    False := by
  have hrs : 0≤r-s := by omega
  have h1 := mul_le_mul_of_nonneg_right (show 2*r+t-2-s≤q+s by omega) hrs
  have h2 := mul_le_mul (show 23*r-16≤8*(2*r+t-2-s) by omega)
    (show 39*r≤40*(r-s) by omega) (show 0≤39*r by omega)
    (show 0≤8*(2*r+t-2-s) by omega)
  have h3 : h*(h-2)≤675 := by
    have hm := mul_le_mul hh27 (show h-2≤25 by omega)
      (show 0≤h-2 by omega) (show 0≤(27:Int) by omega)
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0≤r by omega)
  have h5 := mul_le_mul_of_nonneg_left (show 10*(B-t)≤r by omega)
    (show 0≤r by omega)
  have h6 := mul_nonneg (show 0≤r-998 by omega) (show 0≤225*r by omega)
  nlinarith

theorem rank22Diagnostic : (2973+19: Int)*(998-19)+
    998*(20*998-(997-977)) > 22*998*(998-1)+998*22*(22-1)+2*22 := by decide


/-- Nonnegative vertex surplus can be spent in disjoint support blocks
    simultaneously, but it cannot be spent twice. -/
theorem disjointWeightBudget {A B : Type} [DecidableEq A] [DecidableEq B]
    (I : Finset A) (X : Finset B) (Y : A→Finset B) (w : B→Nat) (c : A→Nat)
    (hsub : ∀ i∈I,Y i⊆X)
    (hdis : ∀ i∈I,∀ j∈I,i≠j→Disjoint (Y i) (Y j))
    (hcost : ∀ i∈I,c i≤∑ x∈Y i,w x) :
    ∑ i∈I,c i≤∑ x∈X,w x := by
  classical
  have he : (∑ x∈I.biUnion Y,w x)=∑ i∈I,∑ x∈Y i,w x := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      have hI : I⊆insert i I := Finset.subset_insert _ _
      have hi' : i∈insert i I := Finset.mem_insert_self _ _
      have hd : Disjoint (Y i) (I.biUnion Y) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        obtain ⟨j,hj,hzj⟩ := Finset.mem_biUnion.mp hz'
        have hn : i≠j := by intro e; subst j; exact hi hj
        exact (Finset.disjoint_left.mp (hdis i hi' j (hI hj) hn)) hz hzj
      rw [Finset.biUnion_insert,Finset.sum_union hd,Finset.sum_insert hi,
        ih (fun j hj=>hsub j (hI hj))
          (fun j hj k hk hn=>hdis j (hI hj) k (hI hk) hn)
          (fun j hj=>hcost j (hI hj))]
  have hs : I.biUnion Y⊆X := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    exact hsub i hi hx
  have h1 := V56.sumNatMono I c (fun i=>∑ x∈Y i,w x) hcost
  rw [←he] at h1
  have hu : I.biUnion Y ∪ (X\(I.biUnion Y))=X := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h|h)
      · exact hs h
      · exact h.1
    · intro hx
      by_cases h : x∈I.biUnion Y
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩
  have hd : Disjoint (I.biUnion Y) (X\(I.biUnion Y)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hh := Finset.sum_union (f:=w) hd
  rw [hu] at hh
  omega

/-- If all available private rows can accept a vertex at cheap cost,
    a one-unit positive excess over their capacities is impossible. -/
theorem cheapCapacity (D B O : Nat) (hD : D=B+1)
    (hassign : D≤O) (hcap : O≤B) : False := by omega

/-- Scalar sufficient test for the arbitrary-support cheap assignment.
    A is the common scaled miss lower bound and K*N is the upper
    bound on the forbidden transversal mass. -/
theorem cheapTransversal (_R A K N : Int)
    (_hA : 0<A) (hineq : K*N<A*A)
    (hnecessary : A*A≤K*N) : False := by omega

/-- The uniform low-budget test is monotone as r increases. -/
theorem lowBudgetMonotone (R c k n : Int)
    (hR : 997≤R) (_hc : 0≤c) (_hn : 0≤n)
    (hbase : (997+k)*n<(997-c)*(997-c))
    (hslope : n≤2*(997-c)) :
    (R+k)*n<(R-c)*(R-c) := by
  have hh := mul_nonneg (show 0≤R-997 by omega)
    (show 0≤R+997-2*c-n by omega)
  nlinarith


/-- Growing-rank version of the concentrated-pair exclusion. -/
theorem concentratedPairGrowing (r h B t s q : Int)
    (hr : 998≤r) (hh : 2*h≤r) (hhscale : 10*(h*(h-2))≤7*r)
    (hB : B≤r-1) (ht : 9*r≤10*t) (hsmall : 40*s≤r)
    (hq : 2*r+t-2-2*s≤q)
    (hglobal : (q+s)*(r-s)≤2*r*r+r*h*(h-2)+r*(B-t)+2*h) :
    False := by
  have hrs : 0≤r-s := by omega
  have h1 := mul_le_mul_of_nonneg_right (show 2*r+t-2-s≤q+s by omega) hrs
  have h2 := mul_le_mul (show 23*r-16≤8*(2*r+t-2-s) by omega)
    (show 39*r≤40*(r-s) by omega) (show 0≤39*r by omega)
    (show 0≤8*(2*r+t-2-s) by omega)
  have h3 := mul_le_mul_of_nonneg_left hhscale (show 0≤32*r by omega)
  have h4 := mul_le_mul_of_nonneg_left (show 10*(B-t)≤r by omega)
    (show 0≤32*r by omega)
  have h5 := mul_pos (show 0<r by omega) (show 0<r-944 by omega)
  nlinarith

/-- The uniform cheap-transversal budget is strictly positive whenever
    r-1 >= 2 B^2, with a=B-h and z=h-3. Denominators are cleared. -/
theorem lowBudgetUniform (R a z : Int) (ha : 0≤a) (hz : 0≤z)
    (hR : 2*(a+z+3)^2≤R) :
    0<2*(2*R-(a+1)*(a+2))^2-
      (4*R+a*a)*((a+2*z+6)^2-4*(z+3)) := by
  let R0 := 2*(a+z+3)^2
  let c := (a+1)*(a+2)
  let n := (a+2*z+6)^2-4*(z+3)
  have hbase : 0<2*(2*R0-c)^2-(4*R0+a*a)*n := by
    have he : 2*(2*R0-c)^2-(4*R0+a*a)*n =
        32*z^3*a+32*z^3+68*z^2*a^2+304*z^2*a+256*z^2+
        44*z*a^3+348*z*a^2+896*z*a+672*z+
        9*a^4+96*a^3+426*a^2+840*a+584 := by
      dsimp [R0,c,n]
      ring
    rw [he]
    positivity
  have hs : 0≤4*R0-2*c-n := by
    have he : 4*R0-2*c-n =4*z*z+12*z*a+28*z+5*a*a+30*a+44 := by
      dsimp [R0,c,n]
      ring
    rw [he]
    positivity
  have hR' : R0≤R := hR
  have hm := mul_nonneg (show 0≤R-R0 by omega)
    (show 0≤8*(R+R0)-8*c-4*n by omega)
  have he : (2*(2*R-c)^2-(4*R+a*a)*n)-
       (2*(2*R0-c)^2-(4*R0+a*a)*n) =
       (R-R0)*(8*(R+R0)-8*c-4*n) := by ring
  change 0<2*(2*R-c)^2-(4*R+a*a)*n
  omega

#print axioms concentratedPairGrowing
#print axioms lowBudgetUniform
#print axioms disjointWeightBudget
#print axioms cheapCapacity
#print axioms cheapTransversal
#print axioms lowBudgetMonotone
#print axioms missingPairWeight
#print axioms sumMul
#print axioms symmetricSum
#print axioms pairMass
#print axioms blockMissCap
#print axioms blockDegreeFloor
#print axioms rankTwoDegree
#print axioms globalBlockBudget
#print axioms concentratedPairImpossible
#print axioms rank22Diagnostic
end V81

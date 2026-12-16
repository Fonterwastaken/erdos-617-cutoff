import ReplacementChains
open Finset
open scoped BigOperators
namespace V77
set_option linter.unusedSectionVars false
variable {V L : Type} [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L]

/-- Minimize a nonnegative weight among independent sets of prescribed
    size. No promise about a bound on individual support cardinalities
    is imposed on the minimizer. -/
theorem minimumWeight (adj : V→V→Prop) (w : V→Nat) (h : Nat)
    (hex : ∃ T : Finset V,V56.Independent adj T ∧ T.card=h) :
    ∃ T : Finset V,V56.Independent adj T ∧ T.card=h ∧
      ∀ S : Finset V,V56.Independent adj S→S.card=h→
        (∑ x∈T,w x)≤∑ x∈S,w x := by
  classical
  let P : Nat→Prop := fun n=>∃ T : Finset V,V56.Independent adj T ∧
    T.card=h ∧ (∑ x∈T,w x)=n
  have he : ∃ n,P n := by
    obtain ⟨T,ht,hc⟩ := hex
    exact ⟨_,T,ht,hc,rfl⟩
  obtain ⟨T,ht,hc,hw⟩ := Nat.find_spec he
  refine ⟨T,ht,hc,?_⟩
  intro S hs hsC
  rw [hw]
  exact Nat.find_min' he ⟨S,hs,hsC,rfl⟩

/-- All tight replacements are nondecreasing in the weight of the
    replaced pivots, when the pivot set minimizes that weight. -/
theorem tightWeight (adj : V→V→Prop)
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (w : V→Nat)
    (hmin : ∀ S : Finset V,V56.Independent adj S→S.card=Fintype.card L→
      (∑ x∈Finset.univ.map p,w x)≤∑ x∈S,w x)
    (T : Finset V) (U : Finset L)
    (ht : V56.Independent adj T) (hc : T.card=U.card)
    (hs : ∀ x∈T,V56.supports adj p x⊆U) :
    (∑ i∈U,w (p i))≤∑ x∈T,w x := by
  classical
  let P := ((Finset.univ : Finset L)\U).map p
  let A := U.map p
  have hPi : V56.Independent adj P := by
    apply V56.independent_mono adj hp
    intro x hx
    obtain ⟨j,_,he⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,he⟩
  have hd : Disjoint T P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hy
    exact (Finset.mem_sdiff.mp hj).2
      (hs x hx ((V56.mem_supports adj p x j).mpr (Or.inl he.symm)))
  have hcross : ∀ x∈T,∀ y∈P,¬adj x y := by
    intro x hx y hy ha
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hy
    subst y
    exact (Finset.mem_sdiff.mp hj).2
      (hs x hx ((V56.mem_supports adj p x j).mpr (Or.inr ha)))
  have hTi := V56.independent_union adj sym T P ht hPi hcross
  have hTc : (T∪P).card=Fintype.card L := by
    have hcP : P.card=Fintype.card L-U.card := by
      change ((Finset.univ\U).map p).card=_
      rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ]
    have hu : U.card≤Fintype.card L := by
      simpa using Finset.card_le_card (Finset.subset_univ U)
    rw [Finset.card_union_of_disjoint hd,hc,hcP]
    omega
  have hAP : Disjoint A P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,hf⟩ := Finset.mem_map.mp hy
    have e : i=j := p.injective (he.trans hf.symm)
    subst j
    exact (Finset.mem_sdiff.mp hj).2 hi
  have he : A∪P=Finset.univ.map p := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx|hx <;>
        obtain ⟨j,_,he⟩ := Finset.mem_map.mp hx <;>
        exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,he⟩
    · intro hx
      obtain ⟨j,_,he⟩ := Finset.mem_map.mp hx
      by_cases hj : j∈U
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨j,hj,he⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr
          ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩,he⟩))
  have hh := hmin (T∪P) hTi hTc
  rw [←he,Finset.sum_union hAP,Finset.sum_union hd] at hh
  have hA : (∑ x∈A,w x)=∑ i∈U,w (p i) := by
    change (∑ x∈U.map p,w x)=_
    rw [Finset.sum_map]
  rw [hA] at hh
  omega

theorem privateWeight (adj : V→V→Prop)
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (w : V→Nat)
    (hmin : ∀ S : Finset V,V56.Independent adj S→S.card=Fintype.card L→
      (∑ x∈Finset.univ.map p,w x)≤∑ x∈S,w x)
    (i : L) (x : V) (hx : x∈V65.privateVertices adj p i) :
    w (p i)≤w x := by
  have hh := tightWeight adj sym p hp w hmin {x} {i}
    (V65.singletonIndependent adj x) (by simp) (by
      intro y hy
      have e := Finset.mem_singleton.mp hy
      subst y
      rw [(V65.mem_private adj p i x).mp hx])
  simpa using hh

/-- A nonadjacent double/private pair can replace the two corresponding
    pivots. Low degree of the double must be paid by the private vertex. -/
theorem doubleWeight (adj : V→V→Prop)
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (w : V→Nat)
    (hmin : ∀ S : Finset V,V56.Independent adj S→S.card=Fintype.card L→
      (∑ x∈Finset.univ.map p,w x)≤∑ x∈S,w x)
    (i j : L) (hij : i≠j) (v y : V)
    (hv : V56.supports adj p v=({i,j}:Finset L))
    (hy : y∈V65.privateVertices adj p j) (hn : ¬adj v y) :
    w (p i)+w (p j)≤w v+w y := by
  classical
  have hs := (V65.mem_private adj p j y).mp hy
  have hne : v≠y := by
    intro he
    subst y
    have h := congrArg Finset.card (hv.symm.trans hs)
    simp [hij] at h
  have h := tightWeight adj sym p hp w hmin {v,y} {i,j}
    (V65.pairIndependent adj sym v y hn) (by simp [hne,hij]) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with e|hx
      · subst x
        rw [hv]
      · have e := Finset.mem_singleton.mp hx
        subst x
        rw [hs]
        simp)
  simpa [hne,hij] using h

/-- Total support incidence equals the size of the pivot family plus
    the sum of its graph degrees. This identity allows an arbitrary
    number of supports per vertex, not just one or two. -/
theorem supportMass (adj : V→V→Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x)
    (hirr : ∀ x,¬adj x x) (p : L ↪ V) :
    (∑ x : V,(V56.supports adj p x).card)=
      Fintype.card L+∑ i : L,((Finset.univ : Finset V).filter (fun x=>adj (p i) x)).card := by
  classical
  have hu : ((Finset.univ : Finset V).biUnion (V56.supports adj p))=Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,iff_true]
    exact ⟨p i,(V56.mem_supports adj p (p i) i).mpr (Or.inl rfl)⟩
  have hi := V56.incidence (V56.supports adj p) (Finset.univ : Finset V)
  rw [hu] at hi
  have he (i : L) : ((Finset.univ : Finset V).filter (fun x=>i∈V56.supports adj p x)).card =
      1+((Finset.univ : Finset V).filter (fun x=>adj (p i) x)).card := by
    have hset : ((Finset.univ : Finset V).filter (fun x=>i∈V56.supports adj p x))=
        insert (p i) ((Finset.univ : Finset V).filter (fun x=>adj (p i) x)) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
        V56.mem_supports]
      constructor
      · rintro (h|h)
        · exact Or.inl h
        · exact Or.inr (sym h)
      · rintro (h|h)
        · exact Or.inl h
        · exact Or.inr (sym h)
    rw [hset,Finset.card_insert_of_notMem]
    · omega
    · simp [hirr]
  rw [hi]
  calc
    _ = ∑ i : L,(1+((Finset.univ : Finset V).filter (fun x=>adj (p i) x)).card) :=
      Finset.sum_congr rfl (fun i _=>he i)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp

/-- Exact scalar consequence of the continuous Turan bounds on a set
    of independence rank at most q. C bounds the cost of each excess
    support beyond two. -/
theorem highSupportPenalty (r h q N C : Int)
    (hq : 1≤q) (hqh : q≤h-1) (hr : h<r) (hC : 0≤C)
    (hcap : r*(h-1)≤C*(r-h+1))
    (hturan : N*(r-q)≤q*r*(r-1)) :
    N≤q*r+C*(q-1) := by
  have hr0 : 0≤r := by omega
  have h1 := mul_le_mul_of_nonneg_left (show r-h+1≤r-q by omega) hC
  have h2 := mul_le_mul_of_nonneg_left hqh hr0
  have h3 : r*q≤C*(r-q) := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0≤q-1 by omega)
  have he : (q*r+C*(q-1))*(r-q)-q*r*(r-1)=
      (C*(r-q)-r*q)*(q-1) := by ring
  have h5 : q*r*(r-1)≤(q*r+C*(q-1))*(r-q) := by nlinarith
  by_contra hn
  have h6 := mul_lt_mul_of_pos_right (show q*r+C*(q-1)<N by omega)
    (show 0<r-q by omega)
  nlinarith

/-- The weighted global degree budget. Private and nonprivate degree
    lower bounds and the full hereditary quota are explicit premises. -/
theorem globalDegreeBudget (r h D E B Q P C d2 priv rest : Int)
    (hB : B=D-1)
    (hpriv : h*r*(r-1)-(2*r-1)*B+Q+r*(D+E)-P≤priv)
    (hrest : D*r-P-C*(E-D)+d2≤rest)
    (hupper : priv+rest≤h*r*(r-1)+r*h*(h-1)+2*h) :
    r*E+D+2*r-1+Q-2*P-C*(E-D)+d2≤r*h*(h-1)+2*h := by
  subst B
  nlinarith

/-- Eliminate incidence mass and high-support penalty when their
    coefficient is nonnegative. b1,b2 are the two largest deficits. -/
theorem topTwoBudget (r h D E Q P C d2 b1 b2 : Int)
    (hED : D≤E) (hcoeff : 0≤r-2*b2-C-1)
    (hP : P≤b1*D+b2*E) (hd2 : 2*D-E≤d2)
    (hglobal : r*E+D+2*r-1+Q-2*P-C*(E-D)+d2≤r*h*(h-1)+2*h) :
    (r+2-2*(b1+b2))*D+2*r-1+Q≤r*h*(h-1)+2*h := by
  have hh := mul_nonneg hcoeff (show 0≤E-D by omega)
  nlinarith

/-- Stronger replacement-anchor inequality from the quota on the whole
    anchor plus all replacement vertices, rather than one-by-one caps.
    Contact and pair counts are doubled to avoid division. -/
theorem aggregateAnchor (r b m u contacts : Int)
    (hdom : r-b≤contacts)
    (hquota : 2*(r-1)*u≤2*m+2*r*u-2*contacts+u*(u-1)) :
    2*(r-b)≤2*m+u*(u+1) := by nlinarith

theorem twoReplacementCost (r b m : Int)
    (h : 2*(r-b)≤2*m+2*(2+1)) :
    r-b-3≤m := by omega

theorem dispersed998 (Q b1 b2 : Int)
    (hQ : Q=73029) (h1 : b1=180) (h2 : b2=95)
    (hbudget : (998+2-2*(b1+b2))*998+2*998-1+Q≤998*20*(20-1)+2*20) :
    False := by subst Q;subst b1;subst b2;omega


/-- Higher supports consume weighted incidence budget. The unit-star
    count from V76 remains sufficient after allowing such supports. -/
theorem weightedRankCap (r h l k B D E t d2 I z p d c : Nat)
    (hh : h=l+k) (hb : l+2*k≤B) (hB : B+1=D)
    (hDE : D≤E) (hEr : E≤r)
    (ht : t≤E-D) (hd2 : d2+t=D)
    (hI : I=2*t+(E-D))
    (hl : l=z+2*p+d+c) (hd : 2*c≤d)
    (hcount : 2*z+3*p+2*d≤d2+I) :
    8*h+4≤7*r := by omega

/-- A reachable replacement closure decomposes into chains of at most
    three ordinary unit labels separated by exceptional branching labels. -/
theorem closureSize (u good bad chains k F : Nat)
    (hu : u=good+bad) (hg : good≤3*chains)
    (hb : bad≤k+F) (hc : chains≤1+k+2*F) :
    u≤4*k+7*F+3 := by omega

theorem weightedSparse (r k F u : Nat)
    (hu : u≤4*k+7*F+3) (hr : r≤3*u+1) :
    r≤12*k+21*F+10 := by omega

/-- In a two-support frame with a strict degree-budget gap, any
    pointwise cap on pivot improvement must pay for that gap. -/
theorem forcedSwap (gap n improvement : Int)
    (hgap : n*improvement<gap)
    (hbudget : gap≤n*improvement) : False := by omega


/-- A low-weight double forces all missed private vertices of its
    alternate to pay the same weight deficit. -/
theorem missedSurplus (adj : V→V→Prop) [DecidableRel adj]
    (sym : ∀ ⦃x y : V⦄,adj x y→adj y x) (p : L ↪ V)
    (hp : V56.Independent adj (Finset.univ.map p))
    (w : V→Nat)
    (hmin : ∀ S : Finset V,V56.Independent adj S→S.card=Fintype.card L→
      (∑ x∈Finset.univ.map p,w x)≤∑ x∈S,w x)
    (i j : L) (hij : i≠j) (v : V) (r : Nat)
    (hv : V56.supports adj p v=({i,j}:Finset L))
    (hr : r≤w (p i)) :
    ((V65.privateVertices adj p j).filter (fun y=>¬adj v y)).card*(r-w v)≤
      ∑ y∈V65.privateVertices adj p j,(w y-w (p j)) := by
  classical
  let A := V65.privateVertices adj p j
  have hh := V56.sumNatMono A
    (fun y=>if ¬adj v y then r-w v else 0)
    (fun y=>w y-w (p j)) (by
      intro y hy
      by_cases hn : adj v y
      · simp [hn]
      · have hb := doubleWeight adj sym p hp w hmin i j hij v y hv hy hn
        simp only [hn,not_false_eq_true,if_true]
        omega)
  rw [←Finset.sum_filter] at hh
  simpa [A] using hh

/-- A double's degree deficit times its total missed private mass
    pays a quadratic fee to the private surplus. -/
theorem deficitFee (r bsum peak d x y t S : Int)
    (hb : bsum≤peak) (ht : t=max 0 (r-d))
    (hcontact : 2*r-bsum≤d+x+y)
    (hfee : t*(x+y)≤S) :
    t*(r-peak+t)≤S := by
  by_cases hd : d≤r
  · have hh : t=r-d := by rw [ht,max_eq_right];omega
    have h := mul_le_mul_of_nonneg_left (show r-peak+t≤x+y by omega)
      (show 0≤t by omega)
    exact h.trans hfee
  · have hh : t=0 := by rw [ht,max_eq_left];omega
    simpa [hh] using hfee

/-- Cauchy's inequality and completing the square bound how much
    total low-degree deficit can exceed the private surplus. -/
theorem surplusQuadratic (D L T S Z : Int)
    (hD : 0<D) (hT : 0≤T) (hZ : Z=max 0 (D-L))
    (hfee : L*T*D+T*T≤D*D*S) :
    4*(T-S)≤Z*Z := by
  have hz : D-L≤Z := by rw [hZ];exact le_max_right _ _
  have hdt : 0≤D*T := mul_nonneg (by omega) hT
  have hm := mul_le_mul_of_nonneg_right hz hdt
  have hs := sq_nonneg (2*T-D*Z)
  have he : 4*(D*D*(T-S))≤D*D*(Z*Z) := by nlinarith
  by_contra hn
  have hp := mul_lt_mul_of_pos_left (show Z*Z<4*(T-S) by omega)
    (mul_pos hD hD)
  nlinarith

/-- The private surplus and double deficit must fit under the actual
    total graph degree quota. This is the scalar terminal for D=E. -/
theorem exchangeDegreeBudget (r h D B Q P priv0 S T rest Z : Int)
    (hB : B=D-1)
    (hpriv : priv0=h*r*(r-1)-(2*r-1)*B+Q+2*r*D-P)
    (hW : r*D-T≤rest)
    (hupper : priv0+S+rest≤h*r*(r-1)+r*h*(h-1)+2*h)
    (hfee : 4*(T-S)≤Z*Z) :
    4*(r*D+D+2*r-1+Q-P-r*h*(h-1)-2*h)≤Z*Z := by
  subst B
  nlinarith

/-- The smaller pivot incidence bounds on the remaining labels
    sharpen the two-largest-deficit estimate. Written sums in the
    hypotheses are explicit scalar quantities. -/
theorem incidenceCorrection (D h B b1 b2 a1 a2 aTail qTail pTail Q P : Int)
    (hb : b2≤b1) (ha : a1≤D)
    (hs : a1+a2+aTail=2*D)
    (hQ : Q=b1*b1+b2*b2+qTail)
    (hP : P=b1*a1+b2*a2+pTail)
    (hrest : b2*(B-b1-b2+h-2)-qTail-(B-b1-b2)≤b2*aTail-pTail) :
    b1*b1+b2*b2+(b2-1)*(B-b1-b2)+b2*(h-2)-(b1+b2)*D≤Q-P := by
  have hh := mul_le_mul_of_nonneg_left ha (show 0≤b1-b2 by omega)
  have hs2 := congrArg (fun x : Int=>b2*x) hs
  nlinarith

/-- Exact full-budget rank-20 concentration without enumeration:
    completing a square gives a quadratic positive for t<=871. -/
theorem fullBudgetRank20 (b1 b2 : Int)
    (h1 : 0≤b1) (h2 : 0≤b2)
    (h : 4*(619717-998*(b1+b2)+b1*b1+b2*b2+
          (b2-1)*(997-b1-b2)+18*b2)≤(b1+b2)*(b1+b2)) :
    872≤b1+b2 := by
  let t := b1+b2
  have ht : 0≤t := by dsimp [t];omega
  by_contra hn
  have hle : t≤871 := by dsimp [t] at *;omega
  have hpos := mul_nonneg (show 0≤871-t by omega) (show 0≤4499+3*t by omega)
  have hp : 906≤3919535-1886*t-3*t*t := by nlinarith
  have hs := sq_nonneg (4*b2+1015-3*t)
  have he :
      8*(619717-998*t+b1*b1+b2*b2+(b2-1)*(997-t)+18*b2)-2*t*t =
      (4*b2+1015-3*t)^2+(3919535-1886*t-3*t*t) := by dsimp [t];ring
  have hb : 4*(619717-998*t+b1*b1+b2*b2+(b2-1)*(997-t)+18*b2)≤t*t := by
    have heq : 997-b1-b2=997-t := by dsimp [t];ring
    rw [heq] at h
    exact h
  nlinarith

theorem fullBudgetTopThree20 (t b3 : Int)
    (ht : 872≤t) (htail : 997-t≤18*b3) :
    879≤t+b3 := by omega

#print axioms missedSurplus
#print axioms deficitFee
#print axioms surplusQuadratic
#print axioms exchangeDegreeBudget
#print axioms incidenceCorrection
#print axioms fullBudgetRank20
#print axioms fullBudgetTopThree20
#print axioms weightedRankCap
#print axioms closureSize
#print axioms weightedSparse
#print axioms forcedSwap
#print axioms minimumWeight
#print axioms tightWeight
#print axioms privateWeight
#print axioms doubleWeight
#print axioms supportMass
#print axioms highSupportPenalty
#print axioms globalDegreeBudget
#print axioms topTwoBudget
#print axioms aggregateAnchor
#print axioms twoReplacementCost
#print axioms dispersed998
end V77

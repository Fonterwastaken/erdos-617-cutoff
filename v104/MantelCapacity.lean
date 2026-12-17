import AnchorMass
namespace V104

/-- If A*t<=1, capacity remains valid after removing private
    mass u from the eligible fraction t. -/
theorem capacityTransfer (A t u : Rat)
    (_hA : 0≤A) (ht : t≤1) (hu : 0≤u) (hut : u≤t)
    (hcap : A*t≤1) :
    u+A*(t-u)≤1 := by
  by_cases h : A≤1
  · have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hut)
    nlinarith
  · have hp := mul_nonneg (show 0≤A-1 by linarith) hu
    nlinarith

theorem tripleCapacity (t u : Rat)
    (_ht0 : 0≤t) (ht : t≤1) (hu : 0≤u) (hut : u≤t) :
    u+3*(1-3*t/4)*(t-u)≤1 := by
  have hh := capacityTransfer (3*(1-3*t/4)) t u
    (by linarith) ht hu hut (by nlinarith [sq_nonneg (3*t/2-1)])
  linarith

theorem weakCapacity (t u : Rat)
    (_ht0 : 0≤t) (ht : t≤1) (hu : 0≤u) (hut : u≤t) :
    u+4*(1-t)*(t-u)≤1 := by
  exact capacityTransfer (4*(1-t)) t u (by linarith) ht hu hut
    (by nlinarith [sq_nonneg (2*t-1)])

theorem mixedCapacity (t u : Rat)
    (_ht0 : 0≤t) (ht : t≤1) (hu : 0≤u) (hut : u≤t) :
    u+(17/5*(1-t)+t/2)*(t-u)≤1 := by
  exact capacityTransfer (17/5*(1-t)+t/2) t u (by linarith) ht hu hut
    (by nlinarith [sq_nonneg (t-17/29)])

/-- Exceptional masses are charged to outside higher-support
    owners. Extend the three ordinary inequalities to all pairs. -/
theorem extendCapacity (D o T U W S Ue Ve Q : Rat)
    (h1 : U+3*(W+S)≤D-o-T)
    (h2 : U+4*W≤D-o-T)
    (h3 : U+17/5*W+2*S≤D-o-T)
    (he : Ue+Ve≤T) (hVe : 0≤Ve) (hQ : Ve≤Q) :
    o+(U+Ue)+3*(W+S+Ve)≤D+2*Q ∧
    o+(U+Ue)+4*W≤D ∧
    o+(U+Ue)+2*(W+S+Ve)+7/5*W≤D+Q := by
  constructor
  · linarith
  constructor <;> linarith

/-- The actual cross-edge budget controls the sum of private
    missed counts and within-group missing pairs together. -/
theorem groupBudget (n x e m K : Rat)
    (hx : x*x≤e) (hk : e+m≤K) :
    n*x+m≤K+n*n/4 := by
  nlinarith [sq_nonneg (x-n/2)]

theorem globalMargin :
    (3/10:Rat)*3+1276*(166/1000000)*(402/1000)=61571877/62500000 ∧
    (61571877/62500000:Rat)<1 := by decide +kernel

theorem tailNumbers20 :
    let A : Rat := 39699/125000
    let B : Rat := -21240199/62500
    let C : Rat := -9934301/125000
    0<A ∧ 0<2*A*1071+B ∧
      A*1071^2+B*1071+C=299401/1250 := by decide +kernel

theorem residual998 (D : Nat)
    (hlo : 316*997<1000*D) (hhi : 396*998>1000*D) :
    316≤D ∧ D≤395 := by omega

#print axioms capacityTransfer
#print axioms tripleCapacity
#print axioms weakCapacity
#print axioms mixedCapacity
#print axioms extendCapacity
#print axioms groupBudget
#print axioms globalMargin
#print axioms tailNumbers20
#print axioms residual998
end V104

import UnifiedPayment
namespace V63

def E : Rat := 1/997
def a : Rat := 47/1000
def B : Rat := 1002/1000
def x0 : Rat := 47012/1000000
def P : Rat := 57/1000
def Sr : Rat := 358/100000
def A0 : Rat := 1-a-E-P
def Z0 : Rat := 1-a
def lightCost (X O : Rat) : Rat :=
  let c := (X+O/2)/(1-X-O/2)
  min (c*B) ((O/A0+x0/Z0)*c*B+(1+O+E)*B*(E/A0+(E+Sr)/Z0))

def corners (t bl bh C Q : Rat) : Bool :=
  decide (0<t ∧ 0<bl ∧ 0<bh ∧ 0<C ∧ 0<Q ∧
    C<V62.pay t (C/bl) ∧ bh*Q<V62.pay t Q ∧ C+bh*Q<V62.pay t (C/bl+Q))

def lightConstants (A X O U QL : Rat) : Bool :=
  let den := 1-X-O/2
  decide (E<X ∧ a*A≤(X-E)^2 ∧ 0<O ∧ O≤U ∧ U≤B ∧
    0<den ∧ a≤X+O/2 ∧ a<O*den ∧ a<B*(1-X-B/2)) &&
  corners (4709/10000-O) (O+x0) (U+X) (lightCost X O) QL

def general (A X O U Vr Vs L QH QL : Rat) : Bool :=
  let Y := A+1/100000
  decide (E<A ∧ A≤Y ∧ (A-E)^2+E^2≤(Y-E)^2 ∧ 0<Vr ∧ Vr≤U ∧ 0<Vs ∧ Vs≤U) &&
  lightConstants A X O U QL &&
  corners (494/1000-Vr) (O+X) (Vs+Y) ((X+O/2)*L) QH

def delta (A X z : Rat) : Rat := 1-z-min X z-(A+a)/4
def auto (A X O U z : Rat) : Bool :=
  decide (0<delta A X z ∧ A<U*(1-X-U/2) ∧ A<B*(1-X-B/2)) &&
  lightConstants A X O U ((a+17*E)/delta A X z)

theorem lowGroupCap (w A a d j E z x : Rat)
    (hw : 0≤w) (hcap : w≤A+a)
    (hquota : (1-z-x)*w≤d*j+E+w*w/4) :
    w*(1-z-x-(A+a)/4)≤d*j+E := by
  have hh := mul_le_mul_of_nonneg_right hcap hw
  nlinarith

theorem aggregateGroup (Q D j E n Delta a : Rat)
    (hD : 0≤D) (hD1 : D≤1) (hj : 0≤j) (hja : j≤a)
    (hE : 0≤E) (hn : n≤17)
    (hquota : Q*Delta≤j*D+n*E) (hDelta : 0<Delta) :
    Q≤(a+17*E)/Delta := by
  apply (le_div_iff₀ hDelta).mpr
  have hh := mul_le_mul_of_nonneg_left hD1 hj
  have hnE := mul_le_mul_of_nonneg_right hn hE
  nlinarith

theorem groupIncidence (q o x m : Rat)
    (h : m≤q*x+q*(o-q)+q*q/4) :
    m≤q*(o+x-3*q/4) := by nlinarith

theorem ownershipBound (A X U B o : Rat)
    (hUB : U<B) (hoB : o≤B)
    (hU : A<U*(1-X-U/2)) (hB : A<B*(1-X-B/2))
    (hquota : o*(1-X-o/2)≤A) : o<U := by
  by_contra hn
  have hU' : A<V60.quad (1/2-X) U := by
    unfold V60.quad
    nlinarith
  have hB' : A<V60.quad (1/2-X) B := by
    unfold V60.quad
    nlinarith
  have hbad := V60.concaveAbove (1/2-X) U B o A hUB (le_of_not_gt hn) hoB hU' hB'
  unfold V60.quad at hbad
  nlinarith

theorem common : P^2>a^2+E ∧ 0<A0 ∧
    Sr^2≥E^2+a*E/4 ∧ (x0-E)^2≥(a-E)^2+E^2 ∧
    (4709:Rat)/10000<(1-E-P)/2 ∧
    2*a*(1/100)+(1/100:Rat)^2≥E ∧
    (494:Rat)/1000<(1-E-1/100)/2 := by decide +kernel

#print axioms lowGroupCap
#print axioms aggregateGroup
#print axioms groupIncidence
#print axioms ownershipBound
#print axioms common
theorem family1 : general (2/10) (98/1000) (54/1000) (55/100) (22/100) (22/100) (2/10) (25/1000) (8/100)=true := by decide +kernel
#print axioms family1
theorem family2 : general (25/100) (110/1000) (55/1000) (55/100) (22/100) (22/100) (2/10) (2/100) (75/1000)=true := by decide +kernel
#print axioms family2
theorem family3 : general (3/10) (120/1000) (56/1000) (50/100) (20/100) (20/100) (20/100) (27/1000) (9/100)=true := by decide +kernel
#print axioms family3
theorem family4 : general (35/100) (130/1000) (56/1000) (50/100) (18/100) (18/100) (20/100) (31/1000) (85/1000)=true := by decide +kernel
#print axioms family4
theorem family5 : general (4/10) (139/1000) (57/1000) (55/100) (17/100) (17/100) (20/100) (32/1000) (6/100)=true := by decide +kernel
#print axioms family5
theorem family6 : general (45/100) (147/1000) (58/1000) (55/100) (14/100) (14/100) (20/100) (35/1000) (55/1000)=true := by decide +kernel
#print axioms family6
theorem family7 : general (5/10) (155/1000) (58/1000) (60/100) (12/100) (12/100) (20/100) (37/1000) (3/100)=true := by decide +kernel
#print axioms family7
theorem family8 : general (6/10) (170/1000) (60/1000) (60/100) (10/100) (10/100) (15/100) (2/100) (2/100)=true := by decide +kernel
#print axioms family8
theorem low1 : auto (2/10) (98/1000) (54/1000) (270/1000) (460/1000)=true := by decide +kernel
#print axioms low1
theorem low2 : auto (25/100) (110/1000) (55/1000) (360/1000) (320/1000)=true := by decide +kernel
#print axioms low2
theorem low3 : auto (3/10) (120/1000) (56/1000) (465/1000) (160/1000)=true := by decide +kernel
#print axioms low3
theorem low4 : auto (32/100) (124/1000) (56/1000) (530/1000) (80/1000)=true := by decide +kernel
#print axioms low4
end V63

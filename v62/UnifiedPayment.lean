import SampledContact
import Mathlib.Tactic.FieldSimp
namespace V62

def pay (t z : Rat) : Rat := t*t/2-2*(max 0 (t/2-z))^2

theorem payZero (t : Rat) (ht : 0≤t) : pay t 0=0 := by
  unfold pay
  rw [sub_zero, max_eq_right (show (0:Rat)≤t/2 by linarith)]
  ring

theorem payForm (t z : Rat) :
    pay t z=2*t*min z (t/2)-2*(min z (t/2))^2 := by
  unfold pay
  by_cases h : z≤t/2
  · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right (le_of_not_ge h),max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
    ring

/-- Concavity of the capped quadratic reserve, proved directly over Rat. -/
theorem payConcave (t x y w : Rat) (hw : 0≤w) (hw1 : w≤1) :
    (1-w)*pay t x+w*pay t y≤pay t ((1-w)*x+w*y) := by
  let a := max 0 (t/2-x)
  let b := max 0 (t/2-y)
  let c := max 0 (t/2-((1-w)*x+w*y))
  have ha0 : 0≤a := le_max_left _ _
  have hb0 : 0≤b := le_max_left _ _
  have hc0 : 0≤c := le_max_left _ _
  have ha : t/2-x≤a := le_max_right _ _
  have hb : t/2-y≤b := le_max_right _ _
  have hw0 : 0≤1-w := sub_nonneg.mpr hw1
  have hn : 0≤(1-w)*a+w*b := add_nonneg (mul_nonneg hw0 ha0) (mul_nonneg hw hb0)
  have h1 := mul_le_mul_of_nonneg_left ha hw0
  have h2 := mul_le_mul_of_nonneg_left hb hw
  have hc : c≤(1-w)*a+w*b := by
    change max 0 (t/2-((1-w)*x+w*y))≤_
    apply max_le hn
    nlinarith
  have hs := mul_nonneg (sub_nonneg.mpr hc) (add_nonneg hn hc0)
  have hj := mul_nonneg (mul_nonneg hw hw0) (sq_nonneg (a-b))
  unfold pay
  change (1-w)*(t*t/2-2*a^2)+w*(t*t/2-2*b^2)≤t*t/2-2*c^2
  nlinarith

/-- A rectangle is paid if its three nonzero corners are paid. -/
theorem boxPayment (t bl bh u v x y : Rat)
    (ht : 0≤t) (hu : 0<u) (hv : 0<v)
    (hx : 0≤x) (hxu : x≤u) (hy : 0≤y) (hyv : y≤v)
    (hL : bl*u≤pay t u) (hH : bh*v≤pay t v)
    (hBoth : bl*u+bh*v≤pay t (u+v)) :
    bl*x+bh*y≤pay t (x+y) := by
  let a := x/u
  let b := y/v
  have ha0 : 0≤a := div_nonneg hx hu.le
  have ha1 : a≤1 := (div_le_iff₀ hu).mpr (by simpa using hxu)
  have hb0 : 0≤b := div_nonneg hy hv.le
  have hb1 : b≤1 := (div_le_iff₀ hv).mpr (by simpa using hyv)
  have hax : a*u=x := by
    dsimp [a]
    field_simp [ne_of_gt hu]
  have hby : b*v=y := by
    dsimp [b]
    field_simp [ne_of_gt hv]
  have h1 := payConcave t 0 u a ha0 ha1
  have h1x : (1-a)*0+a*u=x := by rw [hax]; ring
  rw [h1x,payZero t ht] at h1
  have hLw := mul_le_mul_of_nonneg_left hL ha0
  have hxpay : bl*x≤pay t x := by
    calc
      bl*x = a*(bl*u) := by rw [← hax]; ring
      _ ≤ a*pay t u := hLw
      _ ≤ pay t x := by simpa using h1
  have h2 := payConcave t v (u+v) a ha0 ha1
  have h2x : (1-a)*v+a*(u+v)=x+v := by nlinarith
  rw [h2x] at h2
  have hHw := mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr ha1)
  have hBw := mul_le_mul_of_nonneg_left hBoth ha0
  have hxvpay : bl*x+bh*v≤pay t (x+v) := by
    calc
      bl*x+bh*v = (1-a)*(bh*v)+a*(bl*u+bh*v) := by rw [← hax]; ring
      _ ≤ (1-a)*pay t v+a*pay t (u+v) := add_le_add hHw hBw
      _ ≤ pay t (x+v) := h2
  have h3 := payConcave t x (x+v) b hb0 hb1
  have h3x : (1-b)*x+b*(x+v)=x+y := by nlinarith
  rw [h3x] at h3
  have h3L := mul_le_mul_of_nonneg_left hxpay (sub_nonneg.mpr hb1)
  have h3H := mul_le_mul_of_nonneg_left hxvpay hb0
  calc
    bl*x+bh*y = (1-b)*(bl*x)+b*(bl*x+bh*v) := by rw [← hby]; ring
    _ ≤ (1-b)*pay t x+b*pay t (x+v) := add_le_add h3L h3H
    _ ≤ pay t (x+y) := h3

theorem lightPaid (R b o w S a q l c beta incoming : Rat)
    (hR : 997≤R) (hba : b≤a*R) (hw : 0≤w) (hwl : w≤l*b)
    (hl : 0≤l) (hc : 0≤c) (hown : o-b≤c*b)
    (hquota : V60.quad (q*R+b-o-1) w≤S)
    (hbeta : beta≤V61.reserveK a q l c)
    (hcharge : incoming≤beta*R*w) : incoming≤S := by
  have hs := V61.reserveContact R b o w q S a l c hR hba hw hwl hl hc hown hquota
  have h1 := mul_le_mul_of_nonneg_right hbeta (show 0≤R by linarith)
  have h2 := mul_le_mul_of_nonneg_right h1 hw
  linarith

def E : Rat := 1/997
def a : Rat := 47/1000
def q : Rat := 448/1000
def lam : Rat := 228/100

def constants (A X O U L Q : Rat) : Bool :=
  let Y := A+1/100000
  let den := 1-X-O/2
  let c := (X+O/2)/den
  let K := q-a*(c+lam/2)-E/2
  let t := 494/1000-U
  let bl := O+X
  let bh := U+Y
  let CL := (X+O/2)*L
  let CH := bh*Q
  decide (E<X ∧ a*A≤(X-E)^2 ∧ E<A ∧ A≤Y ∧
    (A-E)^2+E^2≤(Y-E)^2 ∧ 0<O ∧ O≤U ∧ O≤1002/1000 ∧
    0<den ∧ a<O*den ∧ a<(1002:Rat)/1000*(1-X-(1002/1000)/2) ∧
    U+X<K ∧ 0<t ∧ 0<bl ∧ 0<bh ∧ 0<CL ∧ 0<CH ∧ 0<Q ∧
    CL<pay t (CL/bl) ∧ CH<pay t Q ∧ CL+CH<pay t (CL/bl+Q))

theorem commonConstants :
    (57:Rat)/1000*((57:Rat)/1000)>a*a+E ∧
    2*a*(1/100)+(1/100:Rat)^2>E ∧
    (494:Rat)/1000<(1-E-1/100)/2 ∧
    lam/2<(lam*q-1+min 0 (lam-lam*lam/2)*a)*997 ∧
    1<(q-(lam-1)*a)*997 := by decide +kernel

theorem disjunction998 (b o h l m : Nat)
    (hn : ¬ (b≤249 ∧ o≤234 ∧ h≤11 ∧ (l≤199 ∨ m≤166))) :
    250≤b ∨ 235≤o ∨ 12≤h ∨ (200≤l ∧ 167≤m) := by omega
#print axioms payZero
#print axioms payForm
#print axioms payConcave
#print axioms boxPayment
#print axioms lightPaid
#print axioms commonConstants
#print axioms disjunction998
theorem family1 : constants (2/10) (98/1000) (54/1000) (23/100) (2/10) (22/1000)=true := by decide +kernel
#print axioms family1
theorem family2 : constants (25/100) (110/1000) (55/1000) (235/1000) (2/10) (12/1000)=true := by decide +kernel
#print axioms family2
theorem family3 : constants (3/10) (120/1000) (56/1000) (2/10) (2/10) (27/1000)=true := by decide +kernel
#print axioms family3
theorem family4 : constants (35/100) (130/1000) (56/1000) (18/100) (2/10) (31/1000)=true := by decide +kernel
#print axioms family4
theorem family5 : constants (4/10) (139/1000) (57/1000) (17/100) (2/10) (32/1000)=true := by decide +kernel
#print axioms family5
theorem family6 : constants (45/100) (147/1000) (58/1000) (14/100) (2/10) (35/1000)=true := by decide +kernel
#print axioms family6
theorem family7 : constants (5/10) (155/1000) (58/1000) (12/100) (2/10) (37/1000)=true := by decide +kernel
#print axioms family7
end V62

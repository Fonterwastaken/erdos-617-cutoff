import GlobalStability
namespace V92

/-- A small receiver deficit gives a uniform upper bound for the
    weighted incoming mass. The actual-colour moment is a premise. -/
theorem smallMass (a k b B z Z : Rat)
    (ha : 0≤a) (hb : 0≤b) (hB : b≤B) (hz : 0≤z)
    (hmon : 2*a+2*B≤4*k)
    (hden : 0<(a+B)*(a+B)-4*k*B)
    (hZ : B*(a+B)≤((a+B)*(a+B)-4*k*B)*Z)
    (hm : ((a+b)*(a+b)-4*k*b)*z≤b*(a+b)) :
    z≤Z := by
  have hp := mul_nonneg (sub_nonneg.mpr hB)
    (show 0≤4*k-2*a-B-b by linarith)
  have hd : (a+B)*(a+B)-4*k*B≤(a+b)*(a+b)-4*k*b := by nlinarith
  have hn := mul_le_mul hB (show a+b≤a+B by linarith)
    (show 0≤a+b by linarith) (show 0≤B by linarith)
  have hh := (mul_le_mul_of_nonneg_right hd hz).trans (hm.trans (hn.trans hZ))
  by_contra hn'
  have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hn') hden
  exact (not_lt_of_ge hh) ht

/-- Couple the actual ownership constraint, shared occupancy and
    weighted colour moment. Two branches on the receiving deficit
    suffice; no enumeration of support profiles is used. -/
theorem twoBranchPay (c X e k L a B U Z J b o z : Rat)
    (hL : 0<L) (hL2 : L≤2) (hk : 0≤k) (ha : 0≤a)
    (hb : 0≤b) (ho : 0≤o) (hz : 0≤z)
    (hcap : o+z≤c) (hown : L*o≤b) (hBU : B≤L*U)
    (hJ : 0≤J) (hJ1 : J≤1) (hJL : 2-2*k≤J*L)
    (hmon : 2*a+2*B≤4*k)
    (hden : 0<(a+B)*(a+B)-4*k*B)
    (hZ : B*(a+B)≤((a+B)*(a+B)-4*k*B)*Z)
    (hm : ((a+b)*(a+b)-4*k*b)*z≤b*(a+b))
    (hlow : c+2*X+e+(2-L)*U+2*k*Z<1)
    (hhigh : c+2*X+e+2*k*c+(J-1)*B<1) :
    c+2*X+e+2*o+2*k*z-b<1 := by
  by_cases h : b≤B
  · have hzu := smallMass a k b B z Z ha hb h hz hmon hden hZ hm
    have hou : o≤U := by
      by_contra hn
      have hh := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hL
      exact (not_lt_of_ge (hown.trans (h.trans hBU))) hh
    have hh := mul_le_mul_of_nonneg_left hou (sub_nonneg.mpr hL2)
    have hzz := mul_le_mul_of_nonneg_left hzu (show 0≤2*k by linarith)
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left hown hJ
    have h2 := mul_le_mul_of_nonneg_right hJL ho
    have h3 := mul_le_mul_of_nonneg_left hcap (show 0≤2*k by linarith)
    have h4 := mul_le_mul_of_nonpos_left (le_of_lt (lt_of_not_ge h))
      (sub_nonpos.mpr hJ1)
    nlinarith

/-- The extra h mandatory unit deficits can be removed from the
    product row sum in the independent-transversal estimate. -/
theorem rowSquare (d e c eps h : Rat)
    (hd : d≤c) (he : 0≤e) (hee : e≤eps) (hh : 0≤h+1)
    (hD : 0≤d-(h+1)*e)
    (hmon : 2*c*(h+1)≤4*(h-1)) :
    (d-(h+1)*e)*(d-(h+1)*e)+4*(h-1)*e≤
    (c-(h+1)*eps)*(c-(h+1)*eps)+4*(h-1)*eps := by
  have hce : d-(h+1)*e≤c-(h+1)*e := by linarith
  have hsq := mul_le_mul hce hce hD (hD.trans hce)
  have hp := mul_nonneg (sub_nonneg.mpr hee)
    (show 0≤4*(h-1)-2*c*(h+1)+(h+1)*(h+1)*(e+eps) by
      have heps : 0≤eps := he.trans hee
      have hh' := mul_nonneg (mul_nonneg hh hh) (add_nonneg he heps)
      linarith)
  nlinarith

def constantsOK (h c X B U Z J : Rat) : Prop :=
  let e : Rat := 1/997
  let k := 1-1/h
  let L := 1-X-c/2
  let a := 1-X-e
  X*X≥(c-(h+1)*e)*(c-(h+1)*e)+4*(h-1)*e ∧
  2*c*(h+1)≤4*(h-1) ∧
  0<L ∧ L≤2 ∧ 0≤k ∧ 0≤a ∧
  B≤L*U ∧ 0≤J ∧ J≤1 ∧ 2-2*k≤J*L ∧
  2*a+2*B≤4*k ∧ 0<(a+B)*(a+B)-4*k*B ∧
  B*(a+B)≤((a+B)*(a+B)-4*k*B)*Z ∧
  c+2*X+e+(2-L)*U+2*k*Z<1 ∧
  c+2*X+e+2*k*c+(J-1)*B<1

instance (h c X B U Z J : Rat) : Decidable (constantsOK h c X B U Z J) := by
  unfold constantsOK
  infer_instance

theorem rank14Constants :
    constantsOK 14 (169/1000) (11017/40000) (49/1000) (77/1000)
      (92/1000) (224/1000) := by decide +kernel

theorem otherConstants :
    constantsOK 15 (33/200) (3499/12500) (23/500) (1443/20000) (8509/100000) (20913/100000) ∧
    constantsOK 16 (161/1000) (284433/1000000) (11/250) (6929/100000) (8133/100000) (19683/100000) ∧
    constantsOK 18 (77/500) (293963/1000000) (11/250) (1399/20000) (2087/25000) (552/3125) ∧
    constantsOK 20 (73/500) (37881/125000) (39/1000) (6251/100000) (7313/100000) (16027/100000) ∧
    constantsOK 22 (139/1000) (312559/1000000) (39/1000) (789/12500) (3749/50000) (1839/12500) ∧
    constantsOK 30 (11/100) (87527/250000) (3/100) (5043/100000) (2953/50000) (11207/100000) ∧
    constantsOK 40 (37/500) (396927/1000000) (17/1000) (751/25000) (3321/100000) (8833/100000) := by decide +kernel

/-- No gap between the new low-budget branch D/R <= .169 and
    the exact high-budget cover starting at D/r=.168. -/
theorem overlap14 (r D : Nat) (hr : 998≤r) (hD : 169*(r-1)<1000*D) :
    168*r≤1000*D := by omega

theorem rank14Gate (r D : Nat) (hr : 998≤r)
    (hlow : ¬1000*D≤169*(r-1)) (hhigh : ¬168*r≤1000*D) : False :=
  hhigh (overlap14 r D hr (by omega))

#print axioms smallMass
#print axioms twoBranchPay
#print axioms rowSquare
#print axioms rank14Constants
#print axioms otherConstants
#print axioms overlap14
#print axioms rank14Gate
end V92

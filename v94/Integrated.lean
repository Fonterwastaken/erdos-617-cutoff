import FiniteTransversal
import UnitCapacity
namespace V94

/-- Smaller deficit branch: use the actual receiving row's deficit
    in the shifted-product miss bound. -/
theorem smallProduct (b B c Y : Rat)
    (_hb : 0≤b) (hB : b≤B) (hc : 2*B≤c)
    (hY : B*(c-B)≤Y*Y) :
    b*(c-b)≤Y*Y := by
  have hp := mul_nonneg (sub_nonneg.mpr hB)
    (show 0≤c-B-b by linarith)
  nlinarith

theorem generalProduct (b c : Rat) : b*(c-b)≤(c/2)^2 := by
  nlinarith [sq_nonneg (b-c/2)]

/-- Square thresholds for routing a pair of alternate missed lists.
    The actual graph cross-edge upper bound is a separate premise. -/
theorem routingProduct (e b d p q : Rat)
    (he : 0≤e) (hp : 0≤p) (hq : 0≤q)
    (h1 : e+(b-e)^2≤p*p) (h2 : e+(d-e)^2≤q*q) :
    e+(b-e)*(d-e)≤p*q := by
  let a := b-e
  let f := d-e
  have h1' : e+a*a≤p*p := by dsimp [a]; nlinarith
  have h2' : e+f*f≤q*q := by dsimp [f]; nlinarith
  have hm := mul_le_mul h1' h2' (show 0≤e+f*f by nlinarith [sq_nonneg f])
    (show 0≤p*p by nlinarith [sq_nonneg p])
  have heq : (e+a*a)*(e+f*f)-(e+a*f)^2=e*(a-f)^2 := by ring
  have hpen : 0≤e*(a-f)^2 := by positivity
  have hs : (e+a*f)^2≤(p*q)^2 := by nlinarith
  by_contra hn
  have hlt : p*q<e+a*f := by simpa [a,f] using lt_of_not_ge hn
  have hprod := mul_pos (sub_pos.mpr hlt)
    (show 0<e+a*f+p*q by nlinarith [mul_nonneg hp hq])
  nlinarith

/-- With b>=e (positive integer deficit), the chosen rational
    routing threshold bounds the usual square root. -/
theorem thresholdSquarePos (e b delta : Rat)
    (he : 0≤e) (hb : e≤b)
    (hbound : e≤2*b*delta+delta^2) :
    e+(b-e)^2≤(b+delta)^2 := by
  have hh := mul_le_mul (show b-e≤b by linarith)
    (show b-e≤b by linarith) (show 0≤b-e by linarith)
    (show 0≤b by linarith)
  nlinarith

/-- Compare the receiver-specific cost with the same sampled reserve.
    No independent worst-case sender and receiver owner counts. -/
theorem exactDoublePay (c e Y delta k o z : Rat)
    (hk : 1≤2*k) (ho : 0≤o) (hocc : o+z≤c)
    (hbound : (1+2*k)*c+Y+delta+3*e<1) :
    c+Y+delta+3*e+o+2*k*z<1 := by
  have hh := mul_le_mul_of_nonneg_left hocc (show 0≤2*k by linarith)
  have hp := mul_nonneg (show 0≤2*k-1 by linarith) ho
  nlinarith

def constants (c k : Rat) : Prop :=
  let B : Rat := 51/1000
  let e : Rat := 1/997
  let ds : Rat := 4/125
  let dl : Rat := 500/50847
  let Y : Rat := c/2-ds
  0≤Y ∧ 2*B≤c ∧ B*(c-B)≤Y*Y ∧
  e≤ds^2 ∧ e≤2*B*dl ∧
  (3/2+2*k)*c+3*e+dl<1

theorem uniformConstants : constants (141/500) 1 := by
  unfold constants
  decide +kernel

theorem rank18Constants : constants (291/1000) (17/18) := by
  unfold constants
  decide +kernel

/-- Scaling bridges for the already established upper-budget
    exclusions of ranks 16 and 17. -/
theorem overlap17 (r D : Nat) (hr : 998≤r)
    (hlow : 291*(r-1)<1000*D) :
    7*r≤25*D := by omega

theorem exactDoubleRank16or17Gate (r D : Nat) (hr : 998≤r)
    (hlow : ¬1000*D≤291*(r-1)) (hhigh : ¬7*r≤25*D) : False :=
  hhigh (overlap17 r D hr (by omega))

/-- The unified residual window is an implication from the written
    graph exclusions, not a proof of their graph-level hypotheses. -/
theorem residualWindow998 (h : Nat)
    (hlow : 15<h) (hhigh : 7*h+5≤5*998) :
    16≤h ∧ h≤712 := by omega

/-- Paying only ordinary missing pairs is enough when the uncharged
    exceptional family is smaller than the original deficit R. -/
theorem exceptionalNecessary (R total ordinary bad surplus : Nat)
    (hpart : total=ordinary+bad)
    (hs : surplus+R=total)
    (hpay : ordinary≤surplus) : R≤bad := by omega

theorem oneHighImpossible (R D bad : Nat)
    (hr : 997≤R) (hD : 1000*D≤291*R)
    (hbad : 5*bad≤2*R+5*D) (hnecessary : R≤bad) : False := by omega

theorem highMissConstants :
    (291/1000:Rat)^2+64/997<(2/5:Rat)^2 := by decide +kernel

#print axioms exceptionalNecessary
#print axioms oneHighImpossible
#print axioms highMissConstants
#print axioms smallProduct
#print axioms generalProduct
#print axioms routingProduct
#print axioms thresholdSquarePos
#print axioms exactDoublePay
#print axioms uniformConstants
#print axioms rank18Constants
#print axioms overlap17
#print axioms exactDoubleRank16or17Gate
#print axioms residualWindow998
end V94

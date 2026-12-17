import SupportPayment
namespace V100

theorem excessCap19 (d f : Rat) (hd : d≤19/50)
    (hbudget : (49/50-5*d/4)*f≤d*d/2-d+153/500) :
    d+f≤39/100 := by
  have hp : 0<49/50-5*d/4 := by linarith
  by_contra hn
  have hh := mul_lt_mul_of_pos_left
    (show 39/100-d<f by linarith) hp
  have hs := sq_nonneg (d-187/600)
  nlinarith

theorem smallSupportBounds :
    (List.range 12).all (fun n =>
      let s : Rat := ((n+2 : Nat) : Rat)
      decide ((39/100:Rat)≤1-38/100-(39/100)/s-(2/100)*max 0 (s-3)))=true := by
  decide +kernel

theorem largeSupportBounds :
    (List.range 6).all (fun n =>
      let s : Rat := ((n+14 : Nat) : Rat)
      decide ((279/1000:Rat)≤1-38/100-(39/100)/s-(2/100)*max 0 (s-3)))=true := by
  decide +kernel

theorem localLoss19 (L t q S : Rat)
    (hL : 279/1000≤L) (ht : 0≤t)
    (hp : (L+t)*t≤q*S) :
    (39/100)*t≤q*S+(39/100)*(1/125) := by
  have hh := mul_nonneg (sub_nonneg.mpr hL) ht
  have hs := sq_nonneg (t-111/2000)
  nlinarith

/-- Two shared global budgets, rather than one allowance per receiver.
    Z and Q are the already normalized total masses. -/
theorem globalCharge (R M S Z Q c f a b : Rat)
    (hR : 0<R) (ha : 0≤a) (hb : 0≤b)
    (hZ : Z≤c) (hQ : Q≤f)
    (hs : R*(M-S)=1)
    (hm : M-S≤a*Z+b*Q)
    (hstrict : R*(a*c+b*f)<1) : False := by
  have h1 := mul_le_mul_of_nonneg_left hZ ha
  have h2 := mul_le_mul_of_nonneg_left hQ hb
  have hh : M-S≤a*c+b*f := by linarith
  have h3 := mul_le_mul_of_nonneg_left hh hR.le
  linarith

theorem tailNumbers19 :
    let A : Rat := 23691/125000
    let B : Rat := -18997191/62500
    let C : Rat := -9404309/125000
    0<A ∧ 0<2*A*1604+B ∧ 0<A*1604^2+B*1604+C := by decide +kernel

theorem scaleUpper19 (r D : Nat) (hr : 998≤r) (hd : 1000*D<351*r) :
    1000*D≤352*(r-1) := by omega

#print axioms excessCap19
#print axioms smallSupportBounds
#print axioms largeSupportBounds
#print axioms localLoss19
#print axioms globalCharge
#print axioms tailNumbers19
#print axioms scaleUpper19
end V100

import PackedExchanges
namespace V96

/-- Local packed-exchange charge, valid even when L is negative.
    M is a positive local incidence weight, not the global budget E. -/
theorem localLoss (M L t q S : Rat)
    (_hM : 0<M) (ht : 0≤t)
    (hp : (L+t)*t≤q*S) :
    4*M*t≤4*q*S+(max 0 (M-L))^2 := by
  let z := max 0 (M-L)
  have hz : M-L≤z := le_max_right _ _
  have hh := mul_le_mul_of_nonneg_right hz ht
  have hs := sq_nonneg (2*t-z)
  change 4*M*t≤4*q*S+z^2
  nlinarith

theorem localFullPay (M L t q S : Rat)
    (ht : 0≤t) (hL : M≤L) (hp : (L+t)*t≤q*S) :
    M*t≤q*S := by
  have hh := mul_le_mul_of_nonneg_right (show M≤L+t by linarith) ht
  exact hh.trans hp

/-- Improved low-rank envelope: every higher-support unit costs
    at least (1-y) after retaining the exact-double pivot gain. -/
theorem retainExcess (y f f0 A : Rat)
    (hy : y≤1) (hf : f0≤f)
    (h : 0≤A-(1-y)*f) :
    0≤A-(1-y)*f0 := by
  have hh := mul_le_mul_of_nonneg_left hf (show 0≤1-y by linarith)
  linarith

theorem sixSupportSquare :
    (1906/10000:Rat)^2≥15/997+(5/12:Rat)*(226/1000)^2 := by decide +kernel

theorem sixSupportRatio :
    V93.ratioCertificate 16 (226/1000) (248/1000)
      [1000000,792387,734873,691932,649244,601064,541954,461904,333344,27314]=true := by
  decide +kernel

theorem sixSupportPay :
    let c : Rat := 226/1000
    let X : Rat := 1906/10000
    let P : Rat := 248/1000
    let e : Rat := 1/997
    let k : Rat := 15/16
    let a := 1-P-e
    let B : Rat := 93/1000
    let C := 1-2*c-X-P-e
    let p2 := C+2*a-6*k+1
    let p1 := a*a+C*(2*a-4*k)-(2*k-1)*a
    2*a+2*B≤4*k ∧ 0<(a+B)^2-4*k*B ∧
    p2≤0 ∧ p1≤0 ∧ 0<C*a*a+p2*B*B+p1*B ∧
    c+X+P+e+2*k*c-B<1 := by decide +kernel

theorem scaleSix (r D : Nat) (hr : 998≤r) (hd : 1000*D<225*r) :
    1000*D≤226*(r-1) := by omega

theorem rank16TailConstants :
    let A : Rat := 345519/2000000
    let B : Rat := -202250019/1000000
    let C : Rat := -125845481/2000000
    0<A ∧ 0<2*A*1172+B ∧ 0<A*1172^2+B*1172+C := by decide +kernel

#print axioms localLoss
#print axioms localFullPay
#print axioms retainExcess
#print axioms sixSupportSquare
#print axioms sixSupportRatio
#print axioms sixSupportPay
#print axioms scaleSix
#print axioms rank16TailConstants
end V96

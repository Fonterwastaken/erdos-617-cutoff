import LocalPacked
namespace V97

/-- A convex quadratic is nonpositive throughout a closed interval
    if it is nonpositive at both endpoints. -/
theorem convexNonpos (a b d l x u : Rat)
    (ha : 0≤a) (hl : l≤x) (hu : x≤u)
    (hleft : a*l*l+b*l+d≤0) (hright : a*u*u+b*u+d≤0) :
    a*x*x+b*x+d≤0 := by
  by_cases h : l=u
  · have hx : x=l := by linarith
    rw [hx]
    exact hleft
  · have hpos : 0<u-l := by
      have hh : l<u := lt_of_le_of_ne (hl.trans hu) h
      linarith
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hleft
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hright
    have h3 := mul_nonneg (mul_nonneg ha hpos.le)
      (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
    have hid : (u-l)*(a*x*x+b*x+d)=
        (u-x)*(a*l*l+b*l+d)+(x-l)*(a*u*u+b*u+d)-
          a*(u-l)*((x-l)*(u-x)) := by ring
    have hh : (u-l)*(a*x*x+b*x+d)≤0 := by nlinarith
    by_contra hn
    have hp := mul_pos hpos (lt_of_not_ge hn)
    linarith

/-- Scalar sufficient payment with ordinary and exceptional pairs
    in the SAME sample. u is exceptional mass, z is total mass.
    b >= L*o-H*f is the refined owner quota; B and A incorporate
    the two distinct private-contact thresholds. -/
theorem mixedPay (c e k L H f A X P b o z u : Rat)
    (hL : 0≤L) (hL1 : L≤1) (hk : 1≤2*k)
    (hu : 0≤u) (huz : u≤z) (huf : u≤f)
    (ho : 0≤o) (hocc : o+z≤c)
    (hown : L*o≤b+H*f)
    (hB : 0≤X+P-A-L*c+H*f)
    (hsmall : 2*c+e+A-1+(X+P-A-L*c+H*f)+(2*k-1+L)*f≤0)
    (hlarge : (2*c+e+A-1)*c+(2*k-1)*c*c+
        L*f*c+(X+P-A-L*c+H*f)*f≤0) :
    (c+e+o+2*k*z+A-1)*z+(X+P-A-b)*u≤0 := by
  let B := X+P-A-L*c+H*f
  let D := 2*c+e+A-1
  let T := 2*k-1
  have hz : 0≤z := hu.trans huz
  have hzc : z≤c := by linarith
  have hT : 0≤T := by dsimp [T]; linarith
  have hB' : 0≤B := hB
  have hzu : 0≤z-L*u := by
    have hh := mul_le_mul_of_nonneg_right hL1 hu
    linarith
  have hp := mul_nonneg (show 0≤c-o-z by linarith) hzu
  have hq := mul_nonneg (show 0≤b+H*f-L*o by linarith) hu
  have hbound :
      (c+e+o+2*k*z+A-1)*z+(X+P-A-b)*u≤
        D*z+T*z*z+(B+L*z)*u := by
    dsimp [D,T,B]
    nlinarith
  have hcoef : 0≤B+L*z := add_nonneg hB' (mul_nonneg hL hz)
  have hsmall' : D+B+(T+L)*f≤0 := hsmall
  have hlarge' : T*c*c+(D+L*f)*c+B*f≤0 := by
    dsimp [T,D,B]
    nlinarith
  apply hbound.trans
  by_cases h : z≤f
  · have hh := mul_le_mul_of_nonneg_left huz hcoef
    have ht := mul_le_mul_of_nonneg_left h (add_nonneg hT hL)
    have ht' := mul_le_mul_of_nonneg_right ht hz
    have hm := mul_nonpos_of_nonneg_of_nonpos hz hsmall'
    nlinarith
  · have hfz : f≤z := le_of_lt (lt_of_not_ge h)
    have hh := mul_le_mul_of_nonneg_left huf hcoef
    have hf : 0≤f := hu.trans huf
    have hleft := mul_nonpos_of_nonneg_of_nonpos hf hsmall'
    have hleft' : T*f*f+(D+L*f)*f+B*f≤0 := by nlinarith
    have hx := convexNonpos T (D+L*f) (B*f) f z c hT hfz hzc hleft' hlarge'
    nlinarith

/-- The nonprivate missed-pair bound with distinct owner classes.
    m is normalized missing-pair mass. -/
theorem ownerCharge (c Xd X o u b m : Rat)
    (_hu : 0≤u) (ho : 0≤o) (hoc : o≤c)
    (hquota : o-b≤m)
    (hm : m≤Xd*o+(X-Xd)*u+o*o/2) :
    (1-Xd-c/2)*o≤b+(X-Xd)*u := by
  have hp := mul_le_mul_of_nonneg_left hoc ho
  nlinarith

/-- Common rational sufficient conditions. X,P are the higher
    support thresholds, f is the cap on weighted excess. -/
def mixedNumbers (h c f X P : Rat) : Prop :=
  let e : Rat := 1/997
  let k := 1-1/h
  let Xd := c/2+2*e
  let H := X-Xd
  let L := 1-Xd-c/2
  let A := Xd+1/30
  let B := X+P-A-L*c+H*f
  let D := 2*c+e+A-1
  0<f ∧ f≤c ∧ 0≤H ∧ 0≤L ∧ L≤1 ∧ 1≤2*k ∧ 0≤B ∧
  D+B+(2*k-1+L)*f<0 ∧
  (2*k-1)*c*c+(D+L*f)*c+B*f<0

theorem rank16Mixed :
    mixedNumbers 16 (223/1000) (47/1250) (2863/10000) (2799/10000) := by
  unfold mixedNumbers
  decide +kernel

theorem rank17Mixed :
    mixedNumbers 17 (57/250) (29/400) (369/1250) (2889/10000) ∧
    mixedNumbers 17 (1/4) (97/2500) (3099/10000) (3039/10000) ∧
    mixedNumbers 17 (261/1000) (211/10000) (127/400) (3117/10000) ∧
    mixedNumbers 17 (267/1000) (31/2500) (1609/5000) (79/250) ∧
    mixedNumbers 17 (67/250) (77/10000) (129/400) (3167/10000) := by
  unfold mixedNumbers
  decide +kernel

theorem rank18Mixed :
    mixedNumbers 18 (197/1000) (219/2000) (141/500) (1377/5000) ∧
    mixedNumbers 18 (41/200) (979/10000) (1433/5000) (1401/5000) ∧
    mixedNumbers 18 (21/100) (457/5000) (181/625) (177/625) ∧
    mixedNumbers 18 (213/1000) (873/10000) (1457/5000) (2851/10000) ∧
    mixedNumbers 18 (43/200) (849/10000) (1463/5000) (2863/10000) ∧
    mixedNumbers 18 (27/125) (833/10000) (733/2500) (2869/10000) ∧
    mixedNumbers 18 (217/1000) (33/400) (1469/5000) (23/80) := by
  unfold mixedNumbers
  decide +kernel

theorem scale16 (r D : Nat) (hr : 998≤r) (hd : 1000*D<222*r) :
    1000*D≤223*(r-1) := by omega

theorem scale17 (r D : Nat) (hr : 998≤r) (hd : 1000*D<267*r) :
    1000*D≤268*(r-1) := by omega

#print axioms convexNonpos
#print axioms mixedPay
#print axioms ownerCharge
#print axioms rank16Mixed
#print axioms rank17Mixed
#print axioms rank18Mixed
#print axioms scale16
#print axioms scale17
end V97

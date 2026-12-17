import GlobalMass
namespace V101

/-- Count both owner endpoints in owner-owner pairs, and retain
    the disjoint receiver owners. -/
theorem twoOwnerOccupancy (Z1 Z2 owners incidence D : Rat)
    (hcount : Z1+2*Z2≤incidence) (hcap : incidence+owners≤D) :
    Z1+2*Z2+owners≤D := by linarith

/-- On a closed fraction box the actual mixed owner occupancy
    bounds the receiver's owner count. -/
theorem fractionOccupancy (x xl z o c : Rat)
    (hx : xl≤x) (hz : 0≤z) (hocc : o+(1+x)*z≤c) :
    o≤c-(1+xl)*z := by
  have hh := mul_le_mul_of_nonneg_right hx hz
  linarith

/-- Refined contact moment: a private-owner pair needs no ordinary
    alternate-list penalty; support excess controls the remainder. -/
theorem momentBase (e eps b bl x xh z de cost rho f M : Rat)
    (he : e≤eps) (hb : bl≤b) (hxh : x≤xh) (hx1 : xh≤1)
    (hz : 0≤z) (hd : 0≤de) (hbl : 0≤bl)
    (hcost : cost≤(b+de)*x*z+rho*f)
    (hm : (1-e+b)*z-cost≤M) :
    (1-eps+bl*(1-xh)-de*xh)*z-rho*f≤M := by
  have h1 := mul_nonneg (sub_nonneg.mpr hb)
    (show 0≤1-x by linarith)
  have h2 := mul_nonneg (add_nonneg hbl hd) (sub_nonneg.mpr hxh)
  have h3 := mul_nonneg (sub_nonneg.mpr he) hz
  have h4 := mul_nonneg h1 hz
  have h5 := mul_nonneg h2 hz
  nlinarith

/-- A nonnegative reciprocal term plus an affine term is bounded
    by its endpoint maxima on a positive interval. Expressed after
    multiplication by the positive argument to avoid divisions. -/
theorem reciprocalEndpoints (a b B l z u : Rat)
    (hl : 0<l) (hlz : l≤z) (hzu : z≤u) (hB : 0≤B)
    (hleft : (a*l+b)*l+B≤0) (hright : (a*u+b)*u+B≤0) :
    (a*z+b)*z+B≤0 := by
  by_cases he : l=u
  · have hz : z=l := by linarith
    rw [hz]
    exact hleft
  · have hlu : 0<u-l := by
      have hh := lt_of_le_of_ne (hlz.trans hzu) he
      linarith
    have hu : 0<u := by linarith
    have hz : 0<z := by linarith
    have h1 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hu.le (sub_nonneg.mpr hzu)) hleft
    have h2 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hl.le (sub_nonneg.mpr hlz)) hright
    have h3 := mul_nonpos_of_nonneg_of_nonpos hz.le (add_nonpos h1 h2)
    have h4 := mul_nonneg (mul_nonneg hB hlu.le)
      (mul_nonneg (sub_nonneg.mpr hlz) (sub_nonneg.mpr hzu))
    have hid :
        (u-l)*l*u*((a*z+b)*z+B) =
          z*(u*(u-z)*((a*l+b)*l+B)+l*(z-l)*((a*u+b)*u+B))
            - B*(u-l)*((z-l)*(u-z)) := by ring
    have hh : (u-l)*l*u*((a*z+b)*z+B)≤0 := by
      rw [hid]
      linarith
    by_contra hn
    have hp := mul_pos (mul_pos (mul_pos hlu hl) hu) (lt_of_not_ge hn)
    linarith

/-- The global excess charge alone now suffices. -/
theorem excessOnly (R M S Q f lam : Rat)
    (hR : 0<R) (hlam : 0≤lam) (hQ : Q≤f)
    (hs : R*(M-S)=1) (hm : M-S≤lam*Q)
    (hstrict : R*lam*f<1) : False := by
  have hh := mul_le_mul_of_nonneg_left hQ hlam
  have h1 := mul_le_mul_of_nonneg_left (hm.trans hh) hR.le
  nlinarith

theorem upperOverlap19 (r D : Nat) (hr : 998≤r) (hd : 1000*D<351*r) :
    10000*D≤3514*(r-1) := by omega

theorem bandMargins19 :
    (998876637/1000000000:Rat)<1 ∧
    (2497251083/2500000000:Rat)<1 ∧
    (4994897921/5000000000:Rat)<1 ∧
    (9989368389/10000000000:Rat)<1 ∧
    (998976457/1000000000:Rat)<1 ∧
    (1951158/1953125:Rat)<1 ∧
    (249745419/250000000:Rat)<1 ∧
    (49949767/50000000:Rat)<1 ∧
    (79919091/80000000:Rat)<1 := by decide +kernel

#print axioms twoOwnerOccupancy
#print axioms fractionOccupancy
#print axioms momentBase
#print axioms reciprocalEndpoints
#print axioms excessOnly
#print axioms upperOverlap19
#print axioms bandMargins19
end V101

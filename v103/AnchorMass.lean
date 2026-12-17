import PartialCredit
namespace V103

/-- A quota on the owner-free private anchor with a scaled exterior
    sample rules out all masses above a certified cutoff. -/
theorem anchorCut (a pen z Z xi b k : Rat)
    (hpen : 0≤pen) (hxi : xi≤1) (hscale : xi*z=Z)
    (hquota : xi*(a*z-pen)-2*k*Z^2≤b)
    (hbad : b<a*Z-pen-2*k*Z^2) : False := by
  have hp := mul_nonneg (sub_nonneg.mpr hxi) hpen
  have hs : a*(xi*z)=a*Z := congrArg (fun x : Rat => a*x) hscale
  nlinarith

/-- Owner-only excess and the weighted exterior sample use disjoint
    endpoint sets. This is the scalar consequence of that counting. -/
theorem disjointExcess (L o b H own Q f : Rat)
    (hH : 0≤H) (hown : L*o≤b+H*own)
    (hcap : own+Q≤f) :
    L*o+H*Q≤b+H*f := by
  have hh := mul_le_mul_of_nonneg_left hcap hH
  nlinarith

/-- The sender price for private-owner pairs cannot simultaneously
    be large and exhaust all available endpoint weight. -/
theorem privateSender (o m u : Rat)
    (hinc : (o+m)*u≤m) : o*u≤m*(1-u) := by nlinarith

theorem tailNumbers20 :
    let A : Rat := 33259/125000
    let B : Rat := -21243759/62500
    let C : Rat := -9920741/125000
    0<A ∧ 0<2*A*1278+B ∧
      A*1278^2+B*1278+C=12423811/125000 := by decide +kernel

theorem residual998 (D : Nat)
    (hlo : 316*997<1000*D) (hhi : 1000*D<401*998) :
    316≤D ∧ D≤400 := by omega

#print axioms anchorCut
#print axioms disjointExcess
#print axioms privateSender
#print axioms tailNumbers20
#print axioms residual998
end V103

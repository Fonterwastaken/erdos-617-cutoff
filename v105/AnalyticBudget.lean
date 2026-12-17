import MantelCapacity
namespace V105

/-- Completion of the square for the retained pair-exchange gain. -/
theorem gainSquare (eta v k : Rat) :
    4*eta*(k*v-eta*v*v)≤k*k := by
  nlinarith [sq_nonneg (2*eta*v-k)]

/-- Eliminate both ordered-deficit coordinates analytically. -/
theorem eliminateYT (a D F t y : Rat) (ha : 1<a) :
    4*(a-1)*(2*t*y-a*y*y+t*(D-t)+F*y)≤a*D*D+2*D*F+F*F := by
  have hp := mul_nonneg (sub_nonneg.mpr ha.le)
      (sq_nonneg (2*a*y-2*t-F))
  have hq := sq_nonneg (2*(a-1)*t-a*D-F)
  have he :
      a*(a*D*D+2*D*F+F*F-4*(a-1)*(2*t*y-a*y*y+t*(D-t)+F*y))=
      (a-1)*(2*a*y-2*t-F)^2+(2*(a-1)*t-a*D-F)^2 := by ring
  have hh : 0≤a*(a*D*D+2*D*F+F*F-4*(a-1)*(2*t*y-a*y*y+t*(D-t)+F*y)) := by
    rw [he]
    exact add_nonneg hp hq
  by_contra hn
  have hneg : a*D*D+2*D*F+F*F-4*(a-1)*(2*t*y-a*y*y+t*(D-t)+F*y)<0 := by linarith
  have hn' := mul_neg_of_pos_of_neg (show 0<a by linarith) hneg
  exact (not_lt_of_ge hh) hn'

/-- The remaining quadratic depends on D and E=D+F. -/
theorem energyIdentity (a D F : Rat) :
    a*D*D+2*D*F+F*F=(a-1)*D*D+(D+F)^2 := by ring

/-- Nonnegative derivative on the whole cap interval, without
    using differentiation or a floating-point root. -/
theorem capMonotone (c b x X M : Rat) (hb : 0≤b)
    (hx : x≤X) (hM : X≤M) (hcap : 2*b*M≤c) :
    c*x-b*x*x≤c*X-b*X*X := by
  have hh := mul_le_mul_of_nonneg_left (show x+X≤2*M by linarith) hb
  have hp := mul_nonneg (sub_nonneg.mpr hx) (show 0≤c-b*(x+X) by linarith)
  nlinarith

/-- The two types of owner incidence can be charged simultaneously.
    Strong ordinary pairs have a fourth-unit cost globally. -/
theorem globalMantel (Ud Uh W S Vdh Vhh m t : Rat)
    (hd : Ud+4*S+2*W+Vdh≤m)
    (hh : Uh+Vdh+2*Vhh≤t) :
    Ud+Uh+2*(W+S+Vdh+Vhh)+2*S≤m+t := by linarith

theorem finalBounds998 (D : Nat)
    (h20l : 346*997<1000*D) (h20u : 1000*D<396*998) :
    345≤D ∧ D≤395 := by omega

theorem rank22Bounds998 (D : Nat)
    (hl : 260*997<1000*D) (hu : 1000*D<523*998) :
    260≤D ∧ D≤521 := by omega

theorem tailNumbers20 :
    let A : Rat := 602213/2000000
    let B : Rat := -336604533/1000000
    let C : Rat := -159397787/2000000
    0<A ∧ 0<2*A*1119+B ∧
      A*1119^2+B*1119+C=146822413/500000 := by decide +kernel

#print axioms gainSquare
#print axioms eliminateYT
#print axioms energyIdentity
#print axioms capMonotone
#print axioms globalMantel
#print axioms finalBounds998
#print axioms rank22Bounds998
#print axioms tailNumbers20
end V105

import TwoEndpointHull
namespace V102

/-- Uniform weighted-excess cap obtained by a positive quadratic
    separation, rather than a numerical optimization of D+F. -/
theorem excessCap (d f a b M : Rat)
    (ha : 0<a-5*d/4)
    (hgap : 0<a*M-b-(1-a-5*M/4)^2/3)
    (hbudget : (a-5*d/4)*f≤d*d/2-d+b) :
    d+f≤M := by
  by_contra hn
  have hh := mul_lt_mul_of_pos_left
    (show M-d<f by linarith) ha
  have hs := sq_nonneg (d+2*(1-a-5*M/4)/3)
  nlinarith

/-- Retaining a smaller pivot gain remains valid after paying a
    quadratic loss. u,u0 are positive parts at the two gains. -/
theorem gainMonotone (M g g0 u u0 : Rat)
    (_hM : 0<M) (hg : g0≤g) (hu : 0≤u0) (hU : u0≤u)
    (hd : u-u0≤g-g0) (hcap : u+u0≤4*M) :
    4*M*g0-u0*u0≤4*M*g-u*u := by
  have h1 := mul_le_mul hd hcap
    (show 0≤u+u0 by linarith) (show 0≤g-g0 by linarith)
  nlinarith

/-- Chord majorization of the squared positive part, with the
    affine majorization of the positive part as an explicit premise. -/
theorem squareChord (B g u u0 uB : Rat)
    (hB : 0<B) (hg : 0≤g) (hgB : g≤B)
    (hu : 0≤u) (h0 : 0≤u0) (h1 : 0≤uB)
    (hchord : B*u≤(B-g)*u0+g*uB) :
    B*u*u≤(B-g)*u0*u0+g*uB*uB := by
  let w := (B-g)*u0+g*uB
  have hw : 0≤w := add_nonneg
    (mul_nonneg (sub_nonneg.mpr hgB) h0) (mul_nonneg hg h1)
  have hc : B*u≤w := hchord
  have hsq := mul_le_mul hc hc (mul_nonneg hB.le hu) hw
  have hp := mul_nonneg (mul_nonneg hg (sub_nonneg.mpr hgB))
    (sq_nonneg (uB-u0))
  have hid : B*((B-g)*u0*u0+g*uB*uB)-w*w =
      g*(B-g)*(uB-u0)^2 := by dsimp [w]; ring
  have hh : B*(B*u*u)≤B*((B-g)*u0*u0+g*uB*uB) := by nlinarith
  by_contra hn
  exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hB)

/-- Safe cap constants, including the nonzero V78 correction at 22. -/
theorem capNumbers :
    (979/1000:Rat)*(45/100)-342/1000-(1-979/1000-5*(45/100)/4)^2/3>0 ∧
    (978/1000:Rat)*(53/100)-380/1000-(1-978/1000-5*(53/100)/4)^2/3>0 ∧
    (977/1000:Rat)*(67/100)-431/1000-(1-977/1000-5*(67/100)/4)^2/3>0 ∧
    (419/998:Rat)+(8/100)*(54/100)/4≤431/1000 := by decide +kernel

def lossOK (h : Nat) (d M C eta loss base : Rat) : Bool :=
  let delta := M+d-1
  decide (0<M ∧ 0<eta ∧ eta≤1 ∧ base=(max 0 delta)^2/(4*M) ∧
    d+max 0 delta≤2*M ∧
    ((max 0 (delta+d/2))^2-(max 0 delta)^2)/(4*M)≤(1-eta)*d/2) &&
  (List.range (h-2)).all (fun n =>
    let s : Rat := ((n+3:Nat):Rat)
    let L := 1-d-M/s-C*(s-3)
    decide ((max 0 (M-L))^2/(4*M)≤loss*(s-2)))

theorem lossNumbers :
    lossOK 20 (42/100) (45/100) (21/1000) (98/100) (2/1000) 0=true ∧
    lossOK 21 (47/100) (53/100) (22/1000) (88/100) (15/1000) 0=true ∧
    lossOK 22 (54/100) (67/100) (23/1000) (74/100) (71/1000) (441/26800)=true := by
  decide +kernel

theorem tailNumbers20 :
    let A : Rat := 522519/2000000
    let B : Rat := -339904519/1000000
    let C : Rat := -158713481/2000000
    0<A ∧ 0<2*A*1302+B ∧ 0<A*1302^2+B*1302+C := by decide +kernel

theorem tailNumbers21 :
    let A : Rat := 4671/20000
    let B : Rat := -3779271/10000
    let C : Rat := -1666129/20000
    0<A ∧ 0<2*A*1619+B ∧ 0<A*1619^2+B*1619+C := by decide +kernel

theorem residual998 (D : Nat)
    (h20lo : 309*997<1000*D) (h20hi : 1000*D<401*998) :
    309≤D ∧ D≤400 := by omega

#print axioms excessCap
#print axioms gainMonotone
#print axioms squareChord
#print axioms capNumbers
#print axioms lossNumbers
#print axioms tailNumbers20
#print axioms tailNumbers21
#print axioms residual998
end V102

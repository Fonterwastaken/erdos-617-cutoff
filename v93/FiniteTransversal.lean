import JointLowRank
namespace V93

/-- Finite independent-transversal recurrence. The two probability
    inequalities are the explicit combinatorial premises. -/
theorem finiteStep (p pdel loss rho q old : Rat)
    (hq : 0<q) (_hrho : 0≤rho)
    (hstep : pdel-loss≤p)
    (hloss : q*loss≤rho*pdel)
    (hold : q*old=q-rho) :
    old*pdel≤p := by
  have hh := mul_le_mul_of_nonneg_left hstep hq.le
  have heq : q*(old*pdel)=(q-rho)*pdel := by
    rw [←hold]
    ring
  have ht : q*(old*pdel)≤q*p := by nlinarith
  by_contra hn
  exact (not_lt_of_ge ht) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hq)

/-- Convex endpoint bound for the actual per-subset cross quota.
    Mandatory unit deficits are removed before taking the square. -/
theorem rowEndpoint (d e c eps h m : Rat)
    (hd : d≤c) (he : 0≤e) (hee : e≤eps) (hep : 0<eps)
    (_hh : 0≤h+1) (hD : 0≤d-(h+1)*e) :
    (d-(h+1)*e)^2/4+(m-1)*e≤
    max (c*c/4) ((c-(h+1)*eps)^2/4+(m-1)*eps) := by
  have hce : d-(h+1)*e≤c-(h+1)*e := by linarith
  have hsq := mul_le_mul hce hce hD (hD.trans hce)
  let A := c*c/4
  let B := (c-(h+1)*eps)^2/4+(m-1)*eps
  have ha := mul_le_mul_of_nonneg_left (le_max_left A B)
    (show 0≤eps-e by linarith)
  have hb := mul_le_mul_of_nonneg_left (le_max_right A B) he
  have hid : (eps-e)*A+e*B -
      eps*((c-(h+1)*e)^2/4+(m-1)*e)
        = eps*(h+1)^2*e*(eps-e)/4 := by
    dsimp [A,B]
    ring
  have hpen' : 0≤eps*(h+1)^2*e*(eps-e)/4 := by
    have hh' := mul_nonneg (mul_nonneg hep.le (sq_nonneg (h+1))) he
    exact div_nonneg (mul_nonneg hh' (sub_nonneg.mpr hee)) (by norm_num)
  have hc : eps*((c-(h+1)*e)^2/4+(m-1)*e)≤eps*max A B := by nlinarith
  have hf : (c-(h+1)*e)^2/4+(m-1)*e≤max A B := by
    by_contra hn
    exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hep)
  change _ ≤ max A B
  exact (show (d-(h+1)*e)^2/4+(m-1)*e≤
       (c-(h+1)*e)^2/4+(m-1)*e by nlinarith).trans hf

/-- For a fixed receiver, the other rows jointly own at most c-o.
    Its sender denominators can all use that smaller budget. The
    scalar payment below exploits the resulting single o coefficient. -/
theorem coupledPay (c X P e k a B b o z : Rat)
    (_ha : a=1-P-e)
    (hk : 1≤2*k) (hb : 0≤b) (ho : 0≤o) (_hz : 0≤z)
    (hocc : o+z≤c)
    (hm : ((a+b)^2-4*k*b)*z≤b*(a+b))
    (hmon : 2*a+2*B≤4*k)
    (hden : 0<(a+B)^2-4*k*B)
    (hB : 0≤B)
    (h2 : 1-2*c-X-P-e+2*a-6*k+1≤0)
    (h1 : a*a+(1-2*c-X-P-e)*(2*a-4*k)-(2*k-1)*a≤0)
    (hpoly : 0<
      (1-2*c-X-P-e)*a*a+
      (1-2*c-X-P-e+2*a-6*k+1)*B*B+
      (a*a+(1-2*c-X-P-e)*(2*a-4*k)-(2*k-1)*a)*B)
    (hlarge : c+X+P+e+2*k*c-B<1) :
    c+X+P+e+o+2*k*z-b<1 := by
  by_cases h : b≤B
  · have hd0 := mul_nonneg (sub_nonneg.mpr h) (show 0≤4*k-2*a-B-b by linarith)
    have hd : 0<(a+b)^2-4*k*b := by nlinarith
    let C := 1-2*c-X-P-e
    let p2 := C+2*a-6*k+1
    let p1 := a*a+C*(2*a-4*k)-(2*k-1)*a
    have hs : b*b≤B*B := mul_le_mul h h hb hB
    have ht2 := mul_le_mul_of_nonpos_left hs (show p2≤0 by simpa [p2,C] using h2)
    have ht1 := mul_le_mul_of_nonpos_left h (show p1≤0 by simpa [p1,C] using h1)
    have hc3 : 0≤b^3 := by positivity
    have heq : (C+b)*((a+b)^2-4*k*b)-(2*k-1)*b*(a+b)
       = b^3+p2*b*b+p1*b+C*a*a := by
      dsimp [p1,p2,C]
      ring
    have hp : 0<(C+b)*((a+b)^2-4*k*b)-(2*k-1)*b*(a+b) := by
      have hbase : 0<C*a*a+p2*B*B+p1*B := by simpa [C,p2,p1] using hpoly
      nlinarith
    have hh := mul_le_mul_of_nonneg_left hm (show 0≤2*k-1 by linarith)
    have hlt : (2*k-1)*z<C+b := by
      by_contra hn
      have hx := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hd.le
      nlinarith
    linarith
  · have ht := mul_le_mul_of_nonneg_left hocc (show 0≤2*k by linarith)
    have hh := mul_nonneg (show 0≤2*k-1 by linarith) ho
    linarith

def rank15Constants : Prop :=
  let c : Rat := 393/2000
  let X : Rat := 13173/50000
  let P : Rat := 12827/50000
  let e : Rat := 1/997
  let k : Rat := 14/15
  let a := 1-P-e
  let B : Rat := 17/200
  let C := 1-2*c-X-P-e
  let p2 := C+2*a-6*k+1
  let p1 := a*a+C*(2*a-4*k)-(2*k-1)*a
  2*a+2*B≤4*k ∧ 0<(a+B)^2-4*k*B ∧
  p2≤0 ∧ p1≤0 ∧ 0<C*a*a+p2*B*B+p1*B ∧
  c+X+P+e+2*k*c-B<1

theorem rank15Numbers : rank15Constants := by
  unfold rank15Constants
  decide +kernel

/-- Rational lower-ratio certificates, with values rounded down to
    multiples of 1/1000000. Each step is checked by multiplication
    rather than growing a nested rational quotient. -/
def ratioCertificate (h : Nat) (c X : Rat) (qs : List Nat) : Bool :=
  (qs.getD 0 0 == 1000000) &&
  qs.all (fun n => decide (0<n ∧ n≤1000000)) &&
  (List.range (qs.length-1)).all (fun i =>
    let e : Rat := 1/997
    let m : Rat := (i+2 : Nat)
    let rho := max (c*c/4) ((m-1)*e+(c-((h:Rat)+1)*e)^2/4)
    let q : Rat := ((qs.getD i 0 : Nat) : Rat)/1000000
    let qnext : Rat := ((qs.getD (i+1) 0 : Nat) : Rat)/1000000
    decide (rho≤X*X*q*(1-qnext)))

theorem rank15Ratios :
    ratioCertificate 15 (393/2000) (13173/50000)
      [1000000,860929,830203,806513,782912,757911,730860,701127,667842,629650,584237,527186,448609,319817,722]=true ∧
    ratioCertificate 15 (393/2000) (12827/50000)
      [1000000,853325,819323,793224,767207,739448,709057,675093,636171,589955,532000,452370,322282,1434]=true := by
  decide +kernel

theorem overlap15 (r D : Nat) (hr : 998≤r) (hD : 393*(r-1)<2000*D) :
    49*r≤250*D := by omega

theorem rank15Gate (r D : Nat) (hr : 998≤r)
    (hlow : ¬2000*D≤393*(r-1)) (hhigh : ¬49*r≤250*D) : False :=
  hhigh (overlap15 r D hr (by omega))

#print axioms finiteStep
#print axioms rowEndpoint
#print axioms coupledPay
#print axioms rank15Numbers
#print axioms rank15Ratios
#print axioms overlap15
#print axioms rank15Gate
end V93

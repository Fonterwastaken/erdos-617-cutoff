import Init
set_option maxHeartbeats 0
namespace V46
def sq (x : Rat) : Rat := x*x
def reserve (t b : Rat) : Rat := (sq t-sq (max 0 (b-t)))/2
def rate (t z : Rat) : Rat :=
  let x := min z (t/2)
  (2*t*x-2*x*x)/z
def pooled : Bool :=
  let E : Rat := 1/997
  let a : Rat := 34/1000
  let H : Rat := 36/100
  let X : Rat := 112/1000
  let Xh : Rat := 181/1000
  let O : Rat := 4/100
  let U : Rat := 39/100
  let PL : Rat := 6/100
  let PH : Rat := 222/1000
  let B : Rat := 1002/1000
  let S : Rat := 31/10000
  let xll : Rat := 35/1000
  let W : Rat := 25/1000
  let A := 1-a-E-PL
  let Z := 1-a
  let c0 := (X+O/2)/(1-X-O/2)
  let CL := (O/A+xll/Z)*(c0+a)*B+(1+O+E)*B*(E/A+(E+S)/Z)
  let CH := (U/A+X/Z)*((X+U/2)*U+(Xh-X)*W)+E*(1+U+E)*(U/A+10*X/Z)
  let TL := (1-E-PL)/2-O
  decide ((998:Rat)/997<B ∧ E<a ∧ E≤X ∧ E≤Xh ∧ E≤xll ∧
    sq X≥a*H ∧ sq (X-E)≥(a-E)*(H-E)+sq E ∧
    sq Xh≥sq H/4 ∧ sq (Xh-E)≥sq (H/2-E)+sq E ∧
    sq xll≥sq a ∧ sq (xll-E)≥sq (a-E)+sq E ∧
    O*(1-X-O/2)>a ∧ B*(1-X-B/2)>a ∧
    sq PL≥sq a+E+sq E ∧ PL*PH≥a*H+E+sq E ∧ sq PH≥sq H/4+E+sq E ∧
    sq S≥sq E+a*E/4 ∧ 11*a>H ∧ 0<A ∧ A≤Z ∧ H≤U ∧ a≤X+U/2 ∧
    0<TL ∧ CH+CL<reserve TL (U+X)) &&
  (List.range 128).all (fun i =>
    let lo := U*(i:Rat)/128
    let hi := U*((i+1:Nat):Rat)/128
    let t := (1-E-PH)/2-hi+(hi*(1-X)-sq hi/2-(Xh-X)*min W hi)/2
    let bl := O+X
    let bh := max bl (U-lo+Xh)
    let v := U-lo
    let w := min v W
    decide (0<t ∧ 0<w ∧ 0<v ∧ bh<rate t w ∧
      bl+(bh-bl)*w/v<rate t v))
theorem pooledCertificate : pooled = true := by decide +kernel
#print axioms pooledCertificate
end V46

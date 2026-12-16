import Init
namespace V45
def sq (x : Rat) : Rat := x*x
def reserve (t b : Rat) : Rat := (sq t-sq (max 0 (b-t)))/2
def sparse : Bool :=
  let E : Rat := 1/998
  let a : Rat := 34/1000
  let H : Rat := 36/100
  let X : Rat := 112/1000
  let O : Rat := 4/100
  let U : Rat := 39/100
  let PL : Rat := 75/1000
  let PH : Rat := 18/100
  let B : Rat := 1002/1000
  let S : Rat := 75/1000
  let A := 1-a-E-PL
  let Z := 1-a
  let ML := (X+O/2)/(1-X-O/2)*S
  let MH := (X+U/2)*U
  let CH := (U/A+X/Z)*(MH+a*H+E*(1+U+E))
  let TL := (1-E-PL)/2-O
  let TH := (1-E-PH)/2-U+(U*(1-X)-sq U/2)/2
  decide (0<E ∧ E≤X ∧ sq X≥a*H ∧ sq (X-E)≥(a-E)*(H-E)+sq E ∧
    O*(1-X-O/2)>a ∧ B*(1-X-B/2)>a ∧ sq PL≥sq a+E+sq E ∧ PL*PH≥a*H+E+sq E ∧
    0<A ∧ A≤Z ∧ 0<TL ∧ 0<TH ∧ CH+ML<reserve TL (U+X) ∧ ML<reserve TH (O+X))
theorem sparseCertificate : sparse = true := by decide +kernel
theorem cyclic999 : (33:Rat)/998≤34/1000 ∧ (350:Rat)/998≤36/100 ∧
  (66:Rat)/998≤75/1000 ∧ (384:Rat)/998≤39/100 := by decide +kernel
def multi : Bool :=
  let E : Rat := 1/998
  let B : Rat := 1107/1000
  let a : Rat := 105/1000
  let X : Rat := 105006/1000000
  let O : Rat := 126221/1000000
  let t : Rat := 4836/10000
  let S : Rat := 5227/1000000
  let A := 2*(t-a)
  let Z := 1-a
  let M := (X+O/2)*B
  let C := min M ((O/A+X/Z)*M+(1+O+E)*B*(E/A+(E+S)/Z))
  decide (E≤a ∧ a≤X ∧ sq (X-E)≥sq (a-E)+sq E ∧
    0<O ∧ O≤B ∧ O*(1-X-O/2)>a ∧ B*(1-X-B/2)>a ∧
    0≤1-E-2*t ∧ sq (1-E-2*t)≥E+sq E ∧ sq S≥sq E+a*E/4 ∧
    0<A ∧ A≤Z ∧ 0<t-O ∧ C<reserve (t-O) (O+X))
theorem multiCertificate : multi = true := by decide +kernel
theorem goodColours (r b g : Nat) (hr : 999≤r) (hb : 105≤b)
    (h : (b-2)*(r-1)-1≤(r-2)*g) : b-1≤g := by
  by_cases hg : b-1≤g
  · exact hg
  · have hg' : g≤b-2 := by omega
    have hm := Nat.mul_le_mul_left (r-2) hg'
    have hdiff : (r-2)*(b-2)+(b-2)=(b-2)*(r-1) := by
      have hh : r-1=(r-2)+1 := by omega
      rw [hh,Nat.mul_add,Nat.mul_one,Nat.mul_comm (b-2) (r-2)]
    omega
theorem count999 : (105:Nat)*998-1=104789 ∧ 103*998+207=103001 := by decide +kernel
#print axioms sparseCertificate
#print axioms cyclic999
#print axioms multiCertificate
#print axioms goodColours
#print axioms count999
def dense : Bool :=
  let E : Rat := 1/998
  let a : Rat := 34/1000
  let H : Rat := 36/100
  let X : Rat := 112/1000
  let O : Rat := 4/100
  let U : Rat := 39/100
  let PL : Rat := 6/100
  let PH : Rat := 222/1000
  let B : Rat := 1002/1000
  let S : Rat := 31/10000
  let xll : Rat := 35/1000
  let A := 1-a-E-PL
  let Z := 1-a
  let c0 := (X+O/2)/(1-X-O/2)
  let MH := (X+U/2)*U
  let CH := (U/A+X/Z)*(MH+E*(1+U+E))
  let CL := (O/A+xll/Z)*(c0+a)*B+(1+O+E)*B*(E/A+(E+S)/Z)
  let TL := (1-E-PL)/2-O
  decide (sq PL≥sq a+E+sq E ∧ PL*PH≥a*H+E+sq E ∧ a≤xll ∧
    sq (xll-E)≥sq (a-E)+sq E ∧ sq S≥sq E+a*E/4 ∧
    0<A ∧ A≤Z ∧ H≤U ∧ a≤X+U/2 ∧ 0<TL ∧ CH+CL<reserve TL (U+X)) &&
  (List.range 128).all (fun i =>
    let lo := U*(i:Rat)/128
    let hi := U*((i+1:Nat):Rat)/128
    let th := (1-E-PH)/2-hi+(hi*(1-X)-sq hi/2)/2
    decide (0<th ∧ (O+X)*(U-lo)<reserve th (O+X)))
set_option maxHeartbeats 0 in
theorem denseCertificate : dense = true := by decide +kernel
#print axioms denseCertificate
end V45

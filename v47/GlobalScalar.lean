import Init
set_option maxHeartbeats 0
namespace V47Global
def sq (x : Rat) : Rat := x*x
def N (t b : Rat) : Rat := (sq t-sq (max 0 (b-t)))/2
def route (B a X O t S : Rat) : Bool :=
  let E : Rat := 1/997
  let A := 2*(t-a)
  let Z := 1-a
  let M := (X+O/2)*B
  let C := min M ((O/A+X/Z)*M+(1+O+E)*B*(E/A+(E+S)/Z))
  decide (E≤a ∧ a≤X ∧ sq (X-E)≥sq (a-E)+sq E ∧
    0<O ∧ O≤B ∧ (O=B ∨ (O*(1-X-O/2)>a ∧ B*(1-X-B/2)>a)) ∧
    0≤1-E-2*t ∧ sq (1-E-2*t)≥E+sq E ∧ sq S≥sq E+a*E/4 ∧
    0<A ∧ A≤Z ∧ 0<t-O ∧ C<N (t-O) (O+X))
theorem concentration998 : route (1107/1000) (105/1000) (105006/1000000) (126221/1000000) (4836/10000) (523/100000) = true := by decide +kernel
theorem tiny998 : route (195/1000) (195/1000) (195004/1000000) (195/1000) (4836/10000) (707/100000) = true := by decide +kernel
theorem goodColours998 (g : Nat) (h : 102690≤906*(g-1)) : 115≤g := by omega
theorem componentCount998 (g c F : Nat) (hg : 115≤g) (hg2 : g≤998) (hc : 1≤c)
    (h : 104684+c≤F+2*(998-g)) : 102919≤F := by omega
def sparse : Bool :=
  let E : Rat := 1/997
  let a : Rat := 37/1000
  let H : Rat := 36/100
  let X : Rat := 116/1000
  let O : Rat := 43/1000
  let U : Rat := 39/100
  let PL : Rat := 65/1000
  let PH : Rat := 221/1000
  let B : Rat := 1002/1000
  let S : Rat := 75/1000
  let A := 1-a-E-PL
  let Z := 1-a
  let ML := (X+O/2)/(1-X-O/2)*S
  let CH := (U/A+X/Z)*((X+U/2)*U+E*(1+U+E))
  let TL := (1-E-PL)/2-O
  decide (E<a ∧ E≤X ∧ sq X≥a*H ∧ sq (X-E)≥(a-E)*(H-E)+sq E ∧
    O*(1-X-O/2)>a ∧ B*(1-X-B/2)>a ∧ sq PL≥sq a+E+sq E ∧ PL*PH≥a*H+E+sq E ∧
    0<A ∧ A≤Z ∧ H≤U ∧ a≤X+U/2 ∧ 0<TL ∧ CH+ML<N TL (U+X)) &&
  (List.range 128).all (fun i =>
    let lo := U*(i:Rat)/128
    let hi := U*((i+1:Nat):Rat)/128
    let t := (1-E-PH)/2-hi+(hi*(1-X)-sq hi/2)/2
    decide (0<t ∧ min ML ((O+X)*(U-lo)) < N t (O+X)))
theorem sparse998 : sparse=true := by decide +kernel
theorem cyclic998 : (36:Rat)/997≤37/1000 ∧ (350:Rat)/997≤36/100 ∧ (72:Rat)/997≤75/1000 ∧ (387:Rat)/997≤39/100 := by decide +kernel
#print axioms concentration998
#print axioms tiny998
#print axioms goodColours998
#print axioms componentCount998
#print axioms sparse998
#print axioms cyclic998
end V47Global

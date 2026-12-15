import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace V42
def sq (x : Rat) : Rat := x*x
def check (K A Q X p P p3 : Nat) : Bool :=
  let E : Rat := 1/998
  let ep := E+E*E
  let q : Rat := Q
  let j : Rat := min ((K:Rat)-1) (2*q-2)
  let B := ((A:Rat)-q+2)*E
  let x : Rat := (X:Rat)/1000000000
  let v : Rat := (p:Rat)/1000000000
  let w : Rat := (P:Rat)/1000000000
  let z : Rat := (p3:Rat)/1000000000
  let lim := fun n : Rat => min ((n-1)*sq B/(2*n)+ep*n*(n-1)/2) (sq B+4*(n-1)*ep)
  let t := (1-E-w)/2
  let tau := fun o : Rat => t-o+(o*(1-x)-sq o/2)/2
  let beta := fun o : Rat => B-o+x
  let cost := fun o : Rat =>
    let S := B-o
    let H := (A:Rat)*E-o
    min ((x+S/2)*S) (min (v*H+sq S/2) (z*H+sq S/2+sq (max 0 (E+B/2-z))))
  decide (2≤Q ∧ Q≤K ∧ 0≤x ∧ x<1 ∧ 2*(1-x)≥B ∧ 0≤v ∧ 0≤w ∧ 0≤z ∧
    lim q≤sq x ∧ lim j≤sq w ∧ sq B/4+ep≤sq v ∧ sq B/12+3*ep/4≤sq z) &&
  (List.range 64).all (fun i =>
    let lo := B*(i:Rat)/64
    let hi := B*((i+1:Nat):Rat)/64
    let th := tau hi
    let be := beta lo
    let N := (sq th-sq (max 0 (be-th)))/2
    decide (0<th ∧ cost lo<N))
theorem positiveSurplusComparison : (221:Rat)-221*221/(4*999)>208+63/999 := by decide +kernel
theorem balancedSurplusComparison : (223:Rat)-223*223/(4*999)>210 := by decide +kernel
theorem countObstruction (b t c spokes : Nat) (hc : 1≤c) (hct : c≤t)
    (hs : spokes≤b+2) (proper : spokes≤b+1 ∨ 2≤c) :
    t-c+spokes≤b+t := by omega
theorem k16q2 : check 16 220 2 114680224 114680224 114680224 69294814 = true := by decide +kernel
#print axioms k16q2
theorem k16q3 : check 16 220 3 138058555 114198789 155163079 69029278 = true := by decide +kernel
#print axioms k16q3
theorem k16q4 : check 16 220 4 154631978 113717523 186885612 68763932 = true := by decide +kernel
#print axioms k16q4
theorem k16q5 : check 16 220 5 170121279 113236429 220835495 68498781 = true := by decide +kernel
#print axioms k16q5
theorem k16q6 : check 16 220 6 185911577 112755508 257322355 68233825 = true := by decide +kernel
#print axioms k16q6
theorem k16q7 : check 16 220 7 202369375 112274762 295753256 67969067 = true := by decide +kernel
#print axioms k16q7
theorem k16q8 : check 16 220 8 219545801 111794194 313266903 67704510 = true := by decide +kernel
#print axioms k16q8
theorem k16q9 : check 16 220 9 237388263 111313807 318934901 67440155 = true := by decide +kernel
#print axioms k16q9
theorem k16q10 : check 16 220 10 255814979 110833602 318265245 67176006 = true := by decide +kernel
#print axioms k16q10
theorem k16q11 : check 16 220 11 274742516 110353582 317597338 66912065 = true := by decide +kernel
#print axioms k16q11
theorem k16q12 : check 16 220 12 294095431 109873749 316931191 66648333 = true := by decide +kernel
#print axioms k16q12
theorem k16q13 : check 16 220 13 303316064 109394106 316266816 66384814 = true := by decide +kernel
#print axioms k16q13
theorem k16q14 : check 16 220 14 309182784 108914656 315604224 66121510 = true := by decide +kernel
#print axioms k16q14
theorem k16q15 : check 16 220 15 314943425 108435400 314943425 65858424 = true := by decide +kernel
#print axioms k16q15
theorem k16q16 : check 16 220 16 320603706 107956342 314284432 65595559 = true := by decide +kernel
#print axioms k16q16
theorem k15q2 : check 15 222 2 115643592 115643592 115643592 69826453 = true := by decide +kernel
#print axioms k15q2
theorem k15q3 : check 15 222 3 139121079 115161825 156227095 69560540 = true := by decide +kernel
#print axioms k15q3
theorem k15q4 : check 15 222 4 155694787 114680224 187863505 69294814 = true := by decide +kernel
#print axioms k15q4
theorem k15q5 : check 15 222 5 171147448 114198789 221701030 69029278 = true := by decide +kernel
#print axioms k15q5
theorem k15q6 : check 15 222 6 186885612 113717523 258083246 68763932 = true := by decide +kernel
#print axioms k15q6
theorem k15q7 : check 15 222 7 203285847 113236429 296424657 68498781 = true := by decide +kernel
#print axioms k15q7
theorem k15q8 : check 15 222 8 220404443 112755508 314642023 68233825 = true := by decide +kernel
#print axioms k15q8
theorem k15q9 : check 15 222 9 238191432 112274762 313953617 67969067 = true := by decide +kernel
#print axioms k15q9
theorem k15q10 : check 15 222 10 256566252 111794194 313266903 67704510 = true := by decide +kernel
#print axioms k15q10
theorem k15q11 : check 15 222 11 275445914 111313807 312581892 67440155 = true := by decide +kernel
#print axioms k15q11
theorem k15q12 : check 15 222 12 294754997 110833602 311898596 67176006 = true := by decide +kernel
#print axioms k15q12
theorem k15q13 : check 15 222 13 304703142 110353582 311217026 66912065 = true := by decide +kernel
#print axioms k15q13
theorem k15q14 : check 15 222 14 310537193 109873749 310537193 66648333 = true := by decide +kernel
#print axioms k15q14
theorem k15q15 : check 15 222 15 316266816 109394106 309859108 66384814 = true := by decide +kernel
#print axioms k15q15
#print axioms positiveSurplusComparison
#print axioms balancedSurplusComparison
#print axioms countObstruction
end V42

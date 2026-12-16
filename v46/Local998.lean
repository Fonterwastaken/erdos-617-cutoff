import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace V46Local
def sq (x : Rat) : Rat := x*x
def check (K A Q X p P p3 : Nat) : Bool :=
  let E : Rat := 1/997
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
theorem surplus16 : (221:Rat)-221*221/(4*998)>208+63/998 := by decide +kernel
#print axioms surplus16
theorem k16q2 : check 16 220 2 114790867 114790867 114790867 69358879 = true := by decide +kernel
#print axioms k16q2
theorem k16q3 : check 16 220 3 138186109 114308931 155299277 69093055 = true := by decide +kernel
#print axioms k16q3
theorem k16q4 : check 16 220 4 154767576 113827164 187032723 68827422 = true := by decide +kernel
#print axioms k16q4
theorem k16q5 : check 16 220 5 170262371 113345568 220993272 68561983 = true := by decide +kernel
#print axioms k16q5
theorem k16q6 : check 16 220 6 186057499 112864146 257492559 68296740 = true := by decide +kernel
#print axioms k16q6
theorem k16q7 : check 16 220 7 202520201 112382899 295937739 68031696 = true := by decide +kernel
#print axioms k16q7
theorem k16q8 : check 16 220 8 219701910 111901830 313497688 67766851 = true := by decide +kernel
#print axioms k16q8
theorem k16q9 : check 16 220 9 237550148 111420941 319166551 67502210 = true := by decide +kernel
#print axioms k16q9
theorem k16q10 : check 16 220 10 255983153 110940235 318496037 67237774 = true := by decide +kernel
#print axioms k16q10
theorem k16q11 : check 16 220 11 274917471 110459714 317827274 66973545 = true := by decide +kernel
#print axioms k16q11
theorem k16q12 : check 16 220 12 294277619 109979380 317160273 66709527 = true := by decide +kernel
#print axioms k16q12
theorem k16q13 : check 16 220 13 303540760 109499236 316495045 66445721 = true := by decide +kernel
#print axioms k16q13
theorem k16q14 : check 16 220 14 309408371 109019284 315831601 66182131 = true := by decide +kernel
#print axioms k16q14
theorem k16q15 : check 16 220 15 315169952 108539528 315169952 65918758 = true := by decide +kernel
#print axioms k16q15
theorem k16q16 : check 16 220 16 320831217 108059968 314510111 65655606 = true := by decide +kernel
#print axioms k16q16
theorem surplus15 : (223:Rat)-223*223/(4*998)>210 := by decide +kernel
#print axioms surplus15
theorem k15q2 : check 15 222 2 115755238 115755238 115755238 69891092 = true := by decide +kernel
#print axioms k15q2
theorem k15q3 : check 15 222 3 139249783 115272970 156364492 69624892 = true := by decide +kernel
#print axioms k15q3
theorem k15q4 : check 15 222 4 155831584 114790867 188011806 69358879 = true := by decide +kernel
#print axioms k15q4
theorem k15q5 : check 15 222 5 171289746 114308931 221859924 69093055 = true := by decide +kernel
#print axioms k15q5
theorem k15q6 : check 15 222 6 187032723 113827164 258254472 68827422 = true := by decide +kernel
#print axioms k15q6
theorem k15q7 : check 15 222 7 203437827 113345568 296610067 68561983 = true := by decide +kernel
#print axioms k15q7
theorem k15q8 : check 15 222 8 220561663 112864146 314874553 68296740 = true := by decide +kernel
#print axioms k15q8
theorem k15q9 : check 15 222 9 238354380 112382899 314185274 68031696 = true := by decide +kernel
#print axioms k15q9
theorem k15q10 : check 15 222 10 256735439 111901830 313497688 67766851 = true := by decide +kernel
#print axioms k15q10
theorem k15q11 : check 15 222 11 275621831 111420941 312811808 67502210 = true := by decide +kernel
#print axioms k15q11
theorem k15q12 : check 15 222 12 294938098 110940235 312127643 67237774 = true := by decide +kernel
#print axioms k15q12
theorem k15q13 : check 15 222 13 304929592 110459714 311445205 66973545 = true := by decide +kernel
#print axioms k15q13
theorem k15q14 : check 15 222 14 310764507 109979380 310764507 66709527 = true := by decide +kernel
#print axioms k15q14
theorem k15q15 : check 15 222 15 316495045 109499236 310085558 66445721 = true := by decide +kernel
#print axioms k15q15
theorem surplus17 : (255:Rat)-255*255/(4*998)>238+67/998 := by decide +kernel
#print axioms surplus17
theorem k17q2 : check 17 254 2 131263957 131263957 131263957 78496805 = true := by decide +kernel
#print axioms k17q2
theorem k17q3 : check 17 254 3 156451191 130777339 173701285 78225596 = true := by decide +kernel
#print axioms k17q3
theorem k17q4 : check 17 254 4 173152014 130290835 204156076 77954518 = true := by decide +kernel
#print axioms k17q4
theorem k17q5 : check 17 254 5 188128776 129804444 236308028 77683573 = true := by decide +kernel
#print axioms k17q5
theorem k17q6 : check 17 254 6 203122743 129318169 271063074 77412763 = true := by decide +kernel
#print axioms k17q6
theorem surplus18 : (292:Rat)-292*292/(4*998)>270+71/998 := by decide +kernel
#print axioms surplus18
theorem k18q2 : check 18 291 2 149338075 149338075 149338075 88613166 = true := by decide +kernel
#print axioms k18q2
theorem k18q3 : check 18 291 3 176675801 148848027 194297891 88337901 = true := by decide +kernel
#print axioms k18q3
end V46Local

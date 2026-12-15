import Init
namespace V41Local
def check (Q X p P : Nat) : Bool :=
  let E : Rat := 1/998
  let ep := E+E*E
  let q : Rat := Q
  let j : Rat := min 11 (2*q-2)
  let B := (136-q)*E
  let x : Rat := (X:Rat)/1000000000
  let v : Rat := (p:Rat)/1000000000
  let w : Rat := (P:Rat)/1000000000
  let tau := (1-E-w)/2-B
  let beta := B+x
  let M := min ((x+B/2)*B) (v*134*E+B*B/2)
  let d := max 0 (beta-tau)
  let N := (tau*tau-d*d)/2
  decide (2≤Q ∧ Q≤12 ∧ 0≤x ∧ 0≤v ∧ 0≤w ∧
    B*B/2+ep*q*(q-1)/2≤x*x ∧ B*B/4+ep≤v*v ∧
    B*B/2+ep*j*(j-1)/2≤w*w ∧ 0<tau ∧ M<N)

theorem surplusComparison : (135:Rat)- (135*135/4+25)/999 > 130 := by decide +kernel
theorem q2 : check 2 100085105 74229496 100085105 = true := by decide +kernel
#print axioms q2
theorem q3 : check 3 109036730 73776692 122057497 = true := by decide +kernel
#print axioms q3
theorem q4 : check 4 121511321 73324515 154246793 = true := by decide +kernel
#print axioms q4
theorem q5 : check 5 136546716 72872977 191570222 = true := by decide +kernel
#print axioms q5
theorem q6 : check 6 153391728 72422089 231558336 = true := by decide +kernel
#print axioms q6
theorem q7 : check 7 171513996 71971864 252030402 = true := by decide +kernel
#print axioms q7
theorem q8 : check 8 190549446 71522314 251774319 = true := by decide +kernel
#print axioms q8
theorem q9 : check 9 210250194 71073452 251519972 = true := by decide +kernel
#print axioms q9
theorem q10 : check 10 230445674 70625292 251267365 = true := by decide +kernel
#print axioms q10
theorem q11 : check 11 251016504 70177846 251016504 = true := by decide +kernel
#print axioms q11
theorem q12 : check 12 271877498 69731129 250767394 = true := by decide +kernel
#print axioms q12
#print axioms surplusComparison
end V41Local

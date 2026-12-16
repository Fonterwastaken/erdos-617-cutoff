import Init
set_option maxHeartbeats 0
namespace V44
def sq (x : Rat) : Rat := x*x
def pairs (n : Nat) : Rat := (n:Rat)*((n:Rat)-1)/2
def margin (r : Rat) (b t s c d M W : Nat) : Rat :=
  let o := b-t
  let m := (if b=1 then 2*(o:Rat) else (o:Rat)*(1+(c:Rat)/1000*r))+pairs o
  let ell := r/(d:Rat)
  if t=0 then r-b-m-(s:Rat)*((s:Rat)+1)/2-ell
  else if t=1 then r-b-(s:Rat)/((s:Rat)+1)*(m+r-1+pairs (s+1))-ell
  else ((t:Rat)+1)*(r-b)-(M:Rat)*ell-m-(r-1)*t-max 0 ((1-(t:Rat))*(W:Rat)+pairs W)
def check (K b t c d M W : Nat) : Bool :=
  let s := K+1
  decide (0 < margin 999 b t s c d M W ∧
    margin 999 b t s c d M W ≤ margin 1000 b t s c d M W ∧
    (b=1 ∨ (sq ((c:Rat)/1000*999) ≥ ((b:Rat)-1)*997+1 ∧
      2*sq ((c:Rat)/1000)*999≥(b:Rat)-1)))
def crossCheck (b d : Nat) : Bool :=
  decide (sq ((999:Rat)/d) > 998+sq ((b:Rat)-1) ∧ (1998:Rat)/sq (d:Rat)>1)
theorem smallCapacity : (25:Nat)*26+26*25/2 < 998 := by decide +kernel
theorem goodColours (r g : Nat) (hr : 999≤r) (h : 24*(r-1)-1≤(r-3)*g) : 25≤g := by
  by_cases hg : 25≤g
  · exact hg
  · have h24 : g≤24 := by omega
    have hm := Nat.mul_le_mul_left (r-3) h24
    omega
theorem fullCliqueCount (r g F : Nat) (hr : 999≤r) (hg : 25≤g) (hg' : g≤r-1)
    (h : 26*(r-1)-1≤F+2*(r-1-g)) : 24*(r-1)+49≤F := by omega
theorem hallBudget (r K U n removed : Nat) (hn : n=K*r+1+U) (hd : removed≤U) : K*r+1≤n-removed := by omega
#print axioms smallCapacity
#print axioms goodColours
#print axioms fullCliqueCount
#print axioms hallBudget
theorem cross9_1_1 : crossCheck 1 31 = true := by decide +kernel
#print axioms cross9_1_1
theorem f9_1_1_1_0 : check 9 1 0 0 31 0 0 = true := by decide +kernel
#print axioms f9_1_1_1_0
theorem f9_1_1_1_1 : check 9 1 1 0 31 0 0 = true := by decide +kernel
#print axioms f9_1_1_1_1
theorem cross3_2_2 : crossCheck 2 31 = true := by decide +kernel
#print axioms cross3_2_2
theorem f3_2_2_1_0 : check 3 1 0 0 31 0 0 = true := by decide +kernel
#print axioms f3_2_2_1_0
theorem f3_2_2_1_1 : check 3 1 1 0 31 0 0 = true := by decide +kernel
#print axioms f3_2_2_1_1
theorem f3_2_2_2_0 : check 3 2 0 32 31 0 0 = true := by decide +kernel
#print axioms f3_2_2_2_0
theorem f3_2_2_2_1 : check 3 2 1 32 31 0 0 = true := by decide +kernel
#print axioms f3_2_2_2_1
theorem f3_2_2_2_2 : check 3 2 2 32 31 15 29 = true := by decide +kernel
#print axioms f3_2_2_2_2
theorem cross2_3_3 : crossCheck 3 31 = true := by decide +kernel
#print axioms cross2_3_3
theorem f2_3_3_1_0 : check 2 1 0 0 31 0 0 = true := by decide +kernel
#print axioms f2_3_3_1_0
theorem f2_3_3_1_1 : check 2 1 1 0 31 0 0 = true := by decide +kernel
#print axioms f2_3_3_1_1
theorem f2_3_3_2_0 : check 2 2 0 32 31 0 0 = true := by decide +kernel
#print axioms f2_3_3_2_0
theorem f2_3_3_2_1 : check 2 2 1 32 31 0 0 = true := by decide +kernel
#print axioms f2_3_3_2_1
theorem f2_3_3_2_2 : check 2 2 2 32 31 10 15 = true := by decide +kernel
#print axioms f2_3_3_2_2
theorem f2_3_3_3_0 : check 2 3 0 45 31 0 0 = true := by decide +kernel
#print axioms f2_3_3_3_0
theorem f2_3_3_3_1 : check 2 3 1 45 31 0 0 = true := by decide +kernel
#print axioms f2_3_3_3_1
theorem f2_3_3_3_2 : check 2 3 2 45 31 10 15 = true := by decide +kernel
#print axioms f2_3_3_3_2
theorem f2_3_3_3_3 : check 2 3 3 45 31 20 24 = true := by decide +kernel
#print axioms f2_3_3_3_3
theorem cross7_2_1 : crossCheck 2 31 = true := by decide +kernel
#print axioms cross7_2_1
theorem f7_2_1_1_0 : check 7 1 0 0 31 0 0 = true := by decide +kernel
#print axioms f7_2_1_1_0
theorem f7_2_1_1_1 : check 7 1 1 0 31 0 0 = true := by decide +kernel
#print axioms f7_2_1_1_1
theorem f7_2_1_2_0 : check 7 2 0 32 31 0 0 = true := by decide +kernel
#print axioms f7_2_1_2_0
theorem f7_2_1_2_1 : check 7 2 1 32 31 0 0 = true := by decide +kernel
#print axioms f7_2_1_2_1
theorem cross5_3_1 : crossCheck 3 31 = true := by decide +kernel
#print axioms cross5_3_1
theorem f5_3_1_1_0 : check 5 1 0 0 31 0 0 = true := by decide +kernel
#print axioms f5_3_1_1_0
theorem f5_3_1_1_1 : check 5 1 1 0 31 0 0 = true := by decide +kernel
#print axioms f5_3_1_1_1
theorem f5_3_1_2_0 : check 5 2 0 32 31 0 0 = true := by decide +kernel
#print axioms f5_3_1_2_0
theorem f5_3_1_2_1 : check 5 2 1 32 31 0 0 = true := by decide +kernel
#print axioms f5_3_1_2_1
theorem f5_3_1_3_0 : check 5 3 0 45 31 0 0 = true := by decide +kernel
#print axioms f5_3_1_3_0
theorem f5_3_1_3_1 : check 5 3 1 45 31 0 0 = true := by decide +kernel
#print axioms f5_3_1_3_1
theorem cross3_4_2 : crossCheck 4 31 = true := by decide +kernel
#print axioms cross3_4_2
theorem f3_4_2_1_0 : check 3 1 0 0 31 0 0 = true := by decide +kernel
#print axioms f3_4_2_1_0
theorem f3_4_2_1_1 : check 3 1 1 0 31 0 0 = true := by decide +kernel
#print axioms f3_4_2_1_1
theorem f3_4_2_2_0 : check 3 2 0 32 31 0 0 = true := by decide +kernel
#print axioms f3_4_2_2_0
theorem f3_4_2_2_1 : check 3 2 1 32 31 0 0 = true := by decide +kernel
#print axioms f3_4_2_2_1
theorem f3_4_2_2_2 : check 3 2 2 32 31 15 29 = true := by decide +kernel
#print axioms f3_4_2_2_2
theorem f3_4_2_3_0 : check 3 3 0 45 31 0 0 = true := by decide +kernel
#print axioms f3_4_2_3_0
theorem f3_4_2_3_1 : check 3 3 1 45 31 0 0 = true := by decide +kernel
#print axioms f3_4_2_3_1
theorem f3_4_2_3_2 : check 3 3 2 45 31 15 29 = true := by decide +kernel
#print axioms f3_4_2_3_2
theorem f3_4_2_4_0 : check 3 4 0 55 31 0 0 = true := by decide +kernel
#print axioms f3_4_2_4_0
theorem f3_4_2_4_1 : check 3 4 1 55 31 0 0 = true := by decide +kernel
#print axioms f3_4_2_4_1
theorem f3_4_2_4_2 : check 3 4 2 55 31 15 29 = true := by decide +kernel
#print axioms f3_4_2_4_2
theorem cross2_4_3 : crossCheck 4 31 = true := by decide +kernel
#print axioms cross2_4_3
theorem f2_4_3_1_0 : check 2 1 0 0 31 0 0 = true := by decide +kernel
#print axioms f2_4_3_1_0
theorem f2_4_3_1_1 : check 2 1 1 0 31 0 0 = true := by decide +kernel
#print axioms f2_4_3_1_1
theorem f2_4_3_2_0 : check 2 2 0 32 31 0 0 = true := by decide +kernel
#print axioms f2_4_3_2_0
theorem f2_4_3_2_1 : check 2 2 1 32 31 0 0 = true := by decide +kernel
#print axioms f2_4_3_2_1
theorem f2_4_3_2_2 : check 2 2 2 32 31 10 15 = true := by decide +kernel
#print axioms f2_4_3_2_2
theorem f2_4_3_3_0 : check 2 3 0 45 31 0 0 = true := by decide +kernel
#print axioms f2_4_3_3_0
theorem f2_4_3_3_1 : check 2 3 1 45 31 0 0 = true := by decide +kernel
#print axioms f2_4_3_3_1
theorem f2_4_3_3_2 : check 2 3 2 45 31 10 15 = true := by decide +kernel
#print axioms f2_4_3_3_2
theorem f2_4_3_3_3 : check 2 3 3 45 31 20 24 = true := by decide +kernel
#print axioms f2_4_3_3_3
theorem f2_4_3_4_0 : check 2 4 0 55 31 0 0 = true := by decide +kernel
#print axioms f2_4_3_4_0
theorem f2_4_3_4_1 : check 2 4 1 55 31 0 0 = true := by decide +kernel
#print axioms f2_4_3_4_1
theorem f2_4_3_4_2 : check 2 4 2 55 31 10 15 = true := by decide +kernel
#print axioms f2_4_3_4_2
theorem f2_4_3_4_3 : check 2 4 3 55 31 20 24 = true := by decide +kernel
#print axioms f2_4_3_4_3
theorem cross16_8_0 : crossCheck 8 30 = true := by decide +kernel
#print axioms cross16_8_0
theorem f16_8_0_1_0 : check 16 1 0 0 30 0 0 = true := by decide +kernel
#print axioms f16_8_0_1_0
theorem f16_8_0_2_0 : check 16 2 0 32 30 0 0 = true := by decide +kernel
#print axioms f16_8_0_2_0
theorem f16_8_0_3_0 : check 16 3 0 45 30 0 0 = true := by decide +kernel
#print axioms f16_8_0_3_0
theorem f16_8_0_4_0 : check 16 4 0 55 30 0 0 = true := by decide +kernel
#print axioms f16_8_0_4_0
theorem f16_8_0_5_0 : check 16 5 0 64 30 0 0 = true := by decide +kernel
#print axioms f16_8_0_5_0
theorem f16_8_0_6_0 : check 16 6 0 71 30 0 0 = true := by decide +kernel
#print axioms f16_8_0_6_0
theorem f16_8_0_7_0 : check 16 7 0 78 30 0 0 = true := by decide +kernel
#print axioms f16_8_0_7_0
theorem f16_8_0_8_0 : check 16 8 0 84 30 0 0 = true := by decide +kernel
#print axioms f16_8_0_8_0
theorem cross12_9_0 : crossCheck 9 30 = true := by decide +kernel
#print axioms cross12_9_0
theorem f12_9_0_1_0 : check 12 1 0 0 30 0 0 = true := by decide +kernel
#print axioms f12_9_0_1_0
theorem f12_9_0_2_0 : check 12 2 0 32 30 0 0 = true := by decide +kernel
#print axioms f12_9_0_2_0
theorem f12_9_0_3_0 : check 12 3 0 45 30 0 0 = true := by decide +kernel
#print axioms f12_9_0_3_0
theorem f12_9_0_4_0 : check 12 4 0 55 30 0 0 = true := by decide +kernel
#print axioms f12_9_0_4_0
theorem f12_9_0_5_0 : check 12 5 0 64 30 0 0 = true := by decide +kernel
#print axioms f12_9_0_5_0
theorem f12_9_0_6_0 : check 12 6 0 71 30 0 0 = true := by decide +kernel
#print axioms f12_9_0_6_0
theorem f12_9_0_7_0 : check 12 7 0 78 30 0 0 = true := by decide +kernel
#print axioms f12_9_0_7_0
theorem f12_9_0_8_0 : check 12 8 0 84 30 0 0 = true := by decide +kernel
#print axioms f12_9_0_8_0
theorem f12_9_0_9_0 : check 12 9 0 90 30 0 0 = true := by decide +kernel
#print axioms f12_9_0_9_0
/-- The arithmetic underlying the positive-component pigeonhole. -/
theorem sumCapacity (r a b n m : Nat) (hn : n≤r*a) (hm : m≤r*b) :
    n+m≤r*(a+b) := by
  rw [Nat.mul_add]
  omega
#print axioms sumCapacity
end V44

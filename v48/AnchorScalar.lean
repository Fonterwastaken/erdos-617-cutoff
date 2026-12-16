import Init
namespace V48
theorem packBound (X Y Z D Delta : Nat)
    (hD : D=2*X+Y) (hDelta : Delta=X+Y+Z) : D+2*Z≤2*Delta := by omega
theorem anchorThreshold (r c D Delta Z : Nat)
    (hD : c*(r+1)≤D) (hpack : D+2*Z≤2*Delta)
    (hthreshold : 2*Delta<c*(r+1)+2*Z) : False := by omega
theorem extraThreshold998 : 998*997/2 < 706*705 := by decide +kernel
theorem sufficient998 : 2*489526<980*999+2*17 ∧ 998*997/2-489526=7977 := by decide +kernel
def selected (b : Bool) : Nat := if b then 1 else 0
theorem freePair (a b : Bool) :
    1+selected a+selected (!b)≤2 ↔ (a=true → b=true) := by
  cases a <;> cases b <;> decide
theorem baseTwo (a b : Bool) :
    2+selected a+selected (!b)≤2 ↔ a=false ∧ b=true := by
  cases a <;> cases b <;> decide
theorem objective (n h D degreeSum : Nat) (hs : h≤n) (hd : degreeSum=n-h+D) :
    degreeSum-(n-h)=D := by omega
#print axioms packBound
#print axioms anchorThreshold
#print axioms extraThreshold998
#print axioms sufficient998
#print axioms freePair
#print axioms baseTwo
#print axioms objective
end V48

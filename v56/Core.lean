import Init
namespace V56
theorem excessIdentity (BH BL DH DL M T : Nat)
    (h : DH+DL+M=BH+BL+1) (ht : T+DL=BL) (hh : DH<BH) :
    T+2≤M := by omega
theorem excessIdentity17 (BH BL DH DL M T : Nat)
    (h : DH+DL+M=BH+BL+1) (ht : T+DL=BL) (hh : DH≤BH) :
    T+1≤M := by omega
theorem extensionSize (h t u l p : Nat) (ht : t=u+1)
    (hp : u+l+p=h) : t+l+p=h+1 := by omega
theorem capacityReserve (d b : Nat) (h : d<b) : d≤b-1 := by omega
theorem cross998 : (997:Nat)+45*45<55*55 := by decide +kernel
theorem missed998 (b m s listSize : Nat)
    (hb : b≤46) (hm : s*(s+1)≤342)
    (h : 998≤b+m+s*(s+1)/2+listSize) (hl : listSize≤54) : 727≤m := by omega
theorem crude998 : (46:Nat)^2+46*45/2=3151 ∧ 3151>726 := by decide +kernel
#print axioms excessIdentity
#print axioms excessIdentity17
#print axioms extensionSize
#print axioms capacityReserve
#print axioms cross998
#print axioms missed998
#print axioms crude998
/-- Strict unrestricted Hall capacity does not imply restricted cheap capacity.
The following numbers are a support/cost profile, not a graph realization. -/
theorem cheapCut998 :
    (47:Nat)<46+46 ∧ 46<47 ∧ 20≤46 ∧ 46<100 ∧
    (20-1)*(100-1)≤(46-1)*(46-1)+1 ∧
    997≤47*20+47*47/4 := by decide +kernel
theorem forcedBoundary (B D F : Nat) (hD : D<B) (hF : B<D+F) :
    B-D+1≤F ∧ 2≤F := by omega
#print axioms cheapCut998
#print axioms forcedBoundary
end V56

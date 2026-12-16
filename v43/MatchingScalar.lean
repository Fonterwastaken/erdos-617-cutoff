import Init
namespace V43
def sq (x : Rat) : Rat := x*x
theorem rootMissAt999 : sq ((9:Rat)/100*999) >= 8*(999-2)+1 := by decide +kernel
theorem rootRouteAt999 : sq ((34:Rat)/1000*999) >= 999+63 := by decide +kernel
theorem endpointAt999 : ((844:Rat)/1000)*999+57<999 ∧ ((34:Rat)/100)*999+111<999 ∧ ((9:Rat)/10)*999+55<998 := by decide +kernel
theorem lightStar (r o c : Nat) (ho : o≤r-2) (hr : 2≤r) (hc : c≤o+1) : c≤r-1 := by omega
theorem sixDouble (r o : Nat) (hr : 999≤r) (ho : 2*o≤r+1) : 2*r < 6*(r-o-3)-15 := by omega
theorem threePairs (r b o : Nat) (hr : 999≤r) (hb : 1≤b) (ho : o≤6) : 2*r < 3*(r+b-2*o-2)-15 := by omega
theorem incomingBound (r D o c n2 : Nat) (hD : D≤r) (hco : c≤2*(D-o)) (hoD : o≤D) (hc : r-1≤c) (hn : c≤D-o+n2) : 2*o≤r+1 ∧ o≤n2+1 := by omega
theorem giantImpossible (r : Nat) (hr : 999≤r) : 8<r-1 := by omega
theorem overloadCount (l : Nat) (h : l*(l-1)≤2*l) : l≤3 := by
  by_cases hs : l≤3
  · exact hs
  · have hl : 4≤l := by omega
    have hm := Nat.mul_le_mul_left l (show 3≤l-1 by omega)
    omega
#print axioms rootMissAt999
#print axioms rootRouteAt999
#print axioms endpointAt999
#print axioms lightStar
#print axioms sixDouble
#print axioms threePairs
#print axioms incomingBound
#print axioms giantImpossible
#print axioms overloadCount
theorem sixRowTransversalAt999 : sq ((998:Rat)/7-18) > 15*998 := by decide +kernel
theorem sixRowTransversalExpansion : (998:Rat) > 126 ∧
    (2*(998:Rat)/49-36/7)>15 := by decide +kernel
theorem deleteBudget (r K U n removed : Nat) (hn : n=K*r+1+U) (hd : removed≤U) : K*r+1≤n-removed := by omega
#print axioms sixRowTransversalAt999
#print axioms sixRowTransversalExpansion
#print axioms deleteBudget
end V43

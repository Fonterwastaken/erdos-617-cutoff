import Init
namespace V50
theorem oldSchedule : (564:Rat)/1000 - 11*(513827:Rat)/10000000 < 0 := by decide +kernel
theorem newSeedInsufficient : (76:Rat)/100 - 11*(513827:Rat)/10000000 = 1947903/10000000 := by decide +kernel
theorem seedNeeded : 1-11*(513827:Rat)/10000000 = 4347903/10000000 := by decide +kernel
theorem budgetRebate (D Y d : Rat) (h : D+Y+d≤1) : 0≤1-D-Y-d := by grind
#print axioms oldSchedule
#print axioms newSeedInsufficient
#print axioms seedNeeded
#print axioms budgetRebate
theorem goodColours998 (g : Nat) (h : 225321≤909*(g-1)) : 249≤g := by omega
theorem componentCount998 (g c F : Nat) (hg : 249≤g) (hg2 : g≤998) (hc : 1≤c)
    (h : 227315+c≤F+2*(998-g)) : 225818≤F := by omega
theorem parameters998 : (228:Nat)*997-1=227315 ∧ 226*997-1=225321 ∧ 998+228-2-315=909 := by decide +kernel
#print axioms goodColours998
#print axioms componentCount998
#print axioms parameters998
end V50

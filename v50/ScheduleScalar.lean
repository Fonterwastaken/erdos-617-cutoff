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
end V50

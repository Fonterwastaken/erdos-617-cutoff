import SampledContact
namespace V61B

theorem fourHeavyImpossible (R B b g j : Rat)
    (hR : 997≤R) (hRhi : R≤1808) (hB : 0<B)
    (hdom : R*(B+1)<(119:Rat)/100*B*g)
    (hgroup : g≤b+j-1) (hj : j≤47/1000*R)
    (hbudget : B+b+4*(47/1000)*R≤R) : False := by
  have hgb : g≤859/1000*R-B-1 := by linarith
  have hc : 0≤(119:Rat)/100*B := mul_nonneg (by decide +kernel) hB.le
  have hmul := mul_le_mul_of_nonneg_left hgb hc
  have hmax := mul_le_mul_of_nonneg_right hRhi hB.le
  have hsq := mul_self_nonneg (B-25)
  nlinarith

def W (b : Nat) : Nat := (119*b-1)/100
def low (b : Nat) : Nat := max 997 ((1000*b+46)/47)
def margin (R b : Nat) : Int :=
  100*(R:Int)*((b:Int)+14)-100*(W b:Int)*((R:Int)-25)-3094

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem endpoints : ∀ i : Fin 84,
    0<margin (low (i.val+1)) (i.val+1) ∧ 0<margin 1808 (i.val+1) := by decide +kernel

theorem low_le (R b : Nat) (hR : 997≤R) (hb : 1000*b≤47*R) :
    low b≤R := by
  unfold low
  apply max_le hR
  omega

theorem affineBand (R b : Nat) (hR : 997≤R) (hRhi : R≤1808)
    (hbpos : 1≤b) (hb : 1000*b≤47*R) : 0<margin R b := by
  have hbmax : b≤84 := by omega
  let i : Fin 84 := ⟨b-1,by omega⟩
  have he : i.val+1=b := by
    dsimp [i]
    omega
  obtain ⟨ha,hz⟩ := endpoints i
  rw [he] at ha hz
  have hlo := low_le R b hR hb
  have hsl : (low b:Int)≤(R:Int) := by omega
  have hsh : (R:Int)≤1808 := by omega
  unfold margin at ha hz ⊢
  by_cases hs : 0≤(b:Int)+14-(W b:Int)
  · have hh := mul_nonneg (sub_nonneg.mpr hsl) hs
    nlinarith
  · have hs' : 0≤(W b:Int)-(b:Int)-14 := by omega
    have hh := mul_nonneg (sub_nonneg.mpr hsh) hs'
    have hz' : 0 < 100*(1808:Int)*((b:Int)+14)-100*(W b:Int)*(1808-25)-3094 := hz
    nlinarith only [hz',hh]

theorem collapseBudget (R B b w : Int) (hR : 997≤R) (hB : b+13≤B)
    (h : 100*R*(B+1)≤100*w*(R-25)+238*(B-b)) :
    100*R*(b+14)≤100*w*(R-25)+3094 := by
  have hh := mul_nonneg (show 0≤100*R-238 by omega)
    (show 0≤B-b-13 by omega)
  nlinarith

theorem impossibleBudget (R B b : Nat) (hR : 997≤R) (hRhi : R≤1808)
    (hbpos : 1≤b) (hb : 1000*b≤47*R) (hB : b+13≤B)
    (h : 100*(R:Int)*((B:Int)+1)≤
      100*(W b:Int)*((R:Int)-25)+238*((B:Int)-(b:Int))) : False := by
  have he := affineBand R b hR hRhi hbpos hb
  have hh := collapseBudget (R:Int) (B:Int) (b:Int) (W b:Int)
    (by omega) (by omega) h
  unfold margin at he
  linarith

#print axioms fourHeavyImpossible
#print axioms endpoints
#print axioms low_le
#print axioms affineBand
#print axioms collapseBudget
#print axioms impossibleBudget
end V61B

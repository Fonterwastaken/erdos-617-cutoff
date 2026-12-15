import Init
namespace V41
def check (B a X O S : Rat) : Bool :=
  let E : Rat := 1/998
  let t : Rat := 4836/10000
  let A := 2*(t-a)
  let Z := 1-a
  let beta := O+X
  let tau := t-O
  let M := (X+O/2)*B
  let theta := O/A+X/Z
  let C := min M (theta*M+(1+O+E)*B*(E/A+(E+S)/Z))
  let p := max 0 (beta-tau)
  let N := (tau*tau-p*p)/2
  decide (0<E ∧ E≤a ∧ a≤X ∧ 0≤X-E ∧ (a-E)*(a-E)+E*E≤(X-E)*(X-E) ∧
    0<O ∧ O≤B ∧ (O=B ∨ (a<O*(1-X-O/2) ∧ a<B*(1-X-B/2))) ∧
    0≤1-E-2*t ∧ E+E*E≤(1-E-2*t)*(1-E-2*t) ∧ 0≤S ∧ E*E+a*E/4≤S*S ∧
    0<A ∧ A≤Z ∧ 0<tau ∧ 0<N ∧ C<N)

theorem original108 : check (1002/1000) (108/1000) (108005/1000000) (130645/1000000) (5297/1000000) = true := by decide +kernel
theorem reduced126 : check (6/10) (126/1000) (126005/1000000) (158547/1000000) (5707/1000000) = true := by decide +kernel
theorem noTiny194 : check (194/1000) (194/1000) (194004/1000000) (194/1000) (7043/1000000) = true := by decide +kernel
theorem deletionThreshold (r f : Nat) (hf : f ≤ r) (ht : 2*(r+1) < 5*f) :
    r-f+1 < f+(f+1)/2 := by omega
theorem reducedBudget (r f D : Nat) (ht : 2*(r+1)<5*f) (hd : D+f≤r) :
    5*D≤3*(r-1) := by omega
#print axioms original108
#print axioms reduced126
#print axioms noTiny194
#print axioms deletionThreshold
#print axioms reducedBudget
end V41

import MinimumDegree
open Finset
open scoped BigOperators
namespace V78

/-- The nonprivate higher-support penalty is charged against the same
    weighted incidence budget; no two-support restriction is imposed. -/
theorem weightedExchangeBudget (D r F C C0 Q P PH P2 Z gain : Int)
    (hD : 0≤D) (hZ : 0≤Z) (hPH : PH≤D*F) (hP2 : P2≤P)
    (hraw : 4*D*(C0+Q+r*F)≤4*D*(P+PH+C*F)+Z*P2-gain) :
    4*D*(C0+Q)≤(4*D+Z)*P-gain-4*D*(r-D-C)*F := by
  have hh := mul_le_mul_of_nonneg_left hPH (show 0≤4*D by omega)
  have hp := mul_le_mul_of_nonneg_left hP2 hZ
  nlinarith

/-- Tail incidence slack bounds the exact-double overlap even when
    some other vertices have three or more supports. -/
theorem overlapBound (v F t h : Int) (hh : 3≤h) (ht : 0≤t)
    (hslack : 0≤F-v+t+3-h) :
    max 0 (v-F)≤t := by
  exact max_le ht (by omega)

theorem weightedIncidenceUpper (P b1 b2 D v F q tail cap t h : Int)
    (hc0 : 0≤cap) (hc : cap≤b2) (hh : 3≤h)
    (hp : P≤b1*D+b2*v+q+tail+cap*(F-v+t+3-h)) :
    P≤b1*D+b2*(max 0 (v-F)+F)+q+tail+cap*(t-max 0 (v-F)) := by
  let u := max 0 (v-F)
  have hu : v-F≤u := le_max_right _ _
  have hm := mul_le_mul_of_nonneg_left (show v≤u+F by omega)
    (show 0≤b2-cap by omega)
  have hs := mul_le_mul_of_nonneg_left (show 0≤h-3 by omega) hc0
  change P≤b1*D+b2*(u+F)+q+tail+cap*(t-u)
  nlinarith

/-- For every point of the weighted parameter domain, the high-support
    contribution is bounded by the positive part of its coefficient. -/
theorem positivePartBudget (k f d : Int)
    (hf : 0≤f) (hd : f≤d) :
    k*f≤max 0 k*d := by
  by_cases hk : k≤0
  · rw [max_eq_left hk,zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hk hf
  · rw [max_eq_right (by omega : 0≤k)]
    exact mul_le_mul_of_nonneg_left hd (by omega)

/-- Exact residual parameter partition after the interval exclusions.
    The excluded branches are hypotheses: the graph and rational cover
    have not been integrated into the Lean kernel by this declaration. -/
theorem residualPartition (r h D : Nat) (hh : 3≤h)
    (h18 : ¬(h≤18 ∧ 9*r≤25*D))
    (h19 : ¬(h≤19 ∧ 21*r≤50*D))
    (h20 : ¬(h≤20 ∧ 47*r≤100*D))
    (h21 : ¬(h≤21 ∧ 11*r≤20*D))
    (h22 : ¬(h≤22 ∧ 33*r≤50*D ∧ 10*D≤7*r)) :
    (h≤18 ∧ 25*D<9*r) ∨ (h=19 ∧ 50*D<21*r) ∨
    (h=20 ∧ 100*D<47*r) ∨ (h=21 ∧ 20*D<11*r) ∨
    (h=22 ∧ (50*D<33*r ∨ 7*r<10*D)) ∨ 23≤h := by
  omega

/-- Arithmetic witness to the insufficiency of V78 alone, not a graph
    existence theorem. -/
theorem rank22Residual :
    (578: Int)+399+20=998-1 ∧
    (998: Int)+958+40=2*998 ∧
    (4*998+977)*959126-958*379*(4*998-2*977-379)-
      4*998*(537877+493305)=47065512 := by decide

#print axioms weightedExchangeBudget
#print axioms overlapBound
#print axioms weightedIncidenceUpper
#print axioms positivePartBudget
#print axioms residualPartition
#print axioms rank22Residual
end V78

import IndividualRouting
namespace V99

/-- A common sender upper bound follows from the same weighted
    owner quota as the receiver bound. -/
theorem senderCap (c b bi L H f oi : Rat)
    (hbi : bi+b≤c) (hown : L*oi≤bi+H*f) :
    L*oi≤c-b+H*f := by linarith

/-- The effective sender/receiver coefficient is nondecreasing
    in actual receiver ownership, even with a capped sender. -/
theorem ownerMono (c S o O : Rat) (h : o≤O) :
    min (c-o) S+2*o≤min (c-O) S+2*O := by
  by_cases hh : c-O≤S
  · rw [min_eq_left hh]
    have hm := min_le_left (c-o) S
    linarith
  · rw [min_eq_right (le_of_not_ge hh)]
    have hm := min_le_right (c-o) S
    linarith

/-- A linear majorant of support-size costs can be summed against
    nonnegative pair weights. The finite weighted sums are explicit. -/
theorem affineCost (z f Q cost a b : Rat)
    (ha : 0≤a) (hQ : Q≤f)
    (hcost : cost≤a*Q+b*z) :
    cost≤a*f+b*z := by
  have hh := mul_le_mul_of_nonneg_left hQ ha
  linarith

/-- One tested positive mass can exclude all larger masses via
    the actual-colour moment with a fixed lower coefficient. -/
theorem momentCut (z Z a b B k : Rat)
    (ha : 0<a) (hb : b≤B) (hk : 0≤k) (hz : Z≤z)
    (hd : 0<a*a-4*k*B)
    (hbad : B*a<Z*(a*a-4*k*B))
    (hm : (a*a-4*k*b)*z≤b*a)
    (hn : 0≤z) : False := by
  have h1 := mul_le_mul_of_nonneg_left hb (show 0≤4*k by linarith)
  have h2 := mul_le_mul_of_nonneg_right
    (show a*a-4*k*B≤a*a-4*k*b by linarith) hn
  have h3 := mul_le_mul_of_nonneg_right hz hd.le
  have h4 := mul_le_mul_of_nonneg_right hb ha.le
  nlinarith

theorem topTailNumbers :
    let A : Rat := 20679/80000
    let B : Rat := -10796279/40000
    let C : Rat := -5708121/80000
    0<A ∧ 0<2*A*1045+B ∧ 0<A*1045^2+B*1045+C := by decide +kernel

theorem scaleTop (r D : Nat) (hr : 998≤r) (hD : 305*(r-1)<1000*D) :
    3046*r<10000*D := by omega

theorem scaleUpper (r D : Nat) (hr : 998≤r) (hD : 1000*D<306*r) :
    10000*D≤3064*(r-1) := by omega

theorem globalLossConstant :
    (24771233272831/45922817000000000:Rat)<11/20000 ∧
    (1623:Rat)*(11/20000)<1 := by decide +kernel

#print axioms senderCap
#print axioms ownerMono
#print axioms affineCost
#print axioms momentCut
#print axioms topTailNumbers
#print axioms scaleTop
#print axioms scaleUpper
#print axioms globalLossConstant
end V99

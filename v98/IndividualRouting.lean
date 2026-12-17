import MixedPayment
namespace V98

/-- An alternate missed list which exceeds the preferred threshold
    forces a sharper bound on the other list. -/
theorem alternateProduct (x y K P : Nat)
    (hy : P<y) (hprod : x*y≤K) :
    x*(P+1)≤K := by
  exact (Nat.mul_le_mul_left x (by omega : P+1≤y)).trans hprod

/-- The selected denominator bounds endpoint mass even with mixed
    denominators at different partners. Here incident is the number
    of pairs; every incident weight is bounded by the reciprocal of
    this endpoint's own denominator. -/
theorem endpointBudget (inc denom mass : Rat)
    (hd : 0<denom) (hc : inc≤denom) (hm : denom*mass≤inc) :
    mass≤1 := by
  by_contra hn
  have hh := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hd
  linarith

/-- Positive part of the global deficit may subsidize local
    shortfalls; individual nonnegative margins are not required. -/
theorem globalShortfall (R M S L : Rat)
    (hs : S=M-R) (hpay : M≤S+L) (hstrict : L<R) : False := by
  linarith

/-- For a double with assigned miss x, alternate miss y and alternate
    clique order n, the cross rectangle gives a joint contact credit. -/
theorem privateCrossCredit (n x y e : Rat)
    (hx : x≤n) (hy : y≤n) (he : x*y≤e) :
    n*x≤e+n*(n-y) := by
  have hp := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  nlinarith

/-- Exact two-row tangent-surplus identity. d1,d2 are signed
    owner excesses and c is the actual cross G-edge count. -/
theorem twoRowTangent (r d1 d2 m1 m2 c : Rat) :
    m1+m2+(r+d1)*(r+d2)-c-(r-1)*(r+2*(d1+d2))=
      (m1-(r-1)*d1)+(m2-(r-1)*d2)+r+d1+d2+d1*d2-c := by ring

/-- The exact outward-rounded diagnostic has a strict positive
    global margin. No graph-realization premise is asserted here. -/
theorem exactDiagnosticLoss :
    (13806412239/20000000:Rat)+187057829679/2000000000 =
      1567699053579/2000000000 ∧
    (997:Rat)-1567699053579/2000000000 =
      426300946421/2000000000 ∧
    (1567699053579/2000000000:Rat)<997 := by decide +kernel

#print axioms alternateProduct
#print axioms endpointBudget
#print axioms globalShortfall
#print axioms privateCrossCredit
#print axioms twoRowTangent
#print axioms exactDiagnosticLoss
end V98

import ProtectedMatching
namespace V91

/-- Among the vertices incident to a unit row, two with misses
    strictly below floor(R/2) would violate the r+1 quota. -/
theorem oneLowMiss (R L x y m : Int)
    (hL : 2*L≤R) (hx : x<L) (hy : y<L)
    (hcost : m≤x+y+1) (hquota : R≤m) : False := by omega

/-- Integer union bound for three missed lists of sizes at least L.
    The actual private cross-edge counts are bounded by R.
    This checks the arithmetic, not the finite transversal construction. -/
theorem tripleRoom (R L : Int)
    (hR : 997≤R) (hL : R≤2*L+1) : 3*R<L*L := by
  have h1 : 498≤L := by omega
  have h2 := mul_nonneg (show 0≤L-498 by omega) (show 0≤L+492 by omega)
  nlinarith

/-- A high-miss unit endpoint forces its exact-double alternate
    to have at most one private miss. -/
theorem alternateNear (x y : Int) (hx : 3≤x)
    (hprod : (x-1)*(y-1)≤1) : y≤1 := by
  by_contra hn
  have hp := mul_le_mul (show (2:Int)≤x-1 by omega)
    (show (1:Int)≤y-1 by omega) (by omega) (by omega)
  omega

/-- All large support sizes contribute at most twice their extra
    incidence. For triples the all-unit high-miss case is excluded
    by the transversal argument. -/
theorem higherCharge (s u : Nat) (hs : 3≤s) (hu : u≤s)
    (htriple : s=3→u≤2) : u≤2*(s-2) := by
  by_cases he : s=3
  · have hh := htriple he
    omega
  · omega

/-- For every small nonunit row, b+1 near attachments violate quota,
    even if none of those attachments are adjacent to one another. -/
theorem smallCapacity (r b c : Int)
    (hr : 998≤r) (hb : 2≤b) (hb43 : b≤43)
    (hquota : b+1≤c→2*(r-1)≤(b+1)*(b+2)) :
    c≤b := by
  by_contra hn
  have h := hquota (by omega)
  have hp := mul_le_mul (show b+1≤(44:Int) by omega)
    (show b+2≤(45:Int) by omega) (by omega) (by omega)
  nlinarith

/-- A saturated small row has a sufficiently cheap r-anchor
    to force any extra exact double to be complete at its alternate. -/
theorem smallAnchor (r b m : Int)
    (hr : 998≤r) (hb : 2≤b) (hb43 : b≤43)
    (hm : 2*m≤b*(b+1)) :
    m<r-b-3 := by
  have hp := mul_le_mul hb43 (show b+1≤(44:Int) by omega)
    (by omega) (by omega)
  nlinarith

/-- Large rows use a weaker but uniform near-attachment cap. -/
theorem largeCapacity (r b c : Int)
    (hb : 2≤b) (hsmall : 2*b+1<r-1)
    (hquota : 2*b≤c→(r-1)*b≤b*(2*b+1)) :
    c≤2*b-1 := by
  by_contra hn
  have h := hquota (by omega)
  have hp := mul_pos (show 0<r-1-(2*b+1) by omega)
    (show 0<b by omega)
  nlinarith

theorem heavyPrice (b : Int) (hb : 44≤b) :
    14*(2*b-1)≤29*(b-2) := by omega

/-- Sum the two capacities. The second includes distinct additional
    complete attachments forced by saturation of the first. -/
theorem unitBudget
    (h l D E F t Iu In C Q sat A H1 H2 : Int)
    (hl : l=C+Q) (hA : l=2*h-D+1+A)
    (hE : E=D+F) (hI : Iu+In=2*t+F)
    (_ht : t≤F) (hQ1 : Q≤2*F) (hQ2 : Q≤Iu)
    (hcap1 : C≤D-1-h+sat+H1)
    (hcap2 : C+sat≤D-1-l+H2+In)
    (hheavy : 14*(H1+H2)≤29*A) :
    98*h+70+13*A+28*(F-t)≤70*E := by omega

/-- The same argument without heavy rows is sharper at the endpoint. -/
theorem unitBudgetLight
    (h l D E F t Iu In C Q sat A : Int)
    (hl : l=C+Q) (hA : l=2*h-D+1+A)
    (hE : E=D+F) (hI : Iu+In=2*t+F)
    (hQ1 : Q≤2*F) (hQ2 : Q≤Iu)
    (hcap1 : C≤D-1-h+sat)
    (hcap2 : C+sat≤D-1-l+In) :
    7*h+5+3*A+2*(F-t)≤5*E := by omega

theorem globalRank (r h : Int) (hr : 998≤r)
    (hlarge : r+3≤2*h→7*h+5≤5*r) :
    7*h+5≤5*r := by
  by_cases hh : r+3≤2*h
  · exact hlarge hh
  · omega

theorem rank998 (h : Nat) (hh : 7*h+5≤5*998) : h≤712 := by omega

theorem endpoint998 (E A F t : Int)
    (hE : E≤998) (hA : 0≤A) (ht : t≤F)
    (hb : 98*712+70+13*A+28*(F-t)≤70*E) :
    E=998 ∧ A≤1 ∧ F=t := by omega

theorem endpointLight998 (E A F t : Int)
    (hE : E≤998) (hA : 0≤A) (ht : t≤F)
    (hb : 7*712+5+3*A+2*(F-t)≤5*E) :
    E=998 ∧ A=0 ∧ F=t := by omega

#print axioms oneLowMiss
#print axioms tripleRoom
#print axioms alternateNear
#print axioms higherCharge
#print axioms smallCapacity
#print axioms smallAnchor
#print axioms largeCapacity
#print axioms heavyPrice
#print axioms unitBudget
#print axioms unitBudgetLight
#print axioms globalRank
#print axioms rank998
#print axioms endpoint998
#print axioms endpointLight998
end V91

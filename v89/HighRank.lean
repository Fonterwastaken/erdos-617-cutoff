import GlobalStability
open Finset
open scoped BigOperators
namespace V89
set_option linter.unusedSectionVars false

/-- Complete attachments to a private clique: if b<r/2, a subset
    of 2b-1 complete exterior vertices violates the inherited quota.
    The graph-to-quota count is an explicit premise. -/
theorem attachmentCap (r b w : Int)
    (hb : 2≤b) (hr : 2*b<r)
    (hquota : 2*b-1≤w→(r-1)*(b-1)≤(2*b-1)*(b-1)) :
    w≤2*b-2 := by
  by_contra hn
  have hh := hquota (by omega)
  have hp := mul_pos (show 0<r-2*b by omega) (show 0<b-1 by omega)
  nlinarith

/-- If two complete attachments saturate a deficit-two row, their
    augmented anchor has only one missing pair. A further exact
    double must be complete to its alternate row by V77. -/
theorem saturatedAnchor (r b m : Nat)
    (hr : 998≤r) (hb : b=2) (hm : m≤1)
    (hpair : r≤b+m+3) : False := by omega

/-- At high rank, each previous representative forbids at most
    three private candidates in a cheap unit anchor. -/
theorem greedyRoom (r h s D E : Nat)
    (hr : 998≤r) (hh : 3*r≤4*h)
    (hD : h+1≤D) (hE : E≤r)
    (hs : s+D≤E+2) :
    3*(s-1)<r-4 := by omega

/-- Count unit components using only the actual mixed-double and
    high-support unit incidences, not the entire excess. -/
theorem unitMass (l z p d c m I D t n : Int)
    (hl : l=z+2*p+d+c) (hc : 2*c≤d)
    (hneed : 2*z+2*p+d≤m+I)
    (hD : D=p+d+m+n+t) :
    2*l≤D-t-n+I+(p+d) := by omega

/-- Full attachments charged to nonunit rows and high-support
    exceptions, including the additional support demand of a
    saturated deficit-two row. -/
theorem highRankBudget
    (r h D E F t l k z p d c m n Iu In C A sat : Int)
    (hl : l=z+2*p+d+c) (hh : h=l+k)
    (hc : 2*c≤d)
    (hneed : 2*z+2*p+d≤m+Iu)
    (hD : D=p+d+m+n+t)
    (hF : E=D+F) (ht : t≤F) (hE : E≤r)
    (hI : Iu+In=2*t+F)
    (hA : A=D-1-l-2*k)
    (hcheap : p+d≤C+F)
    (hcap : C≤k+3*A+sat)
    (hsat : sat≤n+In) :
    5*h+3+F≤4*r := by omega

theorem globalRank (r h F : Int)
    (hr : 998≤r) (hF : 0≤F)
    (hlarge : 3*r≤4*h→5*h+3+F≤4*r) :
    5*h+3≤4*r := by
  by_cases hh : 3*r≤4*h
  · have hb := hlarge hh
    omega
  · omega

theorem rank998 (h : Nat) (hh : 5*h+3≤4*998) : h≤797 := by omega

#print axioms attachmentCap
#print axioms saturatedAnchor
#print axioms greedyRoom
#print axioms unitMass
#print axioms highRankBudget
#print axioms globalRank
#print axioms rank998
end V89

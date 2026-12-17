import Integrated
open Finset
open scoped BigOperators
namespace V95
set_option linter.unusedSectionVars false

/-- The prior exchange budget bounds total weighted excess in the
    low-rank regime. Here d=D/r and f=F/r are normalized. -/
theorem excessCap (d f : Rat)
    (hd : d≤8/25) (_hf : 0≤f)
    (hbudget : (981/1000-5*d/4)*f≤d*d/2-d+273/1000) :
    d+f≤17/50 := by
  have hp : 0<981/1000-5*d/4 := by linarith
  by_contra hn
  have hh := mul_lt_mul_of_pos_left
    (show 17/50-d<f by linarith) hp
  have hsq := sq_nonneg (d-203/750)
  nlinarith

/-- Safe miss-pool loss for every support size from four through
    eighteen: the relevant quadratic is convex in support size. -/
theorem poolLoss (s : Rat) (hs : 4≤s) (hh : s≤18) :
    (19/1000)*(s-3)*s+33/50≤(17/50)*s := by
  have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hh)
  nlinarith

/-- The disjoint exchange packs pay the entire degree deficit
    relative to the least pivot degree in the support. -/
theorem packedPayment (q S t L E : Nat)
    (hpack : (L+t)*t≤q*S) (hL : E≤L) : E*t≤q*S := by
  exact (Nat.mul_le_mul_right t (by omega : E≤L+t)).trans hpack

/-- Aggregate weighted local charges without counting private
    surplus more than E times. -/
theorem aggregatePayment {V : Type} [DecidableEq V]
    (W : Finset V) (q t S : V→Nat) (E total : Nat)
    (hE : (∑ v∈W,q v)=E)
    (hS : ∀ v∈W,S v≤total)
    (hpay : ∀ v∈W,E*t v≤q v*S v)
    (hpos : 0<E) :
    (∑ v∈W,t v)≤total := by
  have hh := V56.sumNatMono W (fun v=>E*t v) (fun v=>q v*total) (by
    intro v hv
    exact (hpay v hv).trans (Nat.mul_le_mul_left (q v) (hS v hv)))
  have hl : (∑ v∈W,E*t v)=E*(∑ v∈W,t v) := by
    simpa [Nat.mul_comm] using V81.sumMul W t E
  have hr : (∑ v∈W,q v*total)=(∑ v∈W,q v)*total := by
    simpa [Nat.mul_comm] using V81.sumMul W q total
  rw [hl,hr,hE] at hh
  by_contra hn
  have hlt := Nat.mul_lt_mul_of_pos_left (show total<(∑ v∈W,t v) by omega) hpos
  have he : total*E=E*total := Nat.mul_comm _ _
  omega

/-- Normalized rank-16 upper budget after all degree deficits
    are covered, using the same Brouwer bound as V88. -/
theorem rank16Budget (d f : Rat) (hd : d≤8/25) (hf : 0≤f)
    (hbudget : d+(d+2-210)/998-63/(998:Rat)^2+
       (1-d/4)*f≤d*d/2) :
    d<237/1000 := by
  by_contra hn
  have hp := mul_nonneg (show 0≤d-237/1000 by linarith)
    (show 0≤1+1/998-(d+237/1000)/2 by linarith)
  have hh := mul_nonneg (show 0≤1-d/4 by linarith) hf
  nlinarith

/-- Uniform union-bound thresholds for at most five private lists
    or eight alternate lists, with total normalized deficit <=c. -/
theorem fiveSupportConstants :
    (180798/1000000:Rat)^2≥10/997+(2/5:Rat)*(238/1000)^2 ∧
    (229927/1000000:Rat)^2≥28/997+(7/16:Rat)*(238/1000)^2 := by decide +kernel

/-- Exact V93 polynomial certificate with the improved rank-16 cap
    and the bounded-support transversal thresholds. -/
theorem rank16FiveNumbers :
    let c : Rat := 238/1000
    let X : Rat := 180798/1000000
    let P : Rat := 229927/1000000
    let e : Rat := 1/997
    let k : Rat := 15/16
    let a := 1-P-e
    let B : Rat := 99/1000
    let C := 1-2*c-X-P-e
    let p2 := C+2*a-6*k+1
    let p1 := a*a+C*(2*a-4*k)-(2*k-1)*a
    2*a+2*B≤4*k ∧ 0<(a+B)^2-4*k*B ∧
    p2≤0 ∧ p1≤0 ∧ 0<C*a*a+p2*B*B+p1*B ∧
    c+X+P+e+2*k*c-B<1 := by decide +kernel

theorem scale16 (r D : Nat) (hr : 998≤r) (hd : 1000*D<237*r) :
    1000*D≤238*(r-1) := by omega

/-- The budget polynomial is increasing in D in the relevant
    range, and in F. This enables exact finite-tail exclusion. -/
theorem budgetMonotone (r D D0 F F0 H h : Rat)
    (hr : 0<r) (hD : D≤8*r/25) (hD0 : D0≤D)
    (hF : F0≤F) (hF0 : F0≤r) :
    r*D0+D0+2*r-r*H+1-4*h+(r-D0/4)*F0-D0^2/2≤
    r*D+D+2*r-r*H+1-4*h+(r-D/4)*F-D^2/2 := by
  have hp := mul_nonneg (sub_nonneg.mpr hD0)
    (show 0≤r+1-F0/4-(D+D0)/2 by linarith)
  have hh := mul_nonneg (sub_nonneg.mpr hF)
    (show 0≤r-D/4 by linarith)
  nlinarith

theorem positiveTail (A B C r r0 : Rat)
    (hr : r0≤r) (hA : 0≤A)
    (hder : 0≤2*A*r0+B)
    (hstart : 0<A*r0*r0+B*r0+C) :
    0<A*r*r+B*r+C := by
  have hp := mul_nonneg (sub_nonneg.mpr hr)
    (show 0≤A*(r-r0)+(2*A*r0+B) by
      exact add_nonneg (mul_nonneg hA (sub_nonneg.mpr hr)) hder)
  nlinarith

#print axioms budgetMonotone
#print axioms positiveTail
#print axioms excessCap
#print axioms poolLoss
#print axioms packedPayment
#print axioms aggregatePayment
#print axioms rank16Budget
#print axioms fiveSupportConstants
#print axioms rank16FiveNumbers
#print axioms scale16
end V95

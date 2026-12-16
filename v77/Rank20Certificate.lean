import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace V77Cert
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Sufficient exact test for the maximum of a linear term minus a
    capped quadratic penalty on [0,U]. -/
def quadOK (A s c U c0 : Int) : Prop :=
  0<c ∧ 0≤s ∧ 0≤U ∧ 0≤c0 ∧
  (if U≤c0 then A+s*U<0
   else if s≤c*c0 then A+s*c0<0
   else if 2*c*U≤s+c*c0 then A+s*U-c*U*(U-c0)<0
   else 4*c*A+(s+c*c0)^2<0)

instance (A s c U c0 : Int) : Decidable (quadOK A s c U c0) := by
  unfold quadOK
  infer_instance

theorem quadSound (A s c U c0 u : Int)
    (hok : quadOK A s c U c0) (_hu : 0≤u) (huU : u≤U) :
    A+s*u-c*u*max 0 (u-c0)<0 := by
  unfold quadOK at hok
  obtain ⟨hc,hs,_hU,_hc0,hcert⟩ := hok
  have linear (v w : Int) (hvw : v≤w) : A+s*v≤A+s*w := by
    have hh := mul_le_mul_of_nonneg_left hvw hs
    omega
  by_cases hUc : U≤c0
  · have hb : A+s*U<0 := by simpa [hUc] using hcert
    have hm : max 0 (u-c0)=0 := max_eq_left (by omega)
    rw [hm]
    have hh := linear u U huU
    nlinarith
  · by_cases hsc : s≤c*c0
    · have hb : A+s*c0<0 := by simpa [hUc,hsc] using hcert
      by_cases huc : u≤c0
      · have hm : max 0 (u-c0)=0 := max_eq_left (by omega)
        rw [hm]
        have hh := linear u c0 huc
        nlinarith
      · have hm : max 0 (u-c0)=u-c0 := max_eq_right (by omega)
        have h1 := mul_le_mul_of_nonneg_left (show c0≤u by omega) (show 0≤c by omega)
        have h2 := mul_nonneg (show 0≤u-c0 by omega) (show 0≤c*u-s by omega)
        have he : A+s*c0-(A+s*u-c*u*(u-c0))=(u-c0)*(c*u-s) := by ring
        rw [hm]
        nlinarith
    · by_cases hder : 2*c*U≤s+c*c0
      · have hb : A+s*U-c*U*(U-c0)<0 := by
          simpa [hUc,hsc,hder] using hcert
        have upper (v : Int) (hv : v≤U) :
            A+s*v-c*v*(v-c0)≤A+s*U-c*U*(U-c0) := by
          have h1 := mul_le_mul_of_nonneg_left hv (show 0≤c by omega)
          have h2 := mul_nonneg (show 0≤U-v by omega)
            (show 0≤s+c*c0-c*(U+v) by nlinarith)
          have he : (A+s*U-c*U*(U-c0))-(A+s*v-c*v*(v-c0)) =
              (U-v)*(s+c*c0-c*(U+v)) := by ring
          nlinarith
        by_cases huc : u≤c0
        · have hm : max 0 (u-c0)=0 := max_eq_left (by omega)
          rw [hm]
          have h1 := linear u c0 huc
          have h2 := upper c0 (by omega)
          nlinarith
        · have hm : max 0 (u-c0)=u-c0 := max_eq_right (by omega)
          rw [hm]
          have h1 := upper u huU
          omega
      · have hb : 4*c*A+(s+c*c0)^2<0 := by
          simpa [hUc,hsc,hder] using hcert
        have upper (v : Int) : A+s*v-c*v*(v-c0)<0 := by
          have hh := sq_nonneg (2*c*v-(s+c*c0))
          have he : 4*c*(A+s*v-c*v*(v-c0)) =
              4*c*A+(s+c*c0)^2-(2*c*v-(s+c*c0))^2 := by ring
          by_contra hn
          have hp := mul_nonneg (show 0≤4*c by omega)
            (show 0≤A+s*v-c*v*(v-c0) by omega)
          nlinarith
        by_cases huc : u≤c0
        · have hm : max 0 (u-c0)=0 := max_eq_left (by omega)
          rw [hm]
          have h1 := linear u c0 huc
          have h2 := upper c0
          nlinarith
        · have hm : max 0 (u-c0)=u-c0 := max_eq_right (by omega)
          rw [hm]
          exact upper u

structure Parameters where
  A : Int
  slope : Int
  c : Int
  U : Int
  c0 : Int

/-- r=D=998,h=20. t is b1+b2; all remaining deficits have
    sum tail and are <= min(b2,tail). -/
def params (tN b2N : Nat) : Parameters :=
  let t : Int := tN
  let b2 : Int := b2N
  let b1 := t-b2
  let tail := 997-t
  let cap := min b2 tail
  let q := cap*tail
  let U := t-17
  let c0 := b1+1
  let c := 3992-2*t-max 0 (U-c0)
  let A := (3992+t)*(998*b1+q+tail+cap*U)
      -3992*(619717+b1*b1+b2*b2+q)
  let slope := (3992+t)*(b2-cap)
  ⟨A,slope,c,U,c0⟩

def rowOK (t : Nat) : Bool :=
  (List.range (t/2+1)).all (fun b2 =>
    if b2=0 then true else
      let p := params t b2
      decide (quadOK p.A p.slope p.c p.U p.c0))

/-- Each row is a separate kernel decision, not a native evaluator
    or a numerical optimization oracle. -/
theorem rowsVerified (t : Nat) (hlo : 872≤t) (hhi : t≤979) :
    rowOK t=true := by
  interval_cases t <;> decide

theorem certificate (t b2 : Nat) (hlo : 872≤t) (hhi : t≤979)
    (hb : 1≤b2) (hb2 : b2≤t/2) :
    quadOK (params t b2).A (params t b2).slope (params t b2).c
      (params t b2).U (params t b2).c0 := by
  have hr := rowsVerified t hlo hhi
  unfold rowOK at hr
  have hh := (List.all_eq_true.mp hr) b2 (List.mem_range.mpr (by omega))
  simp only [show b2≠0 by omega,if_false] at hh
  exact of_decide_eq_true hh

theorem noReceiverMass (t b2 : Nat) (hlo : 872≤t) (hhi : t≤979)
    (hb : 1≤b2) (hb2 : b2≤t/2)
    (u : Int) (hu : 0≤u) (huU : u≤(params t b2).U) :
    (params t b2).A+(params t b2).slope*u
      -(params t b2).c*u*max 0 (u-(params t b2).c0)<0 :=
  quadSound _ _ _ _ _ u (certificate t b2 hlo hhi hb hb2) hu huU

#print axioms quadSound
#print axioms rowsVerified
#print axioms certificate
#print axioms noReceiverMass
end V77Cert

module
public import New617.Deficit
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Credit2288
abbrev e : ℝ := 1/3807
abbrev g : ℝ := 143/625
structure Band where
  l : ℝ
  u : ℝ
  h : ℝ
  w : ℝ
  v : ℝ
  A : ℝ
  B : ℝ
  W : ℝ
  V : ℝ
  q0 : ℝ
  q1 : ℝ
  x : ℝ
  lnn : 0 ≤ l
  lu : l ≤ u
  ug : u ≤ g
  hn : 0 ≤ h
  hu : h = min u (g-l)
  wp : 0 < w
  vp : 0 < v
  Ap : 0 < A
  Bp : 0 < B
  Wp : 0 < W
  Vp : 0 < V
  q0p : 0 < q0
  q1p : 0 < q1
  assignCross : e+u*h < w*v
  assignLight : e+h*h < v*v
  markCross : e+u*h < W*V
  markLight : e+h*h < V*V
  cap0 : w*A+A^2/2 < (1-e)*(A-u)
  cap1 : v*B+B^2/2 < (1-e)*(B-h)
  capDer0 : 0 < 1-2*e-w-A
  capDer1 : 0 < 1-2*e-v-B
  q0lt : q0 < 1
  q1lt : q1 < 1
  lightCost0 : v+B < q0
  heavyCost1 : w+A < q1
  lightCost1 : v+B < q1
  der0 : A < 1-e-w-2*q0
  room0 : 2*A < 1-2*e-W-2*q0+l
  der1 : B < 1-e-v-2*q1
  room1 : 2*B < 1-2*e-V-2*q1
  forcedDen : (v+B/2)/(1-e) < 1
  xnn : 0 ≤ x
  xA : x < A
  forced : x = 0 ∨ (1-(v+B/2)/(1-e))*x ≤ l-(v+B/2)/(1-e)
  lightFinal : h < q1*(1-2*e-V-2*q1+h)
  heavyFinal : u < q0*(1-2*e-W-2*q0+u)+(1-e-w-2*q0)*x-x^2/2

/-- Scalar contradiction for a row-cap overflow, normalized by r. -/
theorem cap_conflict {rho w A u z s : ℝ}
    (rp : 0 < rho) (re : rho ≤ e) (wp : 0 < w) (Ap : 0 < A)
    (zu : z ≤ u) (as' : A < s) (sa : s ≤ A+rho)
    (cap : w*A+A^2/2 < (1-e)*(A-u))
    (der : 0 < 1-2*e-w-A)
    (lower : (1-rho)*(s-z) ≤ w*s+s^2/2) : False := by
  have E : 0 < 1-e := by norm_num [e]
  have en : 0 ≤ e := by norm_num [e]
  have ua : u < A := by
    by_contra! h
    have h1 := mul_nonpos_of_nonneg_of_nonpos E.le (sub_nonpos.mpr h)
    have h2 := mul_pos wp Ap
    have h3 := sq_nonneg A
    exact (not_lt_of_ge (h1.trans (add_nonneg h2.le (div_nonneg h3 (by norm_num))))) cap
  have h1 : 0 ≤ s-u := by linarith only [ua,as']
  have h2 : 1-e ≤ 1-rho := sub_le_sub_left re 1
  have h3 : 0 ≤ 1-rho := E.le.trans h2
  have low := (mul_le_mul_of_nonneg_right h2 h1).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left zu s) h3)
  have pd : 0 ≤ 1-e-w-(s+A)/2 := by
    have q : s ≤ A+e := sa.trans (by simpa only [add_comm] using add_le_add_left re A)
    rw [show 1-e-w-(s+A)/2 = (1-2*e-w-A)+(A+e-s)/2+e/2 by ring]
    exact add_nonneg (add_nonneg der.le (div_nonneg (sub_nonneg.mpr q) (by norm_num))) (div_nonneg en (by norm_num))
  have diff := mul_nonneg (sub_nonneg.mpr as'.le) pd
  have strict : w*s+s^2/2 < (1-e)*(s-u) := by
    have eq : (1-e)*(s-u)-(w*s+s^2/2) =
      ((1-e)*(A-u)-(w*A+A^2/2))+(s-A)*(1-e-w-(s+A)/2) := by ring
    exact sub_pos.mp (by rw [eq]; exact add_pos_of_pos_of_nonneg (sub_pos.mpr cap) diff)
  exact (not_lt_of_ge (low.trans lower)) strict

/-- Force the occupancy of the heavy row from the floor on all other rows. -/
theorem occupancy (b : Band) {rho z y : ℝ} (rp : 0 < rho) (re : rho ≤ e)
    (zl : b.l ≤ z) (yn : 0 ≤ y) (yl : y ≤ 1)
    (outside : (1-rho)*(rho+z-y) ≤ (b.v+b.B/2)*(1-y)) : b.x ≤ y := by
  rcases b.forced with hx|hx
  · rw [hx]; exact yn
  have E : 0 < 1-e := by norm_num [e]
  have R : 0 < 1-rho := E.trans_le (sub_le_sub_left re 1)
  have v : 0 ≤ b.v+b.B/2 := by linarith only [b.vp,b.Bp]
  have tpos : 0 ≤ (b.v+b.B/2)/(1-e) := div_nonneg v E.le
  have first : (1-rho)*(b.l-y) ≤ (b.v+b.B/2)*(1-y) := by
    have h : b.l-y ≤ rho+z-y := by linarith only [zl,rp]
    exact (mul_le_mul_of_nonneg_left h R.le).trans outside
  have hh : b.l-y ≤ ((b.v+b.B/2)/(1-e))*(1-y) := by
    by_cases hy : y ≤ b.l
    · have h := (mul_le_mul_of_nonneg_right (sub_le_sub_left re 1) (sub_nonneg.mpr hy)).trans first
      have div : ((b.v+b.B/2)/(1-e))*(1-y) = ((b.v+b.B/2)*(1-y))/(1-e) := by ring
      rw [div]
      apply (le_div_iff₀ E).mpr
      linarith only [h]
    · exact (sub_nonpos.mpr (le_of_not_ge hy)).trans (mul_nonneg tpos (sub_nonneg.mpr yl))
  have hy : b.l-(b.v+b.B/2)/(1-e) ≤ (1-(b.v+b.B/2)/(1-e))*y := by
    linarith only [hh]
  exact le_of_mul_le_mul_left (hx.trans hy) (sub_pos.mpr b.forcedDen)

/-- The final guard extends from the endpoints of the certified rectangle. -/
theorem row_conflict {q c D z y u x A : ℝ}
    (_qp : 0 < q) (ql : q < 1) (zu : z ≤ u)
    (_xn : 0 ≤ x) (xy : x ≤ y) (yA : y ≤ A) (AD : A < D)
    (final : u < q*(c+u)+D*x-x^2/2) :
    z < q*(c+z)+D*y-y^2/2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr ql.le) (sub_nonneg.mpr zu)
  have h2 := mul_nonneg (sub_nonneg.mpr xy)
    (show 0 ≤ D-(y+x)/2 by linarith only [xy,yA,AD])
  have eq : (q*(c+z)+D*y-y^2/2-z)-(q*(c+u)+D*x-x^2/2-u) =
      (1-q)*(u-z)+(y-x)*(D-(y+x)/2) := by ring
  have h := add_nonneg h1 h2
  linarith only [eq,h,final]

/-- Local truncation: if a row has an integral number of marks and the
normalized floor can pay every sufficiently small subset, it pays all of them. -/
theorem truncation {rho w W q z y f : ℝ} {M : ℕ}
    (rp : 0 < rho) (re : rho ≤ e) (qp : 0 < q) (zn : 0 ≤ z) (yn : 0 ≤ y)
    (room : 0 ≤ 1-2*e-W-2*q+z-2*y)
    (upper : f ≤ w*y+y^2/2)
    (strict : z < q*(1-2*e-W-2*q+z)+(1-e-w-2*q)*y-y^2/2)
    (pay : ∀ k : ℕ, k ≤ M →
      rho*k ≤ 1+z-W-2*q-2*y-rho →
      (1-rho)*(y-z)+q*(rho*k) ≤ f) :
    (1-rho)*(y-z)+q*(rho*M) ≤ f := by
  let L : ℕ := ⌊(1+z-W-2*q-2*y-rho)/rho⌋₊
  have bnn : 0 ≤ 1+z-W-2*q-2*y-rho := by
    linarith only [room,re,rp]
  have Lhi : (L:ℝ) ≤ (1+z-W-2*q-2*y-rho)/rho :=
    Nat.floor_le (div_nonneg bnn rp.le)
  have Llo : (1+z-W-2*q-2*y-rho)/rho < (L:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have hi : rho*L ≤ 1+z-W-2*q-2*y-rho := by
    have h := (le_div_iff₀ rp).mp Lhi
    linarith only [h]
  have lo : 1-2*e-W-2*q+z-2*y ≤ rho*L := by
    have h := (div_lt_iff₀ rp).mp Llo
    nlinarith only [h,re]
  by_cases ml : M ≤ L
  · have c := mul_le_mul_of_nonneg_left (show (M:ℝ) ≤ L by exact_mod_cast ml) rp.le
    exact pay M le_rfl (c.trans hi)
  have p := pay L (by omega) hi
  have low := mul_le_mul_of_nonneg_left lo qp.le
  have d := mul_nonneg (sub_nonneg.mpr re) yn
  have zz := mul_nonneg rp.le zn
  have H : (1-rho)*(y-z)+q*(1-2*e-W-2*q+z-2*y)-(w*y+y^2/2) ≤ 0 := by
    exact sub_nonpos.mpr ((add_le_add (le_refl ((1-rho)*(y-z))) low).trans (p.trans upper))
  have eq : q*(1-2*e-W-2*q+z)+(1-e-w-2*q)*y-y^2/2-z =
      ((1-rho)*(y-z)+q*(1-2*e-W-2*q+z-2*y)-(w*y+y^2/2))-(e-rho)*y-rho*z := by ring
  exfalso
  have hs := sub_pos.mpr strict
  rw [eq] at hs
  exact (not_lt_of_ge ((sub_le_self _ zz).trans ((sub_le_self _ d).trans H))) hs

end Credit2288

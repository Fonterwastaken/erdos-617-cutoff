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
  l u h w v A B W V q0 q1 x : ℝ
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
    linarith only [cap,mul_nonpos_of_nonneg_of_nonpos E.le (sub_nonpos.mpr h),
      mul_pos wp Ap,sq_nonneg A]
  have h1 := mul_nonneg (sub_nonneg.mpr re) (show 0 ≤ s-z by linarith only [zu,ua,as'])
  have h2 := mul_nonneg E.le (sub_nonneg.mpr zu)
  have h3 := mul_nonneg (sub_nonneg.mpr as'.le)
    (show 0 ≤ 1-e-w-(s+A)/2 by linarith only [der,sa,re,en])
  nlinarith only [cap,lower,h1,h2,h3]

/-- Force the occupancy of the heavy row from the floor on all other rows. -/
theorem occupancy (b : Band) {rho z y : ℝ} (rp : 0 < rho) (re : rho ≤ e)
    (zl : b.l ≤ z) (yn : 0 ≤ y) (yl : y ≤ 1)
    (outside : (1-rho)*(rho+z-y) ≤ (b.v+b.B/2)*(1-y)) : b.x ≤ y := by
  rcases b.forced with h|h
  · rw [h]; exact yn
  have E : 0 < 1-e := by norm_num [e]
  have R : 0 < 1-rho := by linarith only [E,re]
  have v : 0 ≤ b.v+b.B/2 := by linarith only [b.vp,b.Bp]
  have r1 := mul_nonneg R.le (sub_nonneg.mpr zl)
  have r2 := mul_nonneg R.le rp.le
  have r3 : 0 ≤ (1-(b.v+b.B/2)/(1-e)) := sub_nonneg.mpr b.forcedDen.le
  have h' : (1-rho)*(b.l-y) ≤ (b.v+b.B/2)*(1-y) := by
    linarith only [outside,r1,r2]
  by_cases hy : y ≤ b.l
  · have k := mul_nonneg (sub_nonneg.mpr re) (sub_nonneg.mpr hy)
    have h'' : (1-e)*(b.l-y) ≤ (b.v+b.B/2)*(1-y) := by linarith only [h',k]
    have div : ((b.v+b.B/2)/(1-e))*(1-y) = ((b.v+b.B/2)*(1-y))/(1-e) := by ring
    have hh : b.l-y ≤ ((b.v+b.B/2)/(1-e))*(1-y) := by
      rw [div]; apply (le_div_iff₀ E).mpr; linarith only [h'']
    exact le_of_mul_le_mul_left (show (1-(b.v+b.B/2)/(1-e))*b.x ≤
      (1-(b.v+b.B/2)/(1-e))*y by linarith only [h,hh]) (sub_pos.mpr b.forcedDen)
  · have hpos : 0 ≤ (b.v+b.B/2)/(1-e) := div_nonneg v E.le
    have k := mul_nonneg hpos (show 0 ≤ 1-b.l by
      have hg : g < (1:ℝ) := by norm_num [g]
      linarith only [b.lu,b.ug,hg])
    have hx : b.x ≤ b.l := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr b.forcedDen)
      linarith only [h,k]
    exact hx.trans (le_of_not_ge hy)

/-- The final guard extends from the endpoints of the certified rectangle. -/
theorem row_conflict {w q c D z y u x A : ℝ}
    (qp : 0 < q) (ql : q < 1) (zu : z ≤ u)
    (xn : 0 ≤ x) (xy : x ≤ y) (yA : y ≤ A) (AD : A < D)
    (final : u < q*(c+u)+D*x-x^2/2) :
    z < q*(c+z)+D*y-y^2/2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr ql.le) (sub_nonneg.mpr zu)
  have h2 := mul_nonneg (sub_nonneg.mpr xy)
    (show 0 ≤ D-(y+x)/2 by linarith only [xy,yA,AD])
  nlinarith only [final,h1,h2]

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
  nlinarith only [upper,strict,p,low,d,zz]

end Credit2288

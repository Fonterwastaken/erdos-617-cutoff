import HallSelector
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Finset
open scoped BigOperators
namespace V60
set_option linter.unusedSectionVars false

def quad (c w : Rat) : Rat := c*w-w*(w-1)/2

theorem concaveAbove (c a b w t : Rat)
    (hab : a<b) (haw : a≤w) (hwb : w≤b)
    (ha : t<quad c a) (hb : t<quad c b) :
    t<quad c w := by
  by_cases hwa : w=a
  · simpa [hwa] using ha
  by_cases hwb' : w=b
  · simpa [hwb'] using hb
  have hp1 := mul_pos (sub_pos.mpr (lt_of_le_of_ne hwb hwb')) (sub_pos.mpr ha)
  have hp2 := mul_pos (sub_pos.mpr (lt_of_le_of_ne haw (Ne.symm hwa))) (sub_pos.mpr hb)
  have hp3 : 0≤(w-a)*(b-w)*(b-a)/2 := by
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr haw) (sub_nonneg.mpr hwb))
      (sub_nonneg.mpr hab.le)) (by decide)
  have heq : (b-a)*(quad c w-t) =
      (b-w)*(quad c a-t)+(w-a)*(quad c b-t)+(w-a)*(b-w)*(b-a)/2 := by
    unfold quad
    ring
  have hpos : 0<(b-a)*(quad c w-t) := by
    rw [heq]
    linarith
  by_contra hn
  have hnon := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le)
    (sub_nonpos.mpr (le_of_not_gt hn))
  linarith

theorem highContactCount (R b w q lam : Rat)
    (hR : 997≤R) (hb : 1≤b) (hbmax : b≤47/1000*R)
    (hwb : w≤R+1) (hl1 : 1≤lam) (hl2 : lam≤2)
    (hq : 1/2<q) (hprod : 0≤lam*q-1)
    (hlo : 0<(lam*q-1)*997+lam/2-lam*lam/2)
    (hhi : 1<(q-1/2)*997)
    (hquota : quad (q*R+b-1) w≤R*b) :
    w<lam*b := by
  have hbpos : 0<b := by linarith
  have hRpos : 0<R := by linarith
  have hlpos : 0<lam := by linarith
  have hcoef : 0≤lam-lam*lam/2 := by
    have hh := mul_nonneg hlpos.le (sub_nonneg.mpr hl2)
    nlinarith
  have hRprod := mul_nonneg hprod (sub_nonneg.mpr hR)
  have hbprod := mul_nonneg hcoef (sub_nonneg.mpr hb)
  have hbracket : 0<(lam*q-1)*R+(lam-lam*lam/2)*b-lam/2 := by
    nlinarith
  have hleft : R*b<quad (q*R+b-1) (lam*b) := by
    have hp := mul_pos hbpos hbracket
    unfold quad
    nlinarith
  have hqprod := mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hR)
  have hrightBracket : 0<(q-1/2)*R-1 := by nlinarith
  have hright : R*b<quad (q*R+b-1) (R+1) := by
    have hp := mul_pos (show 0<R+1 by linarith) hrightBracket
    unfold quad
    nlinarith
  have hends : lam*b<R+1 := by
    have hh := mul_le_mul_of_nonneg_right hl2 hbpos.le
    linarith
  by_contra hn
  have hbad := concaveAbove (q*R+b-1) (lam*b) (R+1) w (R*b)
    hends (le_of_not_gt hn) hwb hleft hright
  linarith

theorem shiftedThreshold (R x z : Rat) (hR : 997≤R)
    (hprod : 0≤x*z-47/1000)
    (hgap : x+z<(x*z-47/1000)*997) :
    (47/1000:Rat)*R*R+1 < (x*R-1)*(z*R-1) := by
  have h1 := mul_nonneg hprod (sub_nonneg.mpr hR)
  have h2 : 0<(x*z-47/1000)*R-x-z := by nlinarith
  have h3 := mul_pos (show 0<R by linarith) h2
  nlinarith

theorem crossContactAlternative (R z p y y' u v m n : Rat)
    (hR : 0<R) (hp : 0<p)
    (hy : z*R≤y) (hy' : z*R≤y')
    (hm : y-u≤m) (hn : y'-v≤n)
    (hcross : m*n≤p*p*R*R) :
    (z-p)*R≤u ∨ (z-p)*R≤v := by
  by_contra hh
  have hu : u<(z-p)*R := by
    exact lt_of_not_ge (fun h => hh (Or.inl h))
  have hv : v<(z-p)*R := by
    exact lt_of_not_ge (fun h => hh (Or.inr h))
  have hm' : p*R<m := by linarith
  have hn' : p*R<n := by linarith
  have hpr : 0<p*R := mul_pos hp hR
  have hbad := mul_lt_mul hm' hn'.le hpr (lt_trans hpr hn').le
  nlinarith

variable {J W P E : Type} [DecidableEq J] [DecidableEq W] [DecidableEq P]
/-- An injective charge to a contact endpoint, label and eligible partner
    bounds the total missing-pair count by the summed group capacity. -/
theorem finiteCharge [Fintype E] (labels : Finset J) (contacts : J→Finset W)
    (partners : J→W→Finset P) (g : J→Nat)
    (f : E ↪ (Σ j : J, Σ _ : W, P))
    (hf : ∀ e : E, f e ∈ labels.sigma (fun j => (contacts j).sigma (partners j)))
    (hg : ∀ j ∈ labels, ∀ w ∈ contacts j, (partners j w).card≤g j) :
    Fintype.card E≤∑ j ∈ labels, (contacts j).card*g j := by
  classical
  have hsub : (Finset.univ : Finset E).map f ⊆
      labels.sigma (fun j => (contacts j).sigma (partners j)) := by
    intro x hx
    obtain ⟨e,he,hx'⟩ := Finset.mem_map.mp hx
    exact hx' ▸ hf e
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map,Finset.card_univ,Finset.card_sigma] at hc
  apply le_trans hc
  apply V56.sumNatMono
  intro j hj
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ w ∈ contacts j, g j :=
      V56.sumNatMono _ _ _ (fun w hw => hg j hj w hw)
    _ = _ := by simp

theorem finalBudget (R D L C : Rat) (hR : 0<R)
    (hC : 0≤C) (hC1 : C<1) (hD : D≤R+1)
    (h : R*(L+1)≤C*R*D) :
    L<C*R := by
  have he : L+1≤C*D := by
    by_contra hn
    have hp := mul_pos hR (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith
  have hc := mul_le_mul_of_nonneg_left hD hC
  linarith

def constants (z l x : Rat) : Bool :=
  let q := z-57/1000
  decide (1/2<z ∧ 0<x ∧ x<z ∧ 1<x*997 ∧ 1<z*997 ∧
    0≤x*z-47/1000 ∧ x+z<(x*z-47/1000)*997 ∧
    1≤l ∧ l≤2 ∧ 1/2<q ∧ 0≤l*q-1 ∧
    0<(l*q-1)*997+l/2-l*l/2 ∧ 1<(q-1/2)*997 ∧
    x+l*47/1000<1)

theorem table56 : constants (56/100) 2 (86/1000)=true := by decide +kernel
theorem table60 : constants (60/100) (185/100) (80/1000)=true := by decide +kernel
theorem table70 : constants (70/100) (156/100) (69/1000)=true := by decide +kernel
theorem table82 : constants (82/100) (132/100) (60/1000)=true := by decide +kernel
theorem table90 : constants (90/100) (119/100) (54/1000)=true := by decide +kernel
theorem crossing998 : (((57:Rat)/1000)^2-((47:Rat)/1000)^2)*997>1 := by decide +kernel
theorem diagnosticExcluded : (900:Rat)≥(90/100)*997 ∧
    (228:Rat)>((54:Rat)/1000+(119/100)*(47/1000))*998 := by decide +kernel
#print axioms concaveAbove
#print axioms highContactCount
#print axioms shiftedThreshold
#print axioms crossContactAlternative
#print axioms finiteCharge
#print axioms finalBudget
#print axioms table56
#print axioms table60
#print axioms table70
#print axioms table82
#print axioms table90
#print axioms crossing998
#print axioms diagnosticExcluded
end V60

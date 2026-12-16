import Band
namespace V61C

/-- Count charged partners in a single owner row, using their total
    light-miss deficiency budget, not the worst individual miss. -/
theorem partnerRatio (g b d n t : Rat)
    (hg : 0<g) (hd : 503/1000≤d) (ht : 503/1000≤t) (hts : t≤943/1000)
    (hn : n≤g) (hc : n*(943/1000-d)≤b)
    (hcase : t=503/1000 ∨ g*(943/1000-t)=b) :
    n*t≤g*d := by
  by_cases hdt : t≤d
  · have h1 := mul_le_mul_of_nonneg_right hn (show 0≤t by linarith)
    have h2 := mul_le_mul_of_nonneg_left hdt hg.le
    linarith
  rcases hcase with hq | heq
  · linarith
  have hlt : d<t := lt_of_not_ge hdt
  have hspos : 0<943/1000-d := by linarith
  have hquad := mul_nonneg (sub_nonneg.mpr hlt.le) (show 0≤d+t-943/1000 by linarith)
  have hp : t*(943/1000-t)≤d*(943/1000-d) := by nlinarith
  have hp' := mul_le_mul_of_nonneg_left hp hg.le
  have hc' := mul_le_mul_of_nonneg_right hc (show 0≤t by linarith)
  have heq' := congrArg (fun x : Rat => x*t) heq
  by_contra hbad
  have hh := mul_pos (sub_pos.mpr (lt_of_not_ge hbad)) hspos
  nlinarith

theorem degreeBudget (R b w d : Rat) (hR : 0<R) (hw : 0≤w)
    (hcap : w+1≤2*b)
    (hquota : R*d≤R*b+(1-b)*w+w*(w-1)/2) : d≤b := by
  have hh := mul_nonpos_of_nonneg_of_nonpos hw (show w+1-2*b≤0 by linarith)
  by_contra hn
  have hp := mul_pos hR (sub_pos.mpr (lt_of_not_ge hn))
  nlinarith

theorem priceUpper (f g b t : Rat) (hb : 0≤b) (ht : 503/1000≤t)
    (hprod : f*t=g) (hdef : g*(943/1000-t)≤b) :
    (943:Rat)/1000*(503/1000)*f≤(503:Rat)/1000*g+b := by
  have h1 := mul_le_mul_of_nonneg_left hdef (show (0:Rat)≤503/1000 by decide +kernel)
  have h2 := mul_le_mul_of_nonneg_left ht hb
  by_contra hn
  have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) (show 0<t by linarith)
  nlinarith

theorem dominant89 (R f g b t : Rat) (hR : 0<R) (hb : b≤47/1000*R)
    (ht : 503/1000≤t) (hprod : f*t=g)
    (hdef : g*(943/1000-t)≤b) (hf : R<f) :
    89/100*R<g := by
  have hGt := mul_lt_mul_of_pos_right hf (show 0<t by linarith)
  rw [hprod] at hGt
  have hqR := mul_le_mul_of_nonneg_left ht hR.le
  have hgq : (503:Rat)/1000*R<g := lt_of_le_of_lt hqR hGt
  have hgpos : 0<g := lt_trans (mul_pos (by decide +kernel) hR) hgq
  have hp := mul_lt_mul_of_pos_right hGt hgpos
  have hd := mul_le_mul_of_nonneg_left hdef hR.le
  have hb' := mul_le_mul_of_nonneg_right hb hR.le
  by_contra hn
  have hgeom := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
    (show 0≤89/100*R+g-943/1000*R by linarith)
  have hRR := mul_pos hR hR
  nlinarith

theorem cap65 (R f g b t : Rat) (hR : 0<R) (hb : b≤47/1000*R)
    (hg : g≤65/100*R) (ht : 503/1000≤t)
    (hprod : f*t=g) (hdef : g*(943/1000-t)≤b) :
    f≤3/4*R := by
  by_contra hn
  have hGt := mul_lt_mul_of_pos_right (lt_of_not_ge hn) (show 0<t by linarith)
  rw [hprod] at hGt
  have hqR := mul_le_mul_of_nonneg_left ht (show 0≤(3:Rat)/4*R by linarith)
  have hlow : (1509:Rat)/4000*R<g := by linarith
  have hgpos : 0<g := by linarith
  have hgeom := mul_nonneg (sub_nonneg.mpr hlow.le) (sub_nonneg.mpr hg)
  have hU := mul_le_mul_of_nonneg_left hg hR.le
  have hB := mul_le_mul_of_nonneg_right hb hR.le
  have hRR := mul_pos hR hR
  have hpoly : g*g<3/4*R*(943/1000*g-b) := by nlinarith
  have hp := mul_lt_mul_of_pos_right hGt hgpos
  have hd := mul_le_mul_of_nonneg_left hdef (show 0≤(3:Rat)/4*R by linarith)
  nlinarith

theorem pureBandImpossible (R B b : Rat) (hR : 997≤R) (hRhi : R≤1808)
    (hb0 : 0≤b) (hb : b≤47/1000*R) (hB : b+13≤B)
    (h : (943:Rat)/1000*(503/1000)*R*(B+1) ≤
      (503:Rat)/1000*(b*(R-27)+2*B)+b*B) : False := by
  have hcoef : 0≤(943:Rat)/1000*(503/1000)*R-2*(503/1000)-b := by linarith
  have hh := mul_nonneg hcoef (show 0≤B-b-13 by linarith)
  have hcollapsed : (943:Rat)/1000*(503/1000)*R*(b+14) ≤
      (503:Rat)/1000*(b*(R-25)+26)+b*b+13*b := by nlinarith
  have hdec := mul_nonneg (sub_nonneg.mpr hb)
    (show 0≤b+47/1000*R+28671/1000000*R+425/1000 by linarith)
  have hmax : -(3556537:Rat)/1000000000*R*R+6620631/1000000*R-6539/500≤0 := by
    nlinarith
  have hprod := mul_nonneg (sub_nonneg.mpr hRhi) (show 0≤R by linarith)
  nlinarith

theorem reserveDegree (R b o w d S : Rat) (hR : 0<R) (hw : 0≤w)
    (hcap : w+1≤2*b) (ho : o≤52/1000*R) (hd : 503/1000*w≤d)
    (hquota : R*d+(b-o-1)*w-w*(w-1)/2≤S) :
    (451:Rat)/503*R*d≤S := by
  have h1 := mul_nonneg hw (show 0≤2*b-w-1 by linarith)
  have h2 := mul_le_mul_of_nonneg_right ho hw
  have h3 := mul_le_mul_of_nonneg_left hd (show 0≤(52:Rat)/503*R by linarith)
  nlinarith

theorem jointDegreePayment (R d S ci ch : Rat) (hR : 0≤R) (hd : 0≤d)
    (hi : (123:Rat)/20*ci≤S) (hreserve : (451:Rat)/503*R*d≤S)
    (hcharge : ch≤3/4*R*d) : ci+ch≤S := by
  have hp := mul_le_mul_of_nonneg_right
    (show (3:Rat)/4≤(103/123)*(451/503) by decide +kernel) (mul_nonneg hR hd)
  have hs := mul_le_mul_of_nonneg_left hreserve (show (0:Rat)≤103/123 by decide +kernel)
  nlinarith

theorem sampled56 : V61.constants (47/1000) (57/1000) (56/100) 2=true := by decide +kernel
theorem analyticMargin :
    ((6620631:Rat)/1000000-(3556537/1000000000)*1808)*997-6539/500
      =22095358461/125000000 := by decide +kernel
#print axioms partnerRatio
#print axioms degreeBudget
#print axioms priceUpper
#print axioms dominant89
#print axioms cap65
#print axioms pureBandImpossible
#print axioms reserveDegree
#print axioms jointDegreePayment
#print axioms sampled56
#print axioms analyticMargin
end V61C

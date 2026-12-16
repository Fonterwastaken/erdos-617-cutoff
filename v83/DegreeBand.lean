import DeletionOccupancy
namespace V83Band

/-- The deletion credit covers the whole degree deficit of a low
    double when the weighted budget is at most four fifths of r. -/
theorem feeCoversDeficit (r E D t L delta S : Int)
    (ht : 0≤t) (hL : r-E≤L) (hd : r-E≤delta)
    (hD : D≤E) (hE : 5*E≤4*r) (hr : 0≤r)
    (hS : (t+delta)*(L+t)≤S) : D*t≤S := by
  have hg : 0≤r-E := by omega
  have h1 := mul_le_mul (show t+(r-E)≤t+delta by omega)
    (show t+(r-E)≤L+t by omega)
    (show 0≤t+(r-E) by omega) (show 0≤t+delta by omega)
  have h2 := sq_nonneg (t-(r-E))
  have h3 := mul_le_mul_of_nonneg_right (show D≤4*(r-E) by omega) ht
  nlinarith

theorem degreeBudget (r D F C C0 P Q : Int)
    (hglobal : C0+Q-P+(r-D-C)*F≤0)
    (hinc : 4*(P-Q)≤D*(2*D+F)) :
    4*C0-2*D*D+(4*r-5*D-4*C)*F≤0 := by nlinarith

/-- Uniform extra excluded interval, even with higher supports:
    0.728 r <= D <= E <= 0.8 r and h <= 22. -/
theorem rank22Band (r h D E F C C0 : Int)
    (hr : 998≤r) (hh : 1≤h) (hh22 : h≤22)
    (hD : 728*r≤1000*D) (hF : 0≤F)
    (hEF : E=D+F) (hE : 5*E≤4*r)
    (hC : C≤22)
    (hC0 : C0=r*D+D+2*r-1-r*h*(h-1)-2*h)
    (hbudget : 4*C0-2*D*D+(4*r-5*D-4*C)*F≤0) : False := by
  have hr0 : 0≤r := by omega
  have hDle : D≤r := by omega
  have hrD : 0≤D := by omega
  have hhh : h*(h-1)≤462 := by
    have hm := mul_le_mul hh22 (show h-1≤21 by omega)
      (show 0≤h-1 by omega) (show 0≤(22:Int) by omega)
    nlinarith
  have hhh' := mul_le_mul_of_nonneg_left hhh hr0
  have hp := mul_nonneg (show 0≤1000*D-728*r by omega)
      (show 0≤1272*r-1000*D by omega)
  have hq : 926016*r*r≤1000000*(2*r*D-D*D) := by nlinarith
  have hrq := mul_nonneg (show 0≤r-998 by omega) hr0
  have hbase : 0<4*C0-2*D*D := by nlinarith
  by_cases hsmall : 100*D≤78*r
  · have hpen := mul_nonneg (show 0≤4*r-5*D-4*C by omega) hF
    nlinarith
  · have hp2 := mul_nonneg (show 0≤100*D-78*r by omega)
      (show 0≤122*r-100*D by omega)
    have hq2 : 9516*r*r≤10000*(2*r*D-D*D) := by nlinarith
    have hpen := mul_le_mul_of_nonneg_right (show -88≤4*r-5*D-4*C by omega) hF
    have hFsmall : 50*F≤r := by omega
    nlinarith

#print axioms feeCoversDeficit
#print axioms degreeBudget
#print axioms rank22Band
end V83Band

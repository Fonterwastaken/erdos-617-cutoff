import DegreeBand
open Finset
open scoped BigOperators
namespace V84
set_option linter.unusedSectionVars false

/-- The sum of both missed lists is bounded by the common cross-edge
    budget, when each list has at least z points. -/
theorem productSum (x y z e : Int)
    (hx : z≤x) (hy : z≤y) (he : x*y≤e) :
    z*(x+y)≤z*z+e := by
  have hh := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  nlinarith

/-- Rank-q joint group budget obtained from the hereditary quota and
    an upper bound L on the complement-neighbourhood size. -/
theorem jointGroup (R q k K L e m M delta : Int)
    (hquota : (q-1)*R*k-M≤K-e+m)
    (hdelta : delta=L*k-M-2*m) :
    e+m+delta≤K+(L-(q-1)*R)*k := by nlinarith

/-- High-minimum-miss order statistic. M is total private missed
    mass, e is the one common cross-edge count, m counts missing
    pairs internal to the selected group. -/
theorem quantileNecessary (R q k z K e m M : Int)
    (hz : 0≤z) (hquota : (q-1)*R*k-M≤K-e+m)
    (hmiss : z*M≤k*((q-2)*R*z+z*z+e)) :
    z*k*(R-z)≤z*K+z*m+(k-z)*e := by
  have hh := mul_le_mul_of_nonneg_left hquota hz
  nlinarith

theorem quantileCap (R k z K H e m M : Int)
    (hz : 0≤z) (hm : m≤M) (he : e+m≤H)
    (h : z*k*(R-z)≤z*K+z*m+(k-z)*e) :
    z*k*(R-z)≤z*K+z*min M (H-e)+(k-z)*e := by
  have hh := mul_le_mul_of_nonneg_left (le_min hm (by omega : m≤H-e)) hz
  omega

/-- Uniform large-group restriction without evaluating the kink:
    if k>=2z, the shared budget forces the displayed inequality. -/
theorem largeGroup (R k z K ell e m : Int)
    (hz : 0<z) (hk : 2*z≤k) (he : e≤K)
    (hjoint : e+m≤K+ell*k)
    (h : z*k*(R-z)≤z*K+z*m+(k-z)*e) :
    z*(R-ell-z)≤K := by
  have h1 := mul_le_mul_of_nonneg_left hjoint (show 0≤z by omega)
  have h2 := mul_le_mul_of_nonneg_left he (show 0≤k-2*z by omega)
  have h3 : k*(z*(R-ell-z))≤k*K := by nlinarith
  by_contra hn
  have hp := mul_lt_mul_of_pos_left (show K<z*(R-ell-z) by omega)
    (show 0<k by omega)
  omega

/-- A piecewise-affine budget has its maximum at an endpoint or the
    kink. Both affine expressions and the kink are in integer units. -/
def objective (z k K H M e : Int) : Int :=
  z*K+z*min M (H-e)+(k-z)*e

theorem kinkMax (z k K H M lo hi e : Int)
    (hlo : lo≤e) (hhi : e≤hi) (_hz : 0≤z) :
    objective z k K H M e ≤
      max (objective z k K H M lo)
        (max (objective z k K H M hi)
          (objective z k K H M (min hi (max lo (H-M))))) := by
  let c := min hi (max lo (H-M))
  have low (a b : Int) (ha : a≤H-M) (hb : b≤H-M) :
      objective z k K H M a-objective z k K H M b=(k-z)*(a-b) := by
    unfold objective
    rw [min_eq_left (by omega : M≤H-a),min_eq_left (by omega : M≤H-b)]
    ring
  have high (a b : Int) (ha : H-M≤a) (hb : H-M≤b) :
      objective z k K H M a-objective z k K H M b=(k-2*z)*(a-b) := by
    unfold objective
    rw [min_eq_right (by omega : H-a≤M),min_eq_right (by omega : H-b≤M)]
    ring
  have hmax : objective z k K H M e≤max (objective z k K H M lo)
      (max (objective z k K H M hi) (objective z k K H M c)) := by
    by_cases hek : e≤H-M
    · by_cases hs : 0≤k-z
      · have hc : e≤c := le_min hhi ((hek.trans (le_max_right _ _)))
        have hck : c≤H-M := by
          dsimp [c]
          exact (min_le_right _ _).trans (max_le (hlo.trans hek) le_rfl)
        have heq := low c e hck hek
        have hprod := mul_nonneg hs (show 0≤c-e by omega)
        exact (show objective z k K H M e≤objective z k K H M c by omega).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · have heq := low lo e (hlo.trans hek) hek
        have hprod := mul_nonneg (show 0≤z-k by omega) (show 0≤e-lo by omega)
        have hprod' : 0≤(k-z)*(lo-e) := by nlinarith
        exact (show objective z k K H M e≤objective z k K H M lo by omega).trans (le_max_left _ _)
    · have hke : H-M≤e := by omega
      by_cases hs : 0≤k-2*z
      · have heq := high hi e (hke.trans hhi) hke
        have hprod := mul_nonneg hs (show 0≤hi-e by omega)
        exact (show objective z k K H M e≤objective z k K H M hi by omega).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · have hc : c≤e := (min_le_right _ _).trans (max_le hlo hke)
        have hck : H-M≤c := le_min (hke.trans hhi) (le_max_right _ _)
        have heq := high c e hck hke
        have hprod := mul_nonneg (show 0≤2*z-k by omega) (show 0≤e-c by omega)
        have hprod' : 0≤(k-2*z)*(c-e) := by nlinarith
        exact (show objective z k K H M e≤objective z k K H M c by omega).trans
          ((le_max_right _ _).trans (le_max_right _ _))
  exact hmax

/-- Finite sum version of the common budget, with actual supported
    missed masses already bounded pointwise. -/
theorem sumMissBound {V : Type} [DecidableEq V] (Z : Finset V)
    (m : V→Nat) (z A : Nat)
    (h : ∀ v∈Z,z*m v≤A) :
    z*(∑ v∈Z,m v)≤Z.card*A := by
  have hh := V56.sumNatMono Z (fun v=>z*m v) (fun _=>A) h
  have hl : (∑ v∈Z,z*m v)=z*(∑ v∈Z,m v) := by
    induction Z using Finset.induction_on with
    | empty => simp
    | @insert v Z hv ih =>
      rw [Finset.sum_insert hv,Finset.sum_insert hv,ih,Nat.mul_add]
  rw [hl] at hh
  simpa using hh

#print axioms productSum
#print axioms jointGroup
#print axioms quantileNecessary
#print axioms quantileCap
#print axioms largeGroup
#print axioms kinkMax
#print axioms sumMissBound
end V84

module
public import New617.Energy
public import StabilityMoment
public import ReserveMoment
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace CaseA.Model.Frame

variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} (F : M.Frame u r)

/-- The global covering identity bounds the residual independently of the
    routing and major-moment argument. -/
theorem mass_residual : F.d ≤ u.A + M.ρ := by
  have hsum : (∑ i ∈ F.L, M.mass (F.C i)) ≤ ∑ i ∈ F.L, M.mass (F.B i) :=
    sum_le_sum fun i hi => M.mass_mono (F.inc i hi)
  have heq : M.mass F.Y + ∑ i ∈ F.L, M.mass (F.B i) = (F.L.card:ℝ)+F.k+M.ρ := by
    rw [F.cover,M.mass_sub (subset_univ _), M.mass_sum F.sep,M.totalmass F.hn F.rate,
      sub_add_cancel,← Nat.cast_add,F.count]
  have hdef := F.deficit
  change (∑ i ∈ F.L, (1-M.mass (F.C i))) ≤ u.A at hdef
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hdef
  unfold d
  linarith only [hsum,heq,hdef]

theorem mass_major (cap : u.A+eps ≤ u.x) : F.d ≤ u.x := by
  linarith only [F.mass_residual,F.hρ,cap]

/-- Certified weighted rank bound with the positive residual square removed.
    Retains the exact variance before comparison with the scalar envelope.
    The half-rank hypothesis is explicit, never inferred from numerical search. -/
theorem moment_tangent {q : V → ℝ} (h : ∀ i ∈ F.L, q i ∈ Set.Icc (0:ℝ) 1)
    {Q T : ℝ} (hq : (∑ i ∈ F.L, q i*F.a i) ≤ u.a*Q)
    (ht : F.k + (∑ i ∈ F.L, q i) ≤ T) (cap : eps*T ≤ 1/2) :
    M.interaction F.Y F.C F.L q ≤ F.beta +
        (max 0 ((∑ i ∈ F.L, q i*F.a i)-F.d))^2 + eps*(T^2-u.N) ∧
      (0 ≤ ∑ i ∈ F.L, q i*F.a i) ∧ (∑ i ∈ F.L, q i*F.a i) ≤ u.a*Q := by
  let D := ∑ i ∈ F.L, q i*F.a i
  let S := (F.k:ℝ)+(∑ i ∈ F.L,q i)
  let v := ∑ i ∈ F.L, (q i)^2*((F.a i)^2+M.ρ)
  let c := ∑ i ∈ F.L, q i*(1-q i)*F.a i
  have Dn : 0 ≤ D := sum_nonneg fun i hi => mul_nonneg (h i hi).1 (F.a0 hi)
  have qn := sum_nonneg (s:=F.L) (f:=q) fun i hi => (h i hi).1
  have Sn : 0 ≤ S := add_nonneg (Nat.cast_nonneg _) qn
  have Tn : 0 ≤ T := Sn.trans ht
  have ep : 0 ≤ eps := by norm_num [eps]
  have half : M.ρ*S ≤ 1/2 :=
    ((mul_le_mul_of_nonneg_right F.hρ Sn).trans (mul_le_mul_of_nonneg_left ht ep)).trans cap
  have muh : F.d-D ≤ 1 := by
    have hh : F.d ≤ 1 := F.hi
    linarith only [hh,Dn]
  have exactB := M.weighted_tangent F.floor F.Y F.k F.d (by unfold d;ring) F.C F.L q
    F.kpos (by rw [add_comm,F.count]) F.clq F.outside F.csep h
    (F.d-D) S v c rfl rfl rfl rfl (fun i hi => F.a0 hi) muh half
  have vn : 0 ≤ v := sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) M.pos.le)
  have kn : (u.N:ℝ) ≤ F.k := Nat.cast_le.mpr F.low
  have kt : (F.k:ℝ) ≤ T := (le_add_of_nonneg_right qn).trans ht
  have atLeast : 1 ≤ (F.k:ℝ) := by exact_mod_cast F.kpos
  have nn : 0 ≤ T^2-(u.N:ℝ) := by nlinarith only [kn,kt,atLeast]
  have rs : M.ρ*(S^2-(F.k:ℝ)) ≤ eps*(T^2-u.N) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub (pow_le_pow_left₀ Sn ht 2) kn) M.pos.le).trans
      (mul_le_mul_of_nonneg_right F.hρ nn)
  have em : -(F.d-D) = D-F.d := by ring
  rw [em] at exactB
  refine ⟨?_,Dn,hq⟩
  change M.interaction F.Y F.C F.L q ≤ (M.phi F.Y-(F.k:ℝ))+(max 0 (D-F.d))^2+eps*(T^2-u.N)
  linarith only [exactB,vn,rs]

/-- Extension consumer with the same negative guard, but no positive square. -/
theorem errorBound_tangent {q : V → ℝ} (h : ∀ i ∈ F.L, q i ∈ Set.Icc (0:ℝ) 1)
    {Q T b : ℝ} (hq : (∑ i ∈ F.L, q i*F.a i) ≤ u.a*Q)
    (ht : F.k+(∑ i ∈ F.L,q i) ≤ T) (cap : eps*T ≤ 1/2)
    (neg : (u.η+u.a*Q)^2+eps*(T^2-u.N) ≤ b)
    (pos : eps*(T^2-u.N) ≤ b) :
    M.interaction F.Y F.C F.L q ≤ F.beta+b := by
  obtain ⟨a,n,w⟩ := F.moment_tangent h hq ht cap
  have lo : -u.η ≤ F.d := F.lo
  rcases le_total F.d (∑ i ∈ F.L,q i*F.a i) with m|m
  · rw [max_eq_right (sub_nonneg.mpr m)] at a
    have z := pow_le_pow_left₀ (sub_nonneg.mpr m) (show
      (∑ i ∈ F.L,q i*F.a i)-F.d ≤ u.η+u.a*Q by linarith only [w,lo]) 2
    linarith only [z,a,neg]
  rw [max_eq_left (sub_nonpos.mpr m)] at a
  linarith only [a,pos]

#print axioms mass_residual
#print axioms mass_major
#print axioms moment_tangent
#print axioms errorBound_tangent
end CaseA.Model.Frame

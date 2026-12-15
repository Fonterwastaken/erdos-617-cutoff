module
public import New617.Weighted
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace CaseA.Model

/-- Scalar half of the greedy partition stability theorem.
    The combinatorial greedy construction is documented separately. -/
theorem stability_counts (E L B M C : ℝ)
    (hE : E = B-M+C) (hB : L ≤ B) (hMC : 2*M ≤ C) :
    M ≤ E-L ∧ C ≤ 2*(E-L) ∧ B-L+C/2 ≤ E-L := by
  constructor
  · linarith only [hE,hB,hMC]
  constructor
  · linarith only [hE,hB,hMC]
  · linarith only [hE,hMC]

/-- Row reweighting: two endpoint inequalities improve the moment at
    every intermediate weight. D is the signed excess at weight zero. -/
theorem endpoint_bound (I H B D t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : I ≤ B) (h1 : I ≤ B-2*D) :
    I+2*t*H ≤ B+2*t*(H-D)-max (2*(1-t)*D) (-2*t*D) ∧
      0 ≤ max (2*(1-t)*D) (-2*t*D) := by
  constructor
  · rcases le_total (-2*t*D) (2*(1-t)*D) with h|h
    · rw [max_eq_left h]
      linarith only [h1]
    · rw [max_eq_right h]
      linarith only [h0]
  · rcases le_total 0 D with h|h
    · have hp := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (sub_nonneg.mpr ht1)) h
      exact hp.trans (le_max_left _ _)
    · have hp := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ht0) (neg_nonneg.mpr h)
      have hq : 0 ≤ -2*t*D := by linarith only [hp]
      exact hq.trans (le_max_right _ _)

/-- Both corrected integer tangents eliminate the positive residual square
    when the weighted rank is at most half the global rank. The negative
    residual square and the exact rank contribution are unchanged. -/
theorem tangent_positive_part (I p k mu rho T v c : ℝ)
    (rp : 0 ≤ rho) (cn : 0 ≤ c) (muhi : mu ≤ 1)
    (small : rho*T ≤ 1/2)
    (h0 : I ≤ p-k+mu^2+rho*(T^2-k)-v)
    (h1 : I ≤ p-k+mu^2+rho*(T^2-k)-v-2*(mu*(1-rho*T)+rho*c)) :
    I ≤ p-k+(max 0 (-mu))^2+rho*(T^2-k)-v := by
  by_cases hn : 0 ≤ mu
  · rw [max_eq_left (by linarith only [hn])]
    have a := mul_nonneg hn (sub_nonneg.mpr muhi)
    have b := mul_nonneg hn (sub_nonneg.mpr small)
    have cc := mul_nonneg rp cn
    nlinarith only [h1,a,b,cc]
  · rw [max_eq_right (by linarith only [hn])]
    nlinarith only [h0]

/-- Graph version: exact correction, with the original weighted-rank term.
    All weights, disjointness and rank assumptions remain explicit. -/
theorem weighted_tangent {V ι : Type*} (M : Model V) {r : ℕ}
    (base : M.Floors r) (Y : Finset V) (k : ℕ) (d : ℝ)
    (ord : M.mass Y = k+d) (C : ι → Finset V) (L : Finset ι) (q : ι → ℝ)
    (lo : 1 ≤ k) (hi : k+L.card ≤ r)
    (clq : ∀ i ∈ L, M.G.IsClique (C i : Set V))
    (out : ∀ i ∈ L, Disjoint (C i) Y)
    (sep : (L : Set ι).PairwiseDisjoint C)
    (qt : ∀ i ∈ L, q i ∈ Set.Icc (0:ℝ) 1)
    (mu T v c : ℝ)
    (hmu : mu = d-∑ i ∈ L, q i*(1-M.mass (C i)))
    (hT : T = (k:ℝ)+∑ i ∈ L, q i)
    (hv : v = ∑ i ∈ L, (q i)^2*((1-M.mass (C i))^2+M.ρ))
    (hc : c = ∑ i ∈ L, q i*(1-q i)*(1-M.mass (C i)))
    (an : ∀ i ∈ L, 0 ≤ 1-M.mass (C i))
    (muhi : mu ≤ 1) (small : M.ρ*T ≤ 1/2) :
    M.interaction Y C L q ≤ M.phi Y-k+(max 0 (-mu))^2+M.ρ*(T^2-k)-v := by
  have h0 := M.weighted_exact base Y k d ord C L q 0 (Or.inl rfl) lo hi clq out sep qt
  have h1 := M.weighted_exact base Y k d ord C L q 1 (Or.inr rfl) lo hi clq out sep qt
  rw [← hmu,← hT,← hv,← hc] at h0 h1
  have cn : 0 ≤ c := by
    rw [hc]
    exact sum_nonneg fun i hi => mul_nonneg (mul_nonneg (qt i hi).1 (sub_nonneg.mpr (qt i hi).2)) (an i hi)
  apply tangent_positive_part _ _ _ _ _ _ _ _ M.pos.le cn muhi small
  · simpa only [mul_zero,zero_mul,sub_zero] using h0
  · simpa only [mul_one] using h1

#print axioms stability_counts
#print axioms endpoint_bound
#print axioms tangent_positive_part
#print axioms weighted_tangent
end CaseA.Model

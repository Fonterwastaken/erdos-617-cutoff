module
public import ReserveMoment
public import StabilityMoment
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace CaseA.Model

/-- An existing row may be put at weight zero or one; the rank of the
    full light-row set is not increased. This is the graph version of
    endpoint_bound, expressed using the other rows' moments. -/
theorem weighted_reweight {V ι : Type*} (M : Model V) {r : ℕ}
    (base : M.Floors r) (Y : Finset V) (k : ℕ) (d : ℝ)
    (ord : M.mass Y = k+d) (C : ι → Finset V) (L : Finset ι) (q : ι → ℝ)
    (i : ι) (fresh : i ∉ L)
    (b : ℝ) (choice : b = 0 ∨ b = 1)
    (lo : 1 ≤ k) (hi : k+1+L.card ≤ r)
    (clq : ∀ j ∈ insert i L, M.G.IsClique (C j : Set V))
    (out : ∀ j ∈ insert i L, Disjoint (C j) Y)
    (sep : (insert i L : Set ι).PairwiseDisjoint C)
    (qt : ∀ j ∈ insert i L, q j ∈ Set.Icc (0:ℝ) 1)
    (mu T v c a H D B : ℝ)
    (hmu : mu = d-∑ j ∈ L, q j*(1-M.mass (C j)))
    (hT : T = (k:ℝ)+∑ j ∈ L,q j)
    (hv : v = ∑ j ∈ L,(q j)^2*((1-M.mass (C j))^2+M.ρ))
    (hc : c = ∑ j ∈ L,q j*(1-q j)*(1-M.mass (C j)))
    (ha : a = 1-M.mass (C i))
    (hH : H = M.cross Y (C i)+(∑ j ∈ L,q j*M.cross (C j) (C i)))
    (hD : D = H-M.ρ*T+mu*a-b*(M.ρ*mu+a*(1-M.ρ*(T+1))))
    (hB : B = M.phi Y-k+mu^2+M.ρ*(T^2-k)-v-2*b*(mu*(1-M.ρ*T)+M.ρ*c)) :
    M.interaction Y C (insert i L) q ≤
       B+2*(q i)*(H-D)-max (2*(1-q i)*D) (-2*q i*D) := by
  have ii : i ∈ insert i L := mem_insert_self ..
  have sub : L ⊆ insert i L := subset_insert ..
  have cl0 (j) (hj : j ∈ L) := clq j (sub hj)
  have out0 (j) (hj : j ∈ L) := out j (sub hj)
  have sep0 : (L : Set ι).PairwiseDisjoint C :=
    fun _ hj _ hl ne => sep (sub hj) (sub hl) ne
  have qt0 (j) (hj : j ∈ L) := qt j (sub hj)
  have dis := (out i ii).symm
  have outX (j) (hj : j ∈ L) : Disjoint (C j) (C i) :=
    sep (sub hj) ii (fun e => fresh (e ▸ hj))
  have massX : M.mass (C i) = 1-a := by linarith only [ha]
  have h0 := M.weighted_exact base Y k d ord C L q b choice lo
    (by omega) cl0 out0 sep0 qt0
  rw [← hmu,← hT,← hv,← hc,← hB] at h0
  have h1 := M.weighted_reserve base Y (C i) k d a ord massX C L q b choice
    lo hi cl0 (clq i ii) dis out0 outX sep0 qt0 mu T v c hmu hT hv hc
  rw [← hH,← hD,← hB] at h1
  have plus : (∑ j ∈ L,q j*M.cross (C j) (Y ∪ C i)) =
      (∑ j ∈ L,q j*M.cross (C j) Y)+(∑ j ∈ L,q j*M.cross (C j) (C i)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [M.cross_join _ dis,mul_add]
  have interEq : M.interaction (Y ∪ C i) C L q =
      M.interaction Y C L q+2*(∑ j ∈ L,q j*M.cross (C j) (C i)) := by
    unfold interaction
    rw [plus]
    ring
  rw [M.interaction_step Y C L fresh dis q,interEq,M.cross_sym (C i) Y]
  have eq : (1-q i)*M.interaction Y C L q+
      q i*(2*M.cross Y (C i)+(M.interaction Y C L q+
        2*(∑ j ∈ L,q j*M.cross (C j) (C i)))) =
      M.interaction Y C L q+2*q i*H := by rw [hH]; ring
  rw [eq]
  exact (endpoint_bound _ H B D (q i) (qt i ii).1 (qt i ii).2 h0 h1).1

#print axioms weighted_reweight
end CaseA.Model

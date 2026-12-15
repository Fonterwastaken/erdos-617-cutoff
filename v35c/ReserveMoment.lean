module
public import New617.Weighted
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace CaseA.Model

/-- Exact change of the corrected moment bound on adjoining a reserve clique.
    No approximation of the rank term is made. -/
theorem reserve_algebra (I S C p k mu a rho T v c b : ℝ)
    (h : I + 2*S ≤ p+(1-a^2)-2*C-(k+1)+(mu-a)^2+
      rho*((T+1)^2-(k+1))-v-2*b*((mu-a)*(1-rho*(T+1))+rho*c)) :
    I ≤ p-k+mu^2+rho*(T^2-k)-v-2*b*(mu*(1-rho*T)+rho*c) -
      2*(C+S-rho*T+mu*a-b*(rho*mu+a*(1-rho*(T+1)))) := by
  calc
    I = I+2*S-2*S := by ring
    _ ≤ p+(1-a^2)-2*C-(k+1)+(mu-a)^2+rho*((T+1)^2-(k+1))-v-2*b*((mu-a)*(1-rho*(T+1))+rho*c)-2*S := sub_le_sub_right h (2*S)
    _ = _ := by ring

/-- A disjoint reserve clique gives a second, sometimes strictly stronger,
    moment bound. The availability and size of its weighted cross term
    are additional graph questions, not scalar assumptions to discard. -/
theorem weighted_reserve {V ι : Type*} (M : Model V) {r : ℕ}
    (base : M.Floors r) (Y X : Finset V) (k : ℕ) (d a : ℝ)
    (ord : M.mass Y = k+d) (massX : M.mass X = 1-a)
    (C : ι → Finset V) (L : Finset ι) (q : ι → ℝ)
    (b : ℝ) (choice : b = 0 ∨ b = 1)
    (lo : 1 ≤ k) (hi : k+1+L.card ≤ r)
    (clq : ∀ i ∈ L, M.G.IsClique (C i : Set V))
    (clqX : M.G.IsClique (X : Set V))
    (dis : Disjoint Y X)
    (out : ∀ i ∈ L, Disjoint (C i) Y)
    (outX : ∀ i ∈ L, Disjoint (C i) X)
    (sep : (L : Set ι).PairwiseDisjoint C)
    (qt : ∀ i ∈ L, q i ∈ Set.Icc (0:ℝ) 1)
    (mu T v c : ℝ)
    (hmu : mu = d-∑ i ∈ L, q i*(1-M.mass (C i)))
    (hT : T = (k:ℝ)+∑ i ∈ L, q i)
    (hv : v = ∑ i ∈ L, (q i)^2*((1-M.mass (C i))^2+M.ρ))
    (hc : c = ∑ i ∈ L, q i*(1-q i)*(1-M.mass (C i))) :
    M.interaction Y C L q ≤ M.phi Y-k+mu^2+M.ρ*(T^2-k)-v
      -2*b*(mu*(1-M.ρ*T)+M.ρ*c)
      -2*(M.cross Y X+(∑ i ∈ L, q i*M.cross (C i) X)-M.ρ*T+mu*a
        -b*(M.ρ*mu+a*(1-M.ρ*(T+1)))) := by
  have ord' : M.mass (Y ∪ X) = ((k+1:ℕ):ℝ)+(d-a) := by
    rw [M.mass_add dis,ord,massX,Nat.cast_add,Nat.cast_one]
    ring
  have out' (i : ι) (hi : i ∈ L) : Disjoint (C i) (Y ∪ X) :=
    disjoint_union_right.mpr ⟨out i hi,outX i hi⟩
  have hw := M.weighted_exact base (Y ∪ X) (k+1) (d-a) ord' C L q b choice
    (by omega) hi clq out' sep qt
  have phiX : M.phi X = 1-a^2 := by
    have w := M.clique_W clqX
    unfold phi
    unfold W at w
    rw [massX] at w ⊢
    nlinarith only [w]
  have sumEq : (∑ i ∈ L, q i*M.cross (C i) (Y ∪ X)) =
      (∑ i ∈ L, q i*M.cross (C i) Y)+(∑ i ∈ L, q i*M.cross (C i) X) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [M.cross_join _ dis,mul_add]
  have interEq : M.interaction (Y ∪ X) C L q =
      M.interaction Y C L q+2*(∑ i ∈ L, q i*M.cross (C i) X) := by
    unfold interaction
    rw [sumEq]
    ring
  have mu' : d-a-(∑ i ∈ L, q i*(1-M.mass (C i))) = mu-a := by rw [hmu]; ring
  have T' : (k:ℝ)+1+(∑ i ∈ L,q i) = T+1 := by rw [hT]; ring
  rw [interEq,M.union_phi dis,phiX,Nat.cast_add,Nat.cast_one,mu',T',← hv,← hc] at hw
  simp only [M.cross_sym X Y] at hw
  exact reserve_algebra _ _ _ _ _ _ _ _ _ _ _ _ hw

#print axioms reserve_algebra
#print axioms weighted_reserve
end CaseA.Model

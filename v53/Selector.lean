import Init
namespace V53
def sq (x : Rat) : Rat := x*x
def pairs (n : Rat) : Rat := n*(n-1)/2
def selector (b k : Nat) (c : Rat) : Bool :=
  let r : Rat := 998
  let a : Rat := b
  let z : Rat := k
  let delta := 1+c*r-a
  let cap := (a+1)*a+z*delta+pairs (a+1)
  let m := sq a+z*delta+pairs a
  let L := r-a-m-171
  let slope := 1-z*c
  decide (sq (c*r)≥(a-1)*(r-2)+1 ∧ 2*sq c*r≥a-1 ∧ 0≤delta ∧
    cap<r-1 ∧ 0<slope ∧ 0<L ∧ r-1+sq (a-1)<sq L ∧ 1<2*L*slope)
theorem goodColours998 (g : Nat) (h : 270186≤954*(g-1)) : 285≤g := by omega
theorem componentCount998 (g c F : Nat) (hg : 285≤g) (hg2 : g≤998) (hc : 1≤c)
    (h : 272180+c≤F+2*(998-g)) : 270755≤F := by omega
theorem count998 : (273:Nat)*997-1=272180 ∧ 271*997-1=270186 ∧ 998+273-2-315=954 := by decide +kernel
theorem asymmetric998 : (998:Rat)-85>0 ∧ ((998:Rat)-974)/13>0 ∧
    ((998:Rat)-85)*((998-974:Rat)/13)>998 ∧ sq ((998:Rat)-85)>998 ∧
    (998-974:Rat)/13+(998-85:Rat)/13>1 := by decide +kernel
#print axioms goodColours998
#print axioms componentCount998
#print axioms count998
#print axioms asymmetric998
-- Graph-theoretic counting lemma on explicit finite candidate lists.
-- With duplicate-free lists, crossCount is precisely the number of cross edges.
def degreeTo (adj : α → β → Bool) (x : α) : List β → Nat
  | [] => 0
  | y::ys => (if adj x y then 1 else 0) + degreeTo adj x ys
def crossCount (adj : α → β → Bool) (ys : List β) : List α → Nat
  | [] => 0
  | x::xs => degreeTo adj x ys + crossCount adj ys xs
theorem degreeFull (adj : α → β → Bool) (x : α) (ys : List β)
    (h : ∀ y, y ∈ ys → adj x y = true) :
    degreeTo adj x ys = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy : adj x y = true := h y (by simp)
    have ht : ∀ z, z ∈ ys → adj x z = true := by
      intro z hz
      exact h z (by simp [hz])
    simp [degreeTo, hy, ih ht, Nat.add_comm]
theorem crossFull (adj : α → β → Bool) (xs : List α) (ys : List β)
    (h : ∀ x, x ∈ xs → ∀ y, y ∈ ys → adj x y = true) :
    crossCount adj ys xs = xs.length * ys.length := by
  induction xs with
  | nil => simp [crossCount]
  | cons x xs ih =>
    have hx : ∀ y, y ∈ ys → adj x y = true := h x (by simp)
    have ht : ∀ z, z ∈ xs → ∀ y, y ∈ ys → adj z y = true := by
      intro z hz y hy
      exact h z (by simp [hz]) y hy
    simp [crossCount, degreeFull adj x ys hx, ih ht, Nat.succ_mul, Nat.add_comm]
theorem twoList (adj : α → β → Bool) (xs : List α) (ys : List β)
    (h : crossCount adj ys xs < xs.length * ys.length) :
    ∃ x, x ∈ xs ∧ ∃ y, y ∈ ys ∧ adj x y = false := by
  classical
  by_cases hx : ∃ x, x ∈ xs ∧ ∃ y, y ∈ ys ∧ adj x y = false
  · exact hx
  · have hh : ∀ x, x ∈ xs → ∀ y, y ∈ ys → adj x y = true := by
      intro x hx' y hy
      cases ha : adj x y with
      | false => exact False.elim (hx ⟨x,hx',y,hy,ha⟩)
      | true => rfl
    have he := crossFull adj xs ys hh
    omega
theorem extendTwo (adj : α → α → Bool) (xs ys T : List α)
    (h : crossCount adj ys xs < xs.length * ys.length)
    (hx : ∀ x, x ∈ xs → ∀ t, t ∈ T → adj x t = false)
    (hy : ∀ y, y ∈ ys → ∀ t, t ∈ T → adj y t = false) :
    ∃ x, x ∈ xs ∧ ∃ y, y ∈ ys ∧ adj x y = false ∧
      (∀ t, t ∈ T → adj x t = false ∧ adj y t = false) := by
  obtain ⟨x,hxm,y,hym,hxy⟩ := twoList adj xs ys h
  exact ⟨x,hxm,y,hym,hxy,fun t ht => ⟨hx x hxm t ht,hy y hym t ht⟩⟩
#print axioms degreeFull
#print axioms crossFull
#print axioms twoList
#print axioms extendTwo
theorem sat22_0 : selector 22 0 (144627107/998000000) = true := by decide +kernel
#print axioms sat22_0
theorem sat20_1 : selector 20 1 (137568165/998000000) = true := by decide +kernel
#print axioms sat20_1
theorem sat19_2 : selector 19 2 (133899216/998000000) = true := by decide +kernel
#print axioms sat19_2
theorem sat17_3 : selector 17 3 (126241832/998000000) = true := by decide +kernel
#print axioms sat17_3
theorem sat15_4 : selector 15 4 (118088950/998000000) = true := by decide +kernel
#print axioms sat15_4
theorem sat13_5 : selector 13 5 (109329777/998000000) = true := by decide +kernel
#print axioms sat13_5
theorem rankBridge (R S tail : Nat) (hs : 119*R < 400*S)
    (ht : 705*R < 1000*tail) (h : S+tail≤R) : False := by omega
theorem lightAt998 (b : Nat) (h : 1000*b≤47*997) : b≤46 := by omega
theorem foreignAnchor (r : Nat) (hr : 3≤r) :
    r*(r-1)+1 < (r-1)*(r+1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (r-1) r]
  omega
#print axioms rankBridge
#print axioms lightAt998
#print axioms foreignAnchor
end V53

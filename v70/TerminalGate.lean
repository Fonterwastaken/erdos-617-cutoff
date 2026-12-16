/- Integration bridge using FixGraph.Front.reduce, PrivateRows.maximize and
   the public 1760 source at commit 31bd462ca22b15e667c15d7122829d04672c424b.
   The cap argument follows LowNewColouring.enough, derived from Tilley's
   1900 proof (DOI 10.5281/zenodo.25251931), Apache-2.0.
   The terminal exclusion is an explicit hypothesis, not a proved theorem. -/
import Reduced
import Counting

open Classical FixGraph FixGraph.Front
noncomputable section
namespace V70

def layer (c : V → V → C) (sym : ∀ x y, c x y = c y x) (j : C) : Graph V where
  adj x y := x=y ∨ c x y=j
  refl _ := Or.inl rfl
  sym := by
    intro x y h
    exact h.elim (fun a => Or.inl a.symm) (fun a => Or.inr ((sym y x).trans a))

def Omission {V C : Type} [Space V] (c : V → V → C) (r : Nat) : Prop :=
  ∃ j W, size W = (r:Int)+1 ∧ ∀ x y, W x → W y → x ≠ y → c x y ≠ j

theorem cap_of_no_omission {V C : Type} [Space V]
    {c : V → V → C} (sym : ∀ x y, c x y = c y x) {r : Nat}
    (no : ¬Omission c r) (j : C) : cap (layer c sym j) (allV V) (r:Int) := by
  intro S _ sep
  have t : size (fun _ : V => False) = 0 := by simp [size,I,const]
  obtain ⟨W,⟨subW,szW⟩,big⟩ := maximize
     (fun W => (∀ x, W x → S x) ∧ size W ≤ (r:Int)+1) size ((r:Int)+1)
     (fun _ h => h.2) ⟨fun _ => False,by simp,by omega⟩
  have q : size W ≠ (r:Int)+1 := fun e =>
    no ⟨j,W,e,fun x y a b ne h => ne (sep x y (subW x a) (subW y b) (Or.inr h))⟩
  have back (x : V) (p : S x) : W x := by
    apply Classical.byContradiction
    intro u
    have z := addPoint W x u
    have m := big (fun y => W y ∨ y=x)
      ⟨fun y hy => hy.elim (subW y) (fun a => a.symm ▸ p),by omega⟩
    omega
  have := sizeMono back
  omega

/-- Precisely the graph statement sufficient for a global cutoff. It includes
    full private rows and does not assume any orientation or rank schedule. -/
def FrameExclusion (r : Nat) : Prop :=
  ∀ (G : Graph (Fin (r^2+1))) (P : Fin (r^2+1) → Prop),
    Frame G P (r:Int) → cap G (allV (Fin (r^2+1))) (r:Int) → False

/-- The existing public reduction applies at all r >= 4, not just 1760. -/
theorem reduction (r : Nat) (hr : 4≤r)
    (c : Fin (r^2+1) → Fin (r^2+1) → Fin r)
    (sym : ∀ x y, c x y = c y x) (no : ¬Omission c r) :
    ∃ j P, Frame (layer c sym j) P (r:Int) ∧
      cap (layer c sym j) (allV (Fin (r^2+1))) (r:Int) := by
  have p : Paint (complete (Fin (r^2+1))) (layer c sym) := by
    constructor
    · intro x y h
      exact ⟨fun _ => h,fun _ => ⟨c x y,Or.inr rfl⟩⟩
    · intro i j x y h l m
      exact (l.resolve_left h).symm.trans (m.resolve_left h)
  have caps := cap_of_no_omission sym no
  have n : num (Fin (r^2+1)) = (r:Int)*r+1 := by rw [finNum]; simp [Nat.pow_succ]
  obtain ⟨j,P,h⟩ := reduce p (by omega) n (finNum r) caps
  exact ⟨j,P,h,caps j⟩

private theorem countedList {V : Type} (P : V → Prop) (xs : List V) :
    ((xs.filter (fun v => decide (P v))).length : Int) = acc (fun v => I (P v)) xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    by_cases h : P v
    · rw [acc,pos h]
      simp [h,ih,Int.add_comm]
    · rw [acc,neg h]
      simp [h,ih]

/-- End-to-end implication. No claim is made that FrameExclusion r holds. -/
theorem uniform_of_exclusion (r : Nat) (hr : 4≤r) (terminal : FrameExclusion r)
    (c : Fin (r^2+1) → Fin (r^2+1) → Fin r)
    (sym : ∀ x y, x≠y → c x y = c y x) :
    ∃ j : Fin r, ∃ vs : List (Fin (r^2+1)),
      vs.Nodup ∧ vs.length=r+1 ∧
      ∀ x∈vs, ∀ y∈vs, x≠y → c x y≠j := by
  have sy : ∀ x y, c x y=c y x := by
    intro x y
    by_cases h : x=y
    · rw [h]
    · exact sym x y h
  have yes : Omission c r := by
    apply Classical.byContradiction
    intro no
    obtain ⟨j,P,h,hcap⟩ := reduction r hr c sy no
    exact terminal (layer c sy j) P h hcap
  obtain ⟨j,W,count,absent⟩ := yes
  let vs := (Space.points (V := Fin (r^2+1))).filter (fun v => decide (W v))
  have mem : ∀ v, v∈vs ↔ W v := fun v => by simp [vs,Space.complete v]
  have len : (vs.length:Int)=size W := countedList W Space.points
  exact ⟨j,vs,Space.unique.filter _,by omega,
    fun x hx y hy ne => absent x y ((mem x).mp hx) ((mem y).mp hy) ne⟩

/-- The finite-band gate, if the existing tail proof is independently available. -/
theorem band_gate (P : Nat → Prop)
    (band : ∀ r, 998≤r → r<1760 → P r)
    (tail : ∀ r, 1760≤r → P r) :
    ∀ r, 998≤r → P r := by
  intro r hr
  by_cases h : 1760≤r
  · exact tail r h
  · exact band r hr (by omega)

/-- Exact increasing-pair palette formulation, matching the public
    Check101a.property statement (adapted from LowTry1760Match). -/
abbrev Vert (r : Nat) := Fin (r^2+1)
abbrev Edge (r : Nat) := {p : Vert r × Vert r // p.1 < p.2}

def property (r : Nat) : Prop :=
  ∀ color : Edge r → Fin r, ∃ S : List (Vert r),
    S.Nodup ∧ S.length = r+1 ∧
      ((List.finRange r).filter fun j =>
        decide (∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, color ⟨(x,y),h⟩ = j)).length ≤ r-1

theorem property_of_exclusion (r : Nat) (hr : 4≤r)
    (terminal : FrameExclusion r) : property r := by
  intro color
  let c (x y : Vert r) : Fin r :=
    if h : x < y then color ⟨(x,y),h⟩
    else if h' : y < x then color ⟨(y,x),h'⟩ else ⟨0, by omega⟩
  have eq (x y : Vert r) (ne : x ≠ y) : c x y = c y x := by
    have n : x.val ≠ y.val := fun hh => ne (Fin.ext hh)
    by_cases h : x < y
    · have hval : x.val < y.val := h
      have no : ¬ y < x := fun hrev => (Nat.not_lt_of_ge (Nat.le_of_lt hval)) hrev
      simp only [c, dif_pos h, dif_neg no]
    have nv : ¬ x.val < y.val := h
    have h' : y < x := (show y.val < x.val by omega)
    simp only [c, dif_neg h, dif_pos h']
  obtain ⟨j,S,nodup,sz,miss⟩ := uniform_of_exclusion r hr terminal c eq
  refine ⟨S,nodup,sz,?_⟩
  let present (k : Fin r) := decide (∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, color ⟨(x,y),h⟩ = k)
  have drop : ((List.finRange r).filter present).length < (List.finRange r).length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨j, List.mem_finRange j, ?_⟩
    intro hj
    obtain ⟨x,hx,y,hy,h,hit⟩ := of_decide_eq_true hj
    have bad := miss x hx y hy (by omega)
    rw [show c x y = color ⟨(x,y),h⟩ from dif_pos h] at bad
    exact bad hit
  rw [List.length_finRange] at drop
  change ((List.finRange r).filter present).length ≤ r-1
  omega

/-- This is deliberately a conditional result, not a proof of 998. -/
theorem cutoff998_of_exclusion (terminal : ∀ r, 998≤r → FrameExclusion r) :
    ∀ r, 998≤r → property r := by
  intro r hr
  exact property_of_exclusion r (by omega) (terminal r hr)

set_option pp.fullNames true
#print axioms cap_of_no_omission
#print axioms reduction
#print axioms uniform_of_exclusion
#print axioms band_gate
#print axioms property_of_exclusion
#print axioms cutoff998_of_exclusion
end V70

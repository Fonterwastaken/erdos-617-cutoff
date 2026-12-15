/- Candidate integration only. Not compiled. The new pair statement is an explicit
   hypothesis, not a sorry or an axiom. Based on Sneiderman's public Bound.lean
   at ae193aeb7acba177219a70394197460b6ce2701d. -/
module
public import Cutoff298.EdgeMap
public import New617.Pair
public import New617.Refined
public import New617.Selector
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
namespace Candidate9300

/-- The outstanding formal input. Its mathematical argument is in v33b/PROOF_V33B.md. -/
def PairInput {V : Type*} [Fintype V] (r : ℕ) : Prop :=
  ∀ (M : CaseA.Model V) (P : Finset V), Fintype.card V = r^2+1 →
    M.ρ*r=1 → M.Floors r → Pivots M.G P r →
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ (2288:ℝ)/10000 <
      (1-M.mass (singles M.G P i)) + (1-M.mass (singles M.G P j))

/-- Conditional theorem for isolating the downstream kernel replay. -/
theorem missing_of_pair {V : Type*} [Fintype V] {r : ℕ} (hr : 9300 ≤ r)
    (hn : Fintype.card V = r^2+1)
    (c : {e : Sym2 V // ¬ e.IsDiag} → Fin r) (credit : PairInput (V:=V) r) :
    ∃ (S : Finset V) (j : Fin r), S.card = r+1 ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ h : x ≠ y,
      c ⟨s(x,y),fun a => h (Sym2.mk_isDiag_iff.mp a)⟩ ≠ j := by
  change Witness c
  by_contra no
  obtain ⟨j,P,p⟩ := getPivots c (by omega) hn no
  have low : (9300:ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0:ℝ) < r := by linarith
  let M : CaseA.Model V := {
    G := targetGraph c j
    ρ := 1/r
    pos := by positivity
    small := one_div_le_one_div_of_le (by norm_num) (by linarith)
    cost := fun _ _ => 0
    sym := fun _ _ => rfl
    nn := fun _ _ => le_rfl
    diag := fun _ => rfl
  }
  have rate : M.ρ*r=1 := one_div_mul_cancel rp.ne'
  have floor := M.floors c j (by omega) no rfl rate
  obtain ⟨nn,total,_⟩ := M.deficits p hn rate
  have pair := credit M P hn rate floor p
  obtain ⟨u,T,seed⟩ := CaseA.seed_exists P (fun i => 1-M.mass (singles M.G P i))
    (by rw [p.size]; exact hr) nn (CaseA.spent_two (by linarith only [total,M.pos]) pair)
  obtain ⟨_,⟨F⟩⟩ := M.frame hr hn rate floor p seed
  obtain ⟨st⟩ := F.state
  exact st.impossible

#print axioms missing_of_pair
end Candidate9300

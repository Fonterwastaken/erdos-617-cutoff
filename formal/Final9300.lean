module
public import Candidate9300
public import Credit2288Graph
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
namespace Final9300

/-- Uniform cutoff 9300, without any additional graph-credit hypothesis. -/
theorem missing {V : Type*} [Fintype V] {r : ℕ} (hr : 9300 ≤ r)
    (hn : Fintype.card V = r^2+1)
    (c : {e : Sym2 V // ¬ e.IsDiag} → Fin r) :
    ∃ (S : Finset V) (j : Fin r), S.card = r+1 ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ h : x ≠ y,
      c ⟨s(x,y),fun a => h (Sym2.mk_isDiag_iff.mp a)⟩ ≠ j := by
  apply Candidate9300.missing_of_pair hr hn c
  intro M P hcard rate floor piv
  obtain ⟨i,hi,j,hj,ne,h⟩ := Credit2288.deficit_weighted M (by omega) hcard rate floor piv
  refine ⟨i,hi,j,hj,ne,?_⟩
  have eq : Credit2288.g = (2288:ℝ)/10000 := by norm_num [Credit2288.g]
  exact eq ▸ h

#print axioms missing
end Final9300

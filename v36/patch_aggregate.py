from pathlib import Path
import sys
root=Path(sys.argv[1])
s=(root/"New617/Multi.lean").read_text()
start=s.index("variable {V ι : Type*} (M : Model V)")
end=s.index("/-- A degree-four polynomial",start)
body=s[start:end].replace("Cubic q C z τ c t t₃ e l a b","Weight q C z τ c t t₃ e l g").replace("f a b","f g").replace("g a b","g")
header="""module
public import New617.Charge
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Refinement.Flexible
set_option maxHeartbeats 2400000
variable {q C z τ c t t₃ e l : ℝ} {g : ℝ → ℝ}
def f (g : ℝ → ℝ) (u : ℝ) := g u*u
structure Weight (q C z τ c t t₃ e l : ℝ) (g : ℝ → ℝ) : Prop where
  qp : 0 < q
  tn : 0 ≤ t
  t₃n : 0 ≤ t₃
  zp : 0 < z
  top : τ ≤ 1
  size : C ≤ τ*(C+z)
  gap : c ≤ 1-z^2/q^2
  th : 1 ≤ (4*t+3*t₃)
  ln : 0 ≤ l
  gnn : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ g u
  scalar : ∀ {u v r : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ r → r ≤ 1 →
    let A := f g u + f g v
    let B := z/q*g u + z/q*g v
    B ≤ e+l*(u*v) ∧ B+τ*A ≤ e+(3*t+2*t₃)+l*(u*v) ∧
    (c ≤ r+u+v → 1+τ*(r*A) ≤ A+(4*t+3*t₃)*r+l*(u*v))
"""
(root/"FlexibleAggregate.lean").write_text(header+body+"\n#print axioms aggregate\nend CaseA.Model.Refinement.Flexible\n")
print("Generated candidate graph aggregation for arbitrary nonnegative g.")

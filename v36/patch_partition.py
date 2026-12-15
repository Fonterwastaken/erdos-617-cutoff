from pathlib import Path
import sys
root=Path(sys.argv[1])/"Cutoff298"
def get(n,start,end):
    s=(root/(n+".lean")).read_text()
    i=s.index(start)
    return s[i:s.index(end,i) if end else s.index("\nend\nend CaseA.Model",i)]
header="""module
public import Cutoff298.CaseAReinsert
@[expose] public section
open Davis617
open Finset
open scoped Classical
noncomputable section
namespace CaseA.Model
variable {V : Type*} {M : Model V} {U S : Finset V} {x : V} {h : V → ℝ} {k : ℝ}
"""
s=get("CaseAPartition","lemma pot_le","")
s=s.replace("pot_le","pot_le042").replace("big_step","big_step042").replace("absorb","absorb042").replace("progress","progress042")
for a,b in [("3.80","3.81"),("0.076","0.084"),("0.916","0.907"),("0.724","0.71"),("0.084)]","0.093)]"),("1.80","1.81"),("19/225","84/905")]:
    s=s.replace(a,b)
# The low-s proof originally completed the square at 1-threshold=0.084.
# Replace only that square, not the new delta constant.
assert "sq_nonneg (s-0.093)" in s and "sq_nonneg (1-s-84/905)" in s
p=get("CaseAParts","lemma charge_skip","")
for a,b in [("charge_skip","charge_skip042"),("partial_partition","partial_partition042"),("pot_le","pot_le042"),("progress bound","progress042 bound"),("3.80","3.81"),("0.076","0.084"),("0.916","0.907"),("1.48","1.455")]:p=p.replace(a,b)
r=get("CaseAReinsert","lemma Packing.light","")
for a,b in [("Packing.light","Packing.light042"),("p.light","p.light042"),("block_insert","block_insert042"),("theorem complete","theorem complete042"),(":= complete p"," := complete042 p"),("theorem penalized","theorem penalized042"),("partial_partition","partial_partition042"),("3.80","3.81"),("0.076","0.084"),("0.12","0.002"),("1.012","1.0002"),("2.024","2.0004"),("1.48","1.455")]:r=r.replace(a,b)
# Check complete call explicitly (replacement pattern may differ).
r=r.replace(":= complete p hk sz",":= complete042 p hk sz")
r=r.replace(":= complete p hk",":= complete042 p hk")
assert "complete042 p hk sz" in r
# Reinsert theorem needs the natural-valued k variable, as in its source.
out=header+s+"\nvariable {P : Finset (Finset V)} {D : Finset V}\n"+p+"\nsection\nvariable {k : ℕ}\n"+r+"\nend\n#print axioms penalized042\nend CaseA.Model\n"
(root.parent/"Partition042.lean").write_text(out)
print("Generated candidate partition extension to delta<=.084, small excess .002.")

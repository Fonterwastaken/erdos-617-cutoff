"""Generate independent Lean diagnostic without changing source predicates."""
from pathlib import Path
import re
lines=["import PlanFee","open Private617.Rank","set_option maxRecDepth 60000","set_option maxHeartbeats 0","namespace Probe999"]
count=0
for f in sorted(Path(".").glob("RankCells*.lean")):
    s=f.read_text()
    for i,b,p,fee in re.findall(r"(?m)^def b(\d+) : Box := (.*)\ndef p\1 : Plan := (.*)\ndef f\1 : Table Payment := (.*)$",s):
        lines.extend([f"def b{i} : Box := {b}",f"def p{i} : Plan := {p}",f"def f{i} : Table Payment := {fee}",
            f"def n{i} : Box := {{ b{i} with E := (1003/1000000), ε := (1005/1000000) }}",
            f'#eval ("CELL", {i}, decide (completeCheck b{i} p{i} f{i}), decide (completeCheck n{i} p{i} f{i}))'])
        count+=1
assert count==326,count
lines.append("end Probe999")
Path("RankProbe.lean").write_text("\n".join(lines)+"\n")
print("Generated 326 baseline/target rank checks; old plan/fee, new E and epsilon.")

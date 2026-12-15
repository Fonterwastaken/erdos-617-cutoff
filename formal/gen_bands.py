"""Emit Lean proof terms for all 65 exact V33B bands."""
from pathlib import Path
from fractions import Fraction as F
import json,sys
data=json.loads(Path(sys.argv[1]).read_text())
assert data["R"]==3800 and F(data["g"])==F(143,625)
def lit(x):
    x=F(x)
    return str(x.numerator) if x.denominator==1 else f"({x.numerator}/{x.denominator})"
e=F(1,3800);g=F(143,625)
out=["module\npublic import Credit2288Scalar\n@[expose] public section\nnoncomputable section\nnamespace Credit2288\nset_option maxHeartbeats 2000000"]
prev=F(0);bs=[]
for i,(l,u,*p) in enumerate(data["rows"],1):
    l,u=F(l),F(u);assert prev==l<u<=g;prev=u
    w,v,A,B,W,V,q0,q1=[F(z,data["scale"]) for z in p]
    h=min(u,g-l);t=(v+B/2)/(1-e);x=max(F(0),(l-t)/(1-t))
    vals=dict(l=l,u=u,h=h,w=w,v=v,A=A,B=B,W=W,V=V,q0=q0,q1=q1,x=x)
    out.append(f"def band{i} : Band where\n"+"\n".join(f"  {n} := {lit(z)}" for n,z in vals.items()))
    for name in "lnn lu ug hn hu wp vp Ap Bp Wp Vp q0p q1p assignCross assignLight markCross markLight cap0 cap1 capDer0 capDer1 q0lt q1lt lightCost0 heavyCost1 lightCost1 der0 room0 der1 room1 forcedDen xnn xA forced lightFinal heavyFinal".split():
        out.append(f"  {name} := by norm_num [e,g,min_def]")
    bs.append((i,l,u))
assert len(bs)==65 and prev==g
out.append("theorem select (m : ℝ) (mn : 0 ≤ m) (mg : m ≤ g) : ∃ b : Band, b.l ≤ m ∧ m ≤ b.u := by")
for i,l,u in bs[:-1]:
    out.append(f"  by_cases h{i} : m ≤ {lit(u)}")
    out.append(f"  · refine ⟨band{i}, ?_, h{i}⟩\n    change {lit(l)} ≤ m")
    out.append("    exact mn" if i==1 else f"    exact (lt_of_not_ge h{i-1}).le")
i,l,u=bs[-1]
out.append(f"  refine ⟨band{i}, ?_, ?_⟩\n  · change {lit(l)} ≤ m\n    exact (lt_of_not_ge h{i-1}).le\n  · change m ≤ {lit(u)}\n    exact mg")
out.append("#print axioms select\nend Credit2288\n")
Path(sys.argv[2]).write_text("\n".join(out))

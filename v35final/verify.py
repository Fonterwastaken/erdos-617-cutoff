from fractions import Fraction as F
from pathlib import Path
import json
p=json.loads(Path(__file__).resolve().parents[1].joinpath("v35a/plan_3800.json").read_text())
R=p["R"];A=F(p["A"]);cap=F(".038");e=F(1,R)
rows=[]
for row in p["rows"]:
    k=row["k"]
    x=F(row["params"][7]); m=F(row["params"][0]);paid=F(row["paid"])
    # The unmodified auxiliary moment contains e*(T^2-N); for each singleton N=k.
    # This is its absolute lower bound even after eliminating the positive square and setting T=k.
    floor=e*k*(k-1)/(2*F(".84"))
    rows.append({"k":k,"residual_cap":str(min(x,A+e)),"raw_floor":str(floor),
                 "raw_floor_decimal":float(floor),"within_old_cap":floor<=cap,
                 "payment_after":str(paid+m)})
assert all(F(row["residual_cap"])==A+e for row in rows)
assert [row["k"] for row in rows if row["within_old_cap"]]==[13,14,15,16]
assert F(rows[3]["payment_after"])<1
# Local affine tightness for arbitrary fractional weights and full rank count,
# not a graph with r^2+1 vertices and not a counterexample to the conjecture.
r=3803;rho=F(1,r)
for k in range(13,21):
    q=[F(1,7),F(2,9),F(3,5),F(1,2),F(7,8)]
    Q=sum(q);Q2=sum(x*x for x in q)
    beta=-rho*k*(k-1)
    I=2*rho*k*Q+rho*(Q*Q-Q2)
    B=beta+rho*((k+Q)**2-k)-rho*Q2
    assert I==B
    assert B-F(43,100)*rho*((k+Q)**2-k)<I
    # every other row can have weight zero, so k+|L|=r.
    # D0=H-rho*T0=0 for every row in the b=0 tangent, even fractional.
    for t in q:
        T0=k+Q-t;H=rho*T0
        assert max(2*(1-t)*(H-rho*T0),-2*t*(H-rho*T0))==0
print("PASS: exact 8 affine fractional-weight obstructions; 8 rank-only floors")
print(json.dumps(rows,indent=2))
Path("v35_terminal_receipt.json").write_text(json.dumps({"status":"NECESSARY_OBSTRUCTION_ONLY","rows":rows},indent=2)+"\n")

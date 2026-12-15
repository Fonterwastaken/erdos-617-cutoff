from pathlib import Path
from fractions import Fraction as F
import sys,zipfile,csv,io,re,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v40"))
import repair as old
S=10**12;B=10**9
sq=old.sq
def pad(a,e,z):
    l=old.ceil(e*S);h=int((1-z)*S/2)
    target=a*F(1000024,1000000)
    def good(k):
        p=F(k,S)
        return (2*p-e)*(1-z-p)>target
    if not good(h): raise ValueError("pad impossible")
    while h-l>1:
        k=(l+h)//2
        if good(k): h=k
        else:l=k
    return F(h,S)
def fixpads(r,R,small):
    e=F(1,R)
    minimum=e+F(old.sqrtgrid((r.a-e)**2+e*e,B)+1,B)
    # w and other base parameters must lie on the 1e-9 grid.
    minimum=F(old.ceil(minimum*B),B)
    r.w=minimum if small else max(r.w,minimum)
    r.p0=pad(r.a,e,r.w);r.p=pad(r.a,e,r.V)
    lo=old.lower(r,e)
    r.p1=pad(r.a,e,lo);r.p2=pad(r.a,e,2*lo)
    return r
def roots(r,R,tail,u,offset,budget,tangent):
    e=F(1,R);K=F(r.n+offset);L=r.mult
    P=1/(1-r.w-r.p0)
    firstA=min(tail,budget-u+r.x)
    firstEta=min(firstA*(P-1),(budget-u)*(1-1/P))
    zero=old.load(r,e,0,r.p0)
    def err(t,d):
        z=t*zero.c*(budget+d-u)
        return (sq(max(0,r.a*z-d)) if tangent else max(sq(d),sq(d-r.a*z)))+e*(sq(K+z)-K)
    initial=max(err(2,d) for d in [r.x,-firstEta,0])
    firstBeta=max(err(L,d) for d in [r.x,-firstEta,0])/(L-1)
    w0,U0=old.star(False,0,0,0,0,e,firstEta,initial,firstBeta,L)
    x1=min(r.x,U0/(1-e))
    A=min(tail,budget-u+x1);eta=min(A*(P-1),(budget-u)*(1-1/P))
    Q0=min(zero.c*(budget+x1-u),zero.base*(budget+x1-u)+max(0,zero.perA-zero.base)*A)
    width=min(r.a*Q0,zero.cap*A)
    def refineJ(t):
        land=t*width
        tight=(sq(eta+land) if tangent else max(sq(x1),sq(eta+land)))+e*(sq(K+t*Q0)-K)
        return min(tight,max(err(t,d) for d in [x1,-eta,0]))
    beta=refineJ(L)/(L-1)
    w1,U1=old.star(True,x1,K,L*Q0,L*width,e,eta,refineJ(2),beta,L)
    return w0,w1,min(U0,U1)
def patch(s,tangent,budget):
    a="def sparse (a e z p : Rat) : Bool := decide (a < 2*(p-e)*(1-z-p))"
    b="def sparse (a e z p : Rat) : Bool := decide (e/2 ≤ p ∧ 2*p ≤ 1-z ∧ a < (2*p-e)*(1-z-p))"
    assert s.count(a)==1;s=s.replace(a,b)
    a="sq r.a + e < sq r.w"
    b="e < r.a ∧ r.a < r.w ∧ sq (r.a-e) + sq e < sq (r.w-e)"
    assert s.count(a)==1;s=s.replace(a,b)
    if tangent:
        assert s.count("max (sq d) (sq (d-a*z))")==1
        s=s.replace("max (sq d) (sq (d-a*z))","sq (max 0 (a*z-d))")
        assert s.count("max (sq x1) (sq (eta+land))")==1
        s=s.replace("max (sq x1) (sq (eta+land))","sq (eta+land)")
        a="capOk r e 1 r.p1 && capOk r e 2 r.p2 && pivot.1"
        b="decide (0 ≤ u ∧ u ≤ 1 ∧ e*(K+L*(load r e 0 r.p0).c*(2-u)) ≤ 1/2) && "+a
        assert s.count(a)==1;s=s.replace(a,b)
    if budget!=1:
        # Only the global arrival accounting expressions, not per-clique mass.
        for a,b in [("1+d-u","(3/5:Rat)+d-u"),("1-u+r.x","(3/5:Rat)-u+r.x"),("1-u+x1","(3/5:Rat)-u+x1"),("1+x1-u","(3/5:Rat)+x1-u"),("1+x-u","(3/5:Rat)+x-u"),("1-u+x","(3/5:Rat)-u+x"),("(1-u)","((3/5:Rat)-u)")]:
            s=s.replace(a,b)
        assert "1+d-u" not in s
    return s
def main():
    z=zipfile.ZipFile(sys.argv[1]);out=Path(sys.argv[2]);root="Tilley-Erdos617-1900-Lean/"
    rows=list(csv.DictReader(io.StringIO(z.read(root+"tables/rows.tsv").decode()),delimiter="\t"))
    plan=z.read(root+"proof/Plan.lean").decode()
    inputs={int(i):F(s.strip()) for i,s in re.findall(r"def input(\d+) : Rat := \(([-\d/]+) : Rat\)",plan)}
    source=z.read(root+"proof/Arithmetic.lean").decode()
    variants=[("shift_pad",False,F(1)),("tangent",True,F(1)),("budget060",True,F(3,5))]
    for mode,tangent,budget in variants:
        dr=out/mode;dr.mkdir(exist_ok=True,parents=True)
        dr.joinpath("Arithmetic.lean").write_text(patch(source,tangent,budget))
        lines=["import Arithmetic","open Private617","set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
        report=[]
        for i,raw in enumerate(rows):
            off=int(raw["offset"]);u=F(raw["prior_mass"]);tail=min(inputs[int(raw["block"])],budget)
            if u>=budget:continue
            for small in (False,True):
                try:
                    r=fixpads(old.fromrow(raw),999,small);w0,w1,U=roots(r,999,tail,u,off,budget,tangent)
                    s=old.term(r,w0,w1);name=f"p{i}_{int(small)}"
                    lines.extend([f"def {name} : Row := {s}",
                        f'#eval ("ROW", {i}, {int(small)}, rowOK {name} 999 3 {old.lit(tail)}, fixed {name} 999 {off} {old.lit(tail)} {old.lit(u)})'])
                    report.append({"row":i,"block":int(raw["block"]),"small_w":small,"U":float(U)})
                except Exception as exc:
                    report.append({"row":i,"small_w":small,"error":str(exc)})
        dr.joinpath("Probe.lean").write_text("\n".join(lines)+"\n")
        dr.joinpath("candidate.json").write_text(json.dumps(report,indent=2))
        print("GENERATED",mode,len(report),sum("error" in x for x in report))
if __name__=="__main__":main()

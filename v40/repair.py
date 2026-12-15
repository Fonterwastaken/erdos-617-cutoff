"""Recompute exact pad and root witnesses for Tilley's row predicates.
Original source: Robert F. Tilley Jr., DOI 10.5281/zenodo.25251931.
This is a numerical diagnostic, not a proof of the global cutoff.
"""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
from types import SimpleNamespace as NS
import csv, io, re, sys, json, zipfile
S=10**12
B=10**9
def sq(x): return x*x
def ceil(x): return -((-x.numerator)//x.denominator)
def sqrtgrid(x,scale=S,up=True):
    assert x>=0,x
    y=x*scale*scale
    n=isqrt(y.numerator//y.denominator)
    return n+int(up and F(n*n,scale*scale)<x)
def pad(a,e,z):
    # Find the smallest safe pad, with a tiny positive slack.
    l=ceil(e*S);h=int((1-z+e)*S/2)
    target=a*F(1000024,1000000)
    def good(k):
        p=F(k,S)
        return 2*(p-e)*(1-z-p)>target
    if not good(h): raise ValueError("pad impossible")
    while h-l>1:
        k=(l+h)//2
        if good(k): h=k
        else:l=k
    return F(h,S)
def lower(r,e):
    P=1/(1-r.w-r.p0);off=r.a*(P-1)
    discount=min(1-e-r.V-r.a*P-r.Q,r.w/(P-1))
    saved=discount*max(0,off-e)
    limit=(r.Q*(r.Q/2+e)+sq(r.a)/2-saved)/(r.Q-2*r.a)
    return r.l if discount<0 else min(r.l,max(r.w,max(r.Q/2+off+2*e,limit)+F(11,10**6)))
def load(r,e,j,p):
    v=j*r.l;lo=lower(r,e);vs=j*lo
    tau=1-j*r.a/r.Q*((r.V-2*lo)/(r.V-lo) if j==1 else 1)
    b=1-(r.m+e)/2
    price=(vs+p)/(1-vs-p)+1-1/(1-r.w-r.p0) if v>0 else 0
    far=lambda z:max(0,1-price*(b-z))/(z-v)
    direct=r.m*far(r.V);endpt=b-r.a/r.m
    high=max(r.a*far(r.V)/(b-r.V),r.m*far(endpt)) if r.V<endpt else direct
    slope=(r.p-p)/(r.V-vs);per=lambda z,h:(z+h)/(z*(1-z-h))
    coeff=(1+slope)/(1-vs-p);short=coeff/(tau*(1-r.V-r.p))
    knot=min(r.V,vs+(r.l-lo)*r.Q/r.a)
    tiny=(r.a*max(per(r.w,r.p0),per(r.V,r.p)) if j==0 else
        r.a*coeff*max(1/(tau*(1-knot-r.p)),(r.V-vs)/((r.V-v)*(1-r.V-r.p))) if j==2 and knot<r.V else r.a*short)
    unit=1+max(r.p0/r.w,r.p/r.V) if v==0 else (1+slope)/(tau*(1-r.w-r.p0)*(1-vs-p))
    base=1/(b-v);X=1-r.V-r.p
    branch=b-r.V<X and r.V<endpt
    large=max(r.m*far(endpt),r.a*max(0,1/X-price)/(r.V-v)) if branch else high
    other=max(far(endpt)/(1+r.a/r.m),max(0,1-price*X)/(1+X)/(r.V-v)) if branch else far(r.V)/(1+b-r.V)
    return NS(c=max(unit,base,other),cap=max(tiny,large,r.m/(b-v)),off=0 if v==0 else (vs+p)/(1-vs-p),base=base,perA=max(tiny/r.a if j==0 else short,(far(r.V)-base)/(b-r.V)))
def better(w,k,pa,m,cap,peak,z,z4):
    if not(0<m and pa<cap):return w
    g2=min(peak,2*m);t2=2-2*g2+sq(g2)/(2*m)
    C1=1-5*m/4+sq(max(0,3*m/2-peak))/(2*m)
    limit=max(pa,min(cap,t2-C1));c2=sq(pa)/limit
    c=1-3*m/8+sq(max(0,m-peak))/(3*m)
    h3=F(3,2)-9*m/16+sq(max(0,5*m/4-peak))/(3*m)
    y=sq(z)/max(z,h3-c);h=pa+m/2;j=t2-2*pa
    rest=[(c2+m/2,t2-limit-c2),(y+m/4,c-y),(z+m/4,max(c-z,h3-2*z)),(z4+m/6,1-z4-7*m/36),(0,0)]
    for v in rest:
        if h>v[0] and j>v[1]:
            u=(h-v[0])/(j-v[1])
            high=max([h-u*j]+[a-u*b for a,b in rest])
            w=min(w,u+k*high)
    return w
def star(cl,x,K,count,width,e,eta,J,beta,L):
    if J>=F(3,10) or L<=2:return [0]*50,J/2
    FF=(L-1)*beta
    low=sqrtgrid(1-J,up=False);k=2/(1+F(low,S))
    high=sqrtgrid(e*(1+beta/(2*(1-e)))+sq(k*J+eta)/4+beta/2)
    cost=k*(F(high,S)+k*J/2)
    first=min(J/2,max(beta/2,cost*J+(1-2*cost)*max(0,FF-J)/(2*(L-2)))) if cost<F(1,2) else J/2
    bound=min(J,beta)/2;hs=[];ts=[];qs=[];costs=[]
    d=lambda z:min(J-2*z,FF-2*(L-1)*z)
    for i in range(16):
        a,b=bound*i/16,bound*(i+1)/16
        peak=k*d(a)+eta+b/(1-e);cap=1+b/(1-e)
        n=count/L;D=width/L
        inc=lambda q:min(b,peak*D+sq(D)/2+e*(q*n+sq(n)/2))
        p=e+sq(peak)/4+inc(2) if cl else e*cap+sq(peak)/4+b
        h=sqrtgrid(p);tri=sqrtgrid(sq(peak)/12+3*e/4+inc(3)/4) if cl else 0
        quad=sqrtgrid(sq(peak)/24+2*e/3+inc(4)/9) if cl else 0
        hs.append(h);ts.append(tri);qs.append(quad)
        H=F(h,S);w0=k*(H+k*d(a)/2)
        w=better(w0,k,H,k*d(a),cap,peak,F(tri,S),F(quad,S)) if cl else w0
        knot=min(b,max(a,(FF-J)/(2*(L-2))))
        v=max(z+w*d(z) for z in [a,knot,b])
        if cl:
            t=min(1,count/K)
            if t<=0:raise ValueError("no load")
            fee=(max(sq(t*x),sq(t*eta+width))+e*(sq(t*K+count)-sq(t)*K))/(2*t*(L-1))
            spread=L*w/(L-1)
            v=min(v,fee+spread*d(a))
            for rate,mass in [(F(1,2),J),(1/(2*(L-1)),FF)]:
                if rate>w:v=min(v,(spread*rate*mass+(rate-w)*fee)/(rate-w+spread))
        costs.append(v)
    return [low,high]+hs+ts+qs,min(first,max(costs))
def roots(r,R,tail,u,offset):
    e=F(1,R);K=F(r.n+offset);L=r.mult
    P=1/(1-r.w-r.p0)
    firstA=min(tail,1-u+r.x)
    firstEta=min(firstA*(P-1),(1-u)*(1-1/P))
    zero=load(r,e,0,r.p0)
    def err(t,d):
        z=t*zero.c*(1+d-u)
        return max(sq(d),sq(d-r.a*z))+e*(sq(K+z)-K)
    initial=max(err(2,d) for d in [r.x,-firstEta,0])
    firstBeta=max(err(L,d) for d in [r.x,-firstEta,0])/(L-1)
    w0,U0=star(False,0,0,0,0,e,firstEta,initial,firstBeta,L)
    x1=min(r.x,U0/(1-e))
    A=min(tail,1-u+x1);eta=min(A*(P-1),(1-u)*(1-1/P))
    Q0=min(zero.c*(1+x1-u),zero.base*(1+x1-u)+max(0,zero.perA-zero.base)*A)
    width=min(r.a*Q0,zero.cap*A)
    def refineJ(t):
        land=t*width
        tight=max(sq(x1),sq(eta+land))+e*(sq(K+t*Q0)-K)
        return min(tight,max(err(t,d) for d in [x1,-eta,0]))
    beta=refineJ(L)/(L-1)
    w1,U1=star(True,x1,K,L*Q0,L*width,e,eta,refineJ(2),beta,L)
    return w0,w1,min(U0,U1)
def fromrow(row):
    d=dict(n=int(row["N"]),keep=int(row["k"]))
    for a,b in [("a","a"),("m","m"),("w","w"),("s","sigma"),("V","V"),("l","lambda"),("q","q"),("x","x0"),("p0","p0"),("p","p"),("p1","p1"),("p2","p2"),("Q","Q"),("mult","L")]:d[a]=F(row[b])
    return NS(**d)
def fixpads(r,R):
    e=F(1,R)
    r.w=max(r.w,F(sqrtgrid(r.a*r.a+e,B)+1,B))
    r.p0=pad(r.a,e,r.w);r.p=pad(r.a,e,r.V)
    lo=lower(r,e)
    r.p1=pad(r.a,e,lo);r.p2=pad(r.a,e,2*lo)
    return r
def term(r,w0,w1):
    args=[str(r.n),str(r.keep)]
    for n in ["a","m","w","s","V","l","q","x","p0","p","p1","p2","Q","mult"]:
        z=getattr(r,n)*(S if n in ["p0","p","p1","p2"] else B)
        assert z.denominator==1,(n,z)
        args.append(str(z.numerator))
    return "row "+" ".join(args)+" ⟨"+",".join(map(str,w0))+"⟩ ⟨"+",".join(map(str,w1))+"⟩"
def lit(x):
    x=F(x)
    return f"(({x.numerator}:Rat)/{x.denominator})"
def main():
    archive=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
    z=zipfile.ZipFile(archive);root="Tilley-Erdos617-1900-Lean/"
    rows=list(csv.DictReader(io.StringIO(z.read(root+"tables/rows.tsv").decode()),delimiter="\t"))
    plan=z.read(root+"proof/Plan.lean").decode()
    inputs={int(i):F(s.strip()) for i,s in re.findall(r"def input(\d+) : Rat := \(([-\d/]+) : Rat\)",plan)}
    assert len(inputs)==41,(len(inputs),list(inputs)[:10])
    original={int(i):s for i,s in re.findall(r"(?m)^def p(\d+) : Row := (row .*)$",plan)}
    assert len(original)==280
    out.joinpath("Arithmetic.lean").write_bytes(z.read(root+"proof/Arithmetic.lean"))
    lines=["import Arithmetic","open Private617","set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
    report=[]
    for i,raw in enumerate(rows):
        block=int(raw["block"]);offset=int(raw["offset"]);u=F(raw["prior_mass"]);tail=inputs[block]
        r=fromrow(raw)
        for R,mode in [(1900,"original"),(999,"repaired")]:
            try:
                if mode=="original":s=original[i];U=None
                else:
                    rr=fixpads(fromrow(raw),R);w0,w1,U=roots(rr,R,tail,u,offset);s=term(rr,w0,w1)
                name=f"r{R}_{i}"
                lines.append(f"def {name} : Row := {s}")
                lines.append(f'#eval ("ROW", {R}, {i}, rowOK {name} {R} 3 {lit(tail)}, fixed {name} {R} {offset} {lit(tail)} {lit(u)})')
                if U is not None:report.append({"row":i,"block":block,"U":float(U),"status":"candidate"})
            except Exception as exc:
                report.append({"row":i,"block":block,"error":str(exc)})
                print("GENERATION FAILURE",i,R,str(exc))
    out.joinpath("Probe.lean").write_text("\n".join(lines)+"\n")
    out.joinpath("repair.json").write_text(json.dumps(report,indent=2)+"\n")
    print("CANDIDATE ROWS",len(report),"errors",sum("error" in x for x in report))
if __name__=="__main__":main()

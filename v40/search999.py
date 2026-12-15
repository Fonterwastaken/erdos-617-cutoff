"""Independent numerical search for Tilley's rowOK/fixed at R=999.
The evaluator is a floating search aid; only the original Lean predicates
may accept a candidate. The original source is Tilley (DOI 25251931).
"""
from pathlib import Path
from types import SimpleNamespace as NS
from fractions import Fraction as F
import math,csv,io,sys,re,zipfile,json,random
_script_dir = sys.path.pop(0)
import numpy as np
from scipy.optimize import minimize,differential_evolution
sys.path.insert(0, _script_dir)
import repair as exact

def sq(x):return x*x
def pad(a,e,z):
    return (1-z+e-math.sqrt((1-z-e)**2-2*a*1.000024))/2
def lower(r,e):
    P=1/(1-r.w-r.p0);off=r.a*(P-1)
    discount=min(1-e-r.V-r.a*P-r.Q,r.w/(P-1))
    saved=discount*max(0,off-e)
    limit=(r.Q*(r.Q/2+e)+sq(r.a)/2-saved)/(r.Q-2*r.a)
    return r.l if discount<0 else min(r.l,max(r.w,max(r.Q/2+off+2*e,limit)+11e-6))
def load(r,e,j,p,lo):
    v=j*r.l;vs=j*lo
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
    h3=1.5-9*m/16+sq(max(0,5*m/4-peak))/(3*m)
    y=sq(z)/max(z,h3-c);h=pa+m/2;j=t2-2*pa
    rest=[(c2+m/2,t2-limit-c2),(y+m/4,c-y),(z+m/4,max(c-z,h3-2*z)),(z4+m/6,1-z4-7*m/36),(0,0)]
    for v in rest:
        if h>v[0] and j>v[1]:
            u=(h-v[0])/(j-v[1])
            high=max([h-u*j]+[a-u*b for a,b in rest])
            w=min(w,u+k*high)
    return w
def star(cl,x,K,count,width,e,eta,J,beta,L):
    if J>=.3 or L<=2:return J/2
    FF=(L-1)*beta
    low=math.sqrt(1-J);k=2/(1+low)
    high=math.sqrt(e*(1+beta/(2*(1-e)))+sq(k*J+eta)/4+beta/2)
    cost=k*(high+k*J/2)
    first=min(J/2,max(beta/2,cost*J+(1-2*cost)*max(0,FF-J)/(2*(L-2)))) if cost<.5 else J/2
    bound=min(J,beta)/2;best=-1
    d=lambda z:min(J-2*z,FF-2*(L-1)*z)
    for i in range(16):
        a,b=bound*i/16,bound*(i+1)/16
        peak=k*d(a)+eta+b/(1-e);cap=1+b/(1-e)
        n=count/L;D=width/L
        inc=lambda q:min(b,peak*D+sq(D)/2+e*(q*n+sq(n)/2))
        H=math.sqrt(e+sq(peak)/4+inc(2) if cl else e*cap+sq(peak)/4+b)
        w0=k*(H+k*d(a)/2)
        w=better(w0,k,H,k*d(a),cap,peak,math.sqrt(sq(peak)/12+3*e/4+inc(3)/4),math.sqrt(sq(peak)/24+2*e/3+inc(4)/9)) if cl else w0
        knot=min(b,max(a,(FF-J)/(2*(L-2))))
        v=max(z+w*d(z) for z in [a,knot,b])
        if cl:
            t=min(1,count/K)
            fee=(max(sq(t*x),sq(t*eta+width))+e*(sq(t*K+count)-sq(t)*K))/(2*t*(L-1))
            spread=L*w/(L-1)
            v=min(v,fee+spread*d(a))
            for rate,mass in [(1/2,J),(1/(2*(L-1)),FF)]:
                if rate>w:v=min(v,(spread*rate*mass+(rate-w)*fee)/(rate-w+spread))
        best=max(best,v)
    return min(first,best)
def evaluate(v,n,keep,a,m,tail,u,offset,R,details=False):
    # v: w,s,V,l,q,x,Q,L
    e=1/R;K=n+offset
    w,s,V,l,q,x,Q,L=map(float,v)
    r=NS(n=n,keep=keep,a=a,m=m,w=w,s=s,V=V,l=l,q=q,x=x,Q=Q,mult=L)
    names=[];values=[]
    def add(name,*xs):
        names.extend([name]*len(xs));values.extend(xs)
    def soft(x):return x+1e-7
    try:
        # Basic domain checks prior to divisions.
        add("domain",L-2,Q-2*a,q-Q,1-V-a,1-(m+e)/2-V,V-2*l,w, l-w,q,1-q-2*e,x,.3-x,2*s-e,1-2*s)
        if min(values)<0:return (-10000+min(values),names[values.index(min(values))],None) if details else -10000+min(values)
        r.p0=pad(a,e,w);r.p=pad(a,e,V)
        P=1/(1-w-r.p0)
        lo=lower(r,e);r.p1=pad(a,e,lo);r.p2=pad(a,e,2*lo)
        off=a*(P-1);discount=min(1-e-V-a*P-Q,w/(P-1));saved=discount*max(0,off-e)
        xi=q/2+off+e
        zero=load(r,e,0,r.p0,lo);one=load(r,e,1,r.p1,lo);two=load(r,e,2,r.p2,lo)
        add("row",1-V-a*P-e,lo-w,lo-Q/2-off-2*e,
            (Q*(lo-e-Q/2)+saved-2*a*lo-sq(a)/2 if lo<l-1e-13 else 1),
            w*w-a*a-e,q*(l+a-e-q/2)-a,l-xi-e,s-l+xi,s-w-a*P,V+a*P-s,
            1-a-l-w,1-a-xi-w-s,1-L*zero.cap,1-one.cap,1-two.cap)
        if min(values)<-.03:return (-1000+min(values),names[values.index(min(values))],None) if details else -1000+min(values)
        firstA=min(tail,1-u+x);firstEta=min(firstA*(P-1),(1-u)*(1-1/P))
        def err(t,d):
            z=t*zero.c*(1+d-u)
            return max(sq(d),sq(d-a*z))+e*(sq(K+z)-K)
        initial=max(err(2,d) for d in [x,-firstEta,0])
        firstBeta=max(err(L,d) for d in [x,-firstEta,0])/(L-1)
        U0=star(False,0,0,0,0,e,firstEta,initial,firstBeta,L)
        x1=min(x,U0/(1-e));A=min(tail,1-u+x1);eta=min(A*(P-1),(1-u)*(1-1/P))
        Q0=min(zero.c*(1+x1-u),zero.base*(1+x1-u)+max(0,zero.perA-zero.base)*A)
        width=min(a*Q0,zero.cap*A)
        def refineJ(t):
            land=t*width
            tight=max(sq(x1),sq(eta+land))+e*(sq(K+t*Q0)-K)
            return min(tight,max(err(t,d) for d in [x1,-eta,0]))
        beta=refineJ(L)/(L-1)
        U1=star(True,x1,K,L*Q0,L*width,e,eta,refineJ(2),beta,L)
        U=min(U0,U1);xx=min(x1,U/(1-e));Z=(U+eta)/(2*s-e)+e;B=1-Z;hi=1+U/(1-e)
        th=min(l-xi-e,lo-Q/2-off-2*e);H=1-a-xi;f0=1-a-l
        def Qload(t):return min(t.c*(1+xx-u),t.base*(1+xx-u)+max(0,t.perA-t.base)*A)
        def cost(t,j):
            def atD(d):
                total=j+t.c*(1+d-u)
                return max(sq(xx),sq(max(0,-d)+a*total)-j*sq(a))+e*(sq(K+total)-(K+j))
            land=j*a+min(a*Qload(t),t.cap*A)
            tight=max(sq(xx),sq(eta+land)-j*sq(a))+e*(sq(K+j+Qload(t))-K-j)
            return U+min(tight,max(atD(-eta),atD(xx)))/2
        g=sq(a)+e
        W=min((beta+max(sq(xx),sq(eta)+2*eta*a)+e*K*(K+1))/2,U+e*(K+xx)+a*eta)+g*Qload(one)
        C=max(W,cost(one,1));D=min(A*one.off,(1-u+xx)*(lo+r.p1));D2=min(A*two.off,(1-u)*(2*lo+r.p2))
        pay=eta;nu=min(q,l+a-e);tau=l-nu/2-off-e
        slope=1-nu/(2*(hi+a+off));cross=tau+(f0-w)/slope
        def capAt(j,p,b):
            vs=j*lo;vv=j*l
            tt=1-j*a/Q*((V-2*lo)/(V-lo) if j==1 else 1)
            sl=(r.p-p)/(V-vs);knot=min(V,2*lo+(b-lo)*Q/a)
            sh=a*(1+sl)/(1-vs-p)*max(1/(tt*(1-knot-r.p)),(V-vs)/((V-j*b)*(1-V-r.p)))
            BB=1-(m+e)/2
            price=(vs+p)/(1-vs-p)+1-P
            far=lambda z:max(0,1-price*(BB-z))/(z-j*b)
            v=BB-a/m
            lg=m*far(V) if v<=V else max(a*far(V)/(BB-V),m*far(v))
            X=1-V-r.p
            large=max(m*far(v),a*max(0,1/X-price)/(V-j*b)) if BB-V<X and V<v else lg
            return max(sh,m/(BB-j*b),large)
        hcap=min(l,lo+a*(V-2*lo)/Q)
        caps={}
        for j,p,t in [(1,r.p1,one),(2,r.p2,two)]:
            v0=capAt(j,p,lo);v1=capAt(j,p,hcap);caps[j]=(v0,v1)
            add("capOk",v0,soft(v1-v0),soft(t.cap-v1))
        def remnant(j,z):
            t=one if j==1 else two
            basic=t.cap*max(0,z-l+xi)*(1-q/(2*(z+a+off)))
            alt=lambda b,c:c*max(0,z-b+Q/2+off+e)
            alt2=max(alt(lo,caps[j][0]),alt(hcap,caps[j][1]))*(1-Q/(2*(z+off))) if lo<l else 0
            return max(0,basic,alt2)+t.cap*e*z/(th+e)
        def heavy(z,E,price):
            f=max(w,f0-slope*max(0,z-tau))
            charge=remnant(1,z);partial=remnant(1,max(0,z-cross))
            land=min(a*Qload(one),one.cap*A)
            def chosen(y,ex,present):
                direct=(C-W)/E+W/min(y,E) if present else C/E
                opts=[price-direct-ex]
                if abs(z-s)<1e-13:
                    h=1-z-e;rh=E/h
                    for i in range(8,20):
                        t=i/20;ww=t*E;j=min(1,ww/y) if present else 0
                        fixup=W*max(0,1/y-1/ww) if present else 0
                        def bound(p,v):
                            if v<=0:return -1
                            quad=max(sq(p*xx)/v,sq(p*eta+land+j*a)/v-sq(j*a))
                            cb=sq(1+t+p*(K-2)+j+Qload(one))-1-sq(t)-sq(p)*(K-2)-sq(j)
                            return price-(U+(quad+e*cb)/2)/ww-fixup-ex
                        b0=bound(t,t*(2-t))
                        b1=min(soft(h-E),soft(ww*(h-D)-price*h),bound(t*rh,1-sq(1-t*rh)-sq(1-rh)))
                        opts.append(min(soft(t*(E-z+price)-price),max(b0,b1)))
                return max(opts)
            return min(slope,1-slope,nu,tau,soft(cross-B/2),f,soft(f0-f),D,price,soft(E-z),
                       chosen(f0,charge,False),chosen(f0,charge,True),chosen(f,partial,True))
        def checkY(z):return heavy(z,max(z,B-z),z-D)
        def checkA(z):
            E=B-z;f=z-a*P;full=B-s
            shortE=min(full,1-z-e-(U+eta)/(2*z-e))
            shortD=min(shortE+eta,1-z-e-U/(2*z-e))-D
            mid=(shortD+full)/2
            direct=shortD-((C-W)/full+W/min(f,full))
            opts=[]
            for i in range(8,20):
                t=i/20;ww=t*full;j=min(1,ww/f);v=t*(2-t)
                land=min(a*Qload(one),one.cap*A)
                quad=max(sq(t*xx)/v,sq(t*eta+land+j*a)/v-sq(j*a))
                cb=sq(1+t*(K-1)+j+Qload(one))-1-sq(t)*(K-1)-sq(j)
                opts.append(min(soft(ww-shortD),shortD-(U+(quad+e*cb)/2)/ww-W*max(0,1/f-1/ww)))
            assigned=max(direct,min(mid-((C-W)/mid+W/min(f,mid)),max(opts)))
            return min(E-D,f,shortD,soft(full-shortD),
                full-D+pay-((C-W)/full+W/min(f,full)+remnant(1,z)),assigned)
        E=1-2*s;FF=1-a-2*l
        f=FF-max(0,1-nu/(2*(s+a+off)))*max(0,s-tau)
        d=E-2*Z+eta-D2+pay;C2=cost(two,2)
        w2=(beta+max(sq(xx),sq(eta)+4*eta*a+2*sq(a))+e*(K+1)*(K+2))/2
        W2=min(C2,min(w2,2*(U+e*(K+xx)+a*eta)+g)+2*g*Qload(two))
        def pair(width,extra):
            opts=[d-((C2-W2)/E+W2/min(width,E)+d*g/sq(width)+extra)]
            for i in range(6,20):
                t=i/20;ww=t*(E-e);j=min(1,ww/width);v=t*(2-t)
                land=min(a*Qload(two),two.cap*A)
                quad=max(sq(t*xx)/v,sq(t*eta+land+2*j*a)/v-2*sq(j*a))
                cb=sq(1+t*(K-1)+2*j+Qload(two))-1-sq(t)*(K-1)-2*sq(j)
                opts.append(min(soft(ww-d),d-(U+(quad+e*cb)/2)/ww-W2*max(0,1/width-1/ww)-g*max(0,d/sq(width)-sq(j)/ww)-extra))
            return max(opts)
        def gap(dd):return ((L-1)*((K+2-e*3*K)*dd-sq(dd)-e*K*(K-1))-(1+K/2)*err(L,dd))/(K+2)
        add("gap",gap(x),gap(1))
        add("fixedrange",th,2-hi-eta,soft(B/2-s),soft(H-w-B/2),soft(hi-H+w),s-D,soft(D-eta),soft(D2-eta),d,soft(E-d),f,soft(FF-f))
        add("pair",pair(f,0),pair(FF,remnant(2,s)))
        add("heavy",heavy(s,B-s,s-D+pay),heavy(s,B-s+eta/(2*s-e),s-D),checkY(B/2),checkY(min(hi,cross)),checkY(hi))
        add("assigned",checkA(s),checkA(V+a*P))
        score=min(values)
        if not math.isfinite(score):score=-100
        return (score,names[values.index(min(values))],U) if details else score
    except (ValueError,ZeroDivisionError,OverflowError, FloatingPointError):
        return (-2000.0,"domain_exception",None) if details else -2000.
def bounds(a,m,R):
    e=1/R
    return [(math.sqrt(a*a+e)+1e-7,.13),(.10,.40),(.45,min(.83,1-(m+e)/2-.0001)),(.12,.32),(.12,.4),(.008,.20),(2*a+.0001,.35),(2.00001,6.0)]
def make_exact(raw,v,R,tail,u):
    r=exact.fromrow(raw)
    for key,z in zip(["w","s","V","l","q","x","Q","mult"],v):setattr(r,key,F(round(float(z)*10**9),10**9))
    r=exact.fixpads(r,R)
    w0,w1,U=exact.roots(r,R,tail,u,int(raw["offset"]))
    return exact.term(r,w0,w1),float(U)
def main():
    archive=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(exist_ok=True,parents=True)
    z=zipfile.ZipFile(archive);root="Tilley-Erdos617-1900-Lean/"
    rows=list(csv.DictReader(io.StringIO(z.read(root+"tables/rows.tsv").decode()),delimiter="\t"))
    inputs={int(i):F(s.strip()) for i,s in re.findall(r"def input(\d+) : Rat := \(([-\d/]+) : Rat\)",z.read(root+"proof/Plan.lean").decode())}
    # Search all rows of early and final blocks, and single stress rows at intermediate ranks.
    selected=[r for r in rows if int(r["block"]) in [0,39] or (int(r["block"]) in [7,14,24,37] and int(r["offset"])==0)]
    report=[];terms=[]
    for raw in selected:
        r=exact.fromrow(raw);n=r.n;keep=r.keep;a=float(r.a);m=float(r.m);tail=inputs[int(raw["block"])];u=F(raw["prior_mass"]);off=int(raw["offset"]);R=999
        old=np.array([float(getattr(r,k)) for k in ["w","s","V","l","q","x","Q","mult"]])
        old[0]=max(old[0],math.sqrt(a*a+1/R)+1e-6)
        args=(n,keep,a,m,float(tail),float(u),off,R)
        fun=lambda v:-evaluate(v,*args)
        bb=bounds(a,m,R);old=np.array([min(h,max(l,x)) for x,(l,h) in zip(old,bb)])
        initial=evaluate(old,*args,details=True)
        baseline=evaluate([float(getattr(r,k)) for k in ['w','s','V','l','q','x','Q','mult']],n,keep,a,m,float(tail),float(u),off,1900,details=True)
        result=minimize(fun,old,method="Powell",bounds=bb,options={"maxiter":70,"maxfev":4500,"xtol":1e-7,"ftol":1e-6})
        best=result.x if fun(result.x)<fun(old) else old
        # A separate global search avoids mistaking a local stationary point for infeasibility.
        if fun(best)>=-1e-7:
            result2=differential_evolution(fun,bb,seed=617+int(raw["row"]),popsize=12,maxiter=180,tol=1e-6,polish=False,x0=best)
            if fun(result2.x)<fun(best):best=result2.x
            result3=minimize(fun,best,method="Powell",bounds=bb,options={"maxiter":60,"maxfev":3500,"xtol":1e-8,"ftol":1e-7})
            if fun(result3.x)<fun(best):best=result3.x
        fin=evaluate(best,*args,details=True)
        item=dict(row=int(raw["row"]),block=int(raw["block"]),offset=off,n=n,K=n+off,baseline1900=baseline,initial=initial,final=fin,params=best.tolist(),float_candidate=fin[0]>0)
        if fin[0]>0:
            try:
                term,U=make_exact(raw,best,R,tail,u)
                i=item["row"];terms.extend([f"def r{i} : Row := {term}",f'#eval ("SEARCH", {i}, rowOK r{i} 999 3 {exact.lit(tail)}, fixed r{i} 999 {off} {exact.lit(tail)} {exact.lit(u)})'])
                item["exact_candidate_U"]=U
            except Exception as exc:item["exact_generation_error"]=str(exc)
        report.append(item);print("SEARCH",json.dumps(item),flush=True)
        out.joinpath("search.json").write_text(json.dumps(report,indent=2)+"\n")
    out.joinpath("Arithmetic.lean").write_bytes(z.read(root+"proof/Arithmetic.lean"))
    out.joinpath("Search.lean").write_text("import Arithmetic\nopen Private617\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"+"\n".join(terms)+"\n")
    print("FLOAT CANDIDATES",sum(x["float_candidate"] for x in report),"/",len(report))
if __name__=="__main__":main()

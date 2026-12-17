"""V105: rational analytic budget, monotonicity and iterative cap replay.
The graph-to-budget deduction is in PROOF.md; no graph-realizability claim.
"""
from fractions import Fraction as F
import json

PARAM={20:('.98','.002','0','.45','.316','.396',4),
       21:('.88','.015','0','.53','.270','.458',0),
       22:('.74','.071','441/26800','.67','.168','.535',0)}
FINAL={20:('1','29/50000','0','.401','.346','.396',4),
       21:('9493/10000','267/100000','0','.459','.282','.458',0),
       22:('82119/100000','2709/100000','961/539000','.539','.260','.523',0)}
NEWLOW={20:F('.346'),21:F('.282'),22:F('.260')}
RMAX={20:1118,21:1500,22:1816}
def ceil(x):return -((-x.numerator)//x.denominator)
def constants(h):
    eta,ell,beta,M,lo,hi,F0=PARAM[h]
    eta,ell,beta,M,lo,hi=map(F,(eta,ell,beta,M,lo,hi))
    A=3-(1-eta)**2/(4*eta)
    a=A/(4*(A-1));g=1/(2*(A-1));b=1/(4*(A-1))
    assert A>1 and 2*a>=g and 1-beta>2*a*M and 1-ell>g*M
    return eta,ell,beta,M,lo,hi,F0,a,g,b

def J(h,r,D,f):
    _,ell,beta,_,_,_,_,a,g,b=constants(h)
    return (1-beta)*r*D+2*r-r*(h-1)*(h-2)+2-4*h+(1-ell)*r*f-a*D*D-g*D*f-b*f*f

def coef(fun):
    C=fun(0);A=(fun(2)-2*fun(1)+C)/2;B=fun(1)-A-C
    return A,B,C

def tail(fun):
    A,B,C=coef(fun);assert A>0
    r=998
    while fun(r)<=0 or 2*A*r+B<0:r+=1
    assert 2*A*r+B>=0 and fun(r)>0
    return r

def fcap(h,l):
    _,_,_,M,_,_,_,_,_,_=constants(h)
    for i in range(1,1001):
        f=F(i,1000)
        if f+l>M*F(998,997):return f
        fun=lambda r:J(h,r,l*(r-1),f*(r-1))
        if fun(998)>0:
            A,B,C=coef(fun)
            if A>0 and 2*A*998+B>0:return f
    raise AssertionError('cap')

def norm(h,d,f,eta,ell,beta):
    A=3-(1-eta)**2/(4*eta);b=1/(4*(A-1))
    return (1-beta)*d+(1-ell)*f-d*d/4-b*(d+f)**2-F((h-1)*(h-2)-2,998)-F(4*h-2,998**2)

def new_params(h,d,M):
    delta=M+d-1;beta=max(0,delta)**2/(4*M)
    assert d+max(0,delta)<=2*M
    loss=(max(0,delta+d/2)**2-max(0,delta)**2)/(4*M)/(d/2)
    eta=1-F(ceil(loss*100000),100000)
    ell=max(max(0,M-(1-d-M/s-F((s-2)*(s-3),998-s+2)))**2/(4*M*(s-2)) for s in range(3,h+1))
    ell=F(ceil(ell*100000),100000)
    assert 0<eta<=1 and 0<=ell<1
    return eta,ell,beta

def steps(h):
    eta,ell,beta,M,_,d,_,_,_,_=constants(h)
    f0=F(4,1118) if h==20 else F(0)
    for n in range(10):
        A=3-(1-eta)**2/(4*eta);b=1/(4*(A-1))
        k=F((h-1)*(h-2)-2,998)+F(4*h-2,998**2)
        assert 1-max(beta,ell)>2*b*M
        assert 1-beta>(F(1,2)+2*b)*M and 1-ell>2*b*M
        # The old quadratic bounds both proposed cap reductions.
        ms=[F(i,1000) for i in range(1,ceil(M*1000)+1)
            if d<=F(i,1000)<=M and (1-max(beta,ell))*F(i,1000)-d*d/4-b*F(i,1000)**2-k>0]
        M2=min([M]+ms)
        ds=[F(i,1000) for i in range(1,ceil(d*1000)+1)
            if F(i,1000)<=d and F(i,1000)+f0<=M and norm(h,F(i,1000),f0,eta,ell,beta)>0]
        d2=min([d]+ds)
        eta2,ell2,beta2=new_params(h,d2,M2)
        print("BOOTSTRAP",json.dumps(dict(h=h,step=n,d=str(d2),M=str(M2),eta=str(eta2),ell=str(ell2),beta=str(beta2))),flush=True)
        if (d2,M2,eta2,ell2,beta2)==(d,M,eta,ell,beta):return d,M,eta,ell,beta
        d,M,eta,ell,beta=d2,M2,eta2,ell2,beta2
    raise AssertionError("not stable")

def residual(h):
    _,_,_,M,lo,hi,F0,_,_,_=constants(h)
    rows=[]
    for D in range(int(lo*997)+1,ceil(hi*998)):
        for f in range(F0,int(M*998)-D+1):
            if J(h,998,D,f)<=0:rows.append((D,f))
    return min(d for d,f in rows),max(d for d,f in rows),max(f for d,f in rows),max(d+f for d,f in rows),len(rows)

if __name__=="__main__":
    for h in PARAM:
        _,_,_,_,lo,_,F0,_,_,_=constants(h)
        r0=tail(lambda r:J(h,r,lo*(r-1),F0))
        assert r0=={20:1209,21:1559,22:2705}[h]
    assert [fcap(20,F(l,1000)) for l in [316,320,330,340,350,360,370,380,390]]==list(map(F,[".069",".066",".058",".049",".041",".033",".025",".017",".009"]))
    # The lower bands in mixed_cover.py establish NEWLOW and the
    # pre-bootstrap rank-20 tail. Bootstrap relies on that theorem.
    for h in PARAM:
        _,_,_,_,_,_,F0,_,_,_=constants(h)
        assert tail(lambda r:J(h,r,NEWLOW[h]*(r-1),F0))==RMAX[h]+1
        e,l,b,M,lo,d,_=FINAL[h]
        assert steps(h)==tuple(map(F,(d,M,e,l,b)))
    PARAM=FINAL
    for h in PARAM:
        _,_,_,_,lo,_,F0,_,_,_=constants(h)
        fun=lambda r:J(h,r,lo*(r-1),F0)
        r0=tail(fun)
        assert r0=={20:1119,21:1501,22:1787}[h]
        row=residual(h)
        assert row=={20:(345,395,43,399,1039),21:(282,456,138,456,11976),22:(260,521,208,521,26620)}[h]
        print("FINAL",json.dumps(dict(h=h,rmax=r0-1,coefficients=list(map(str,coef(fun))),positive_at=str(fun(r0)),residual=row)),flush=True)
    print("V105_ANALYTIC_CAPS_OK",flush=True)

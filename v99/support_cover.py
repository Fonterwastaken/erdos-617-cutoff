"""V99: exact rank-18 bands, mixed support-weighted payment.
All bounds use rational arithmetic; not a graph-realizability checker.
"""
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
from pathlib import Path
import sys,json
E=F(1,997); h=18; k=F(17,18); RMAX=1623
SCALE=10000

def ceil(x):return -((-x.numerator)//x.denominator)
def sqceil(x,N=1000000):
    n=isqrt((x.numerator*N*N)//x.denominator)
    if n*n*x.denominator<x.numerator*N*N:n+=1
    assert F(n,N)**2>=x
    return F(n,N)
def ratios(c,x,n):
    q=10**6
    for m in range(2,n+1):
        rho=max(c*c/4,(m-1)*E+(c-(h+1)*E)**2/4)
        qnext=((1-rho/(x*x*F(q,10**6)))*10**6).__floor__()
        if qnext<=0:return False
        assert rho<=x*x*F(q,10**6)*(1-F(qnext,10**6))
        q=qnext
    return True
@lru_cache(None)
def thr(c,n):
    if n<=1:return F(0)
    sq=F(n*(n-1),2)*E+F(n-1,2*n)*c*c
    u=ceil(sqceil(sq)*SCALE);l=0
    while u-l>1:
        m=(u+l)//2
        if ratios(c,F(m,SCALE),n):u=m
        else:l=m
    x=F(u,SCALE)
    assert x*x>=sq or ratios(c,x,n)
    return x

def budget(r,l,f):
    D=l*(r-1);F0=f*(r-1)
    return r*D+D+2*r-r*17*16+1-72+(r-D/4)*F0-D*D/2

def fcap(l):
    r=998;D=l*(r-1)
    f=F(ceil(10000*(D*D/2-(r*D+D+2*r-r*17*16+1-72))/((r-D/4)*(r-1)))+1,10000)
    C=budget(0,l,f);A=(budget(2,l,f)-2*budget(1,l,f)+C)/2;B=budget(1,l,f)-A-C
    assert A>0 and 2*A*998+B>0 and budget(998,l,f)>0
    return f

def band(l,c,N=300,zero=False):
    f=F(0) if zero else fcap(l);Xd=c/2+2*E;L=1-Xd-c/2
    assert 0<L and 0<=f<=c
    X={1:F(0),2:Xd}
    for s in range(3,h+1):X[s]=max(X[s-1],thr(c,s))
    P={1:F(0)}
    for s in range(2,h):P[s]=max(P[s-1],thr(c,s))
    H=max((X[s]-Xd)/(s-2) for s in range(3,h+1))
    pairs=[(s-2+max(0,t-2),X[s]+P[min(h-1,s+t-2)]) for s in range(3,h+1) for t in range(1,s+1)]
    pairs=[(q,max(v for qq,v in pairs if qq==q)) for q in sorted(set(q for q,v in pairs))]
    out=[]
    for i in range(N):
        bl=c*i/N;bh=c*(i+1)/N
        mid=min(bh,max(bl,c/2));Xdj=min(c/2,sqceil(mid*(c-mid)))+2*E
        de=min(F(1,30),sqceil(E+bl*bl)-bl)
        assert 0<=de and E<=2*bl*de+de*de
        A=Xdj+de
        allg=[(0,F(0))]+[(q,max(F(0),v-bl-A)) for q,v in pairs]
        mx=max(v for q,v in allg);g=allg[:next(i for i,(q,v) in enumerate(allg) if v==mx)+1]
        hull=[]
        for q,v in g:
            while len(hull)>=2 and (hull[-1][1]-hull[-2][1])*(q-hull[-1][0])<=(v-hull[-1][1])*(hull[-1][0]-hull[-2][0]):hull.pop()
            hull.append((q,v))
        # Verify the concave majorant, including discarded points.
        slopes=[(b-a)/(q-p) for (p,a),(q,b) in zip(hull,hull[1:])]
        assert all(x>=0 for x in slopes) and all(x>=y for x,y in zip(slopes,slopes[1:]))
        for q,v in allg:
            if q>=hull[-1][0]:assert v<=hull[-1][1]
            else:
                for (p,a),(qq,b) in zip(hull,hull[1:]):
                    if p<=q<=qq:
                        assert v<=a+(b-a)*F(q-p,qq-p)
                        break
        def penalty(z):
            if not z:return F(0)
            if f>=hull[-1][0]*z:return hull[-1][1]*z
            for (p,a),(q,b) in zip(hull,hull[1:]):
                if p*z<=f<=q*z:return a*z+(b-a)*(f-p*z)/(q-p)
            raise AssertionError('hull')
        O=(bh+H*f)/L; S=(c-bl+H*f)/L
        pen=max(F(0),P[h-1]-bl-de)*f; aa=1-E-de
        def impossible(z):
            if not z:return False
            a=aa-pen/z; den=a*a-4*k*bh
            return a>0 and den>0 and z*den>bh*a
        zc=c
        if impossible(c):
            lo=0;hi=10000
            while hi-lo>1:
                m=(hi+lo)//2
                if impossible(c*m/10000):hi=m
                else:lo=m
            zc=c*hi/10000
            assert impossible(zc)
        points=sorted(set([F(0),zc]+[z for z in [c-O,S,c,*[f/q for q,v in hull if q]] if 0<z<zc]))
        def loss(z):
            o=min(c-z,O)
            return (min(c-o,S)+E+2*o+2*k*z+A-1)*z+penalty(z)
        worst=max(map(loss,points))
        for x,y in zip(points,points[1:]):
            m=(x+y)/2
            # Exact quadratic coefficients, no numerical fit.
            a=2*(loss(y)+loss(x)-2*loss(m))/(y-x)**2
            b=(loss(y)-loss(x))/(y-x)-a*(x+y)
            if a<0:
                v=-b/(2*a)
                if x<v<y:worst=max(worst,loss(v))
        out.append((bl,bh,max(F(0),worst)))
    best=None
    for slope in [F(i,100000) for i in range(0,301,5)]:
        intercept=max([F(0)]+[v-slope*bl for bl,bh,v in out])
        total=slope*c+h*intercept
        if best is None or total<best[0]:best=(total,slope,intercept)
    return f,best,max(v for bl,bh,v in out),X,P

if __name__=='__main__':
    bands=[(2170,2400),(2400,2600),(2600,2670),(2670,2720),(2720,2770),
           (2770,2820),(2820,2840),(2840,2860),(2860,2880),(2880,2900),
           (2900,2920),(2920,2940),(2940,2960),(2960,2980),(2980,3000),
           (3000,3020),(3020,3040),(3040,3045),(3045,3050)]
    prev=2170;maxloss=F(0)
    for lo,hi in bands:
        assert lo==prev;prev=hi
        f,b,m,_,_=band(F(lo,10000),F(hi,10000),600 if lo>=3040 else 300)
        assert b[0]*RMAX<1
        maxloss=max(maxloss,b[0])
        print("BAND",json.dumps(dict(lo=lo,hi=hi,f=str(f),total=str(b[0]),slope=str(b[1]),intercept=str(b[2]),max_local=str(m))),flush=True)
    assert prev==3050
    assert maxloss==F(24771233272831,45922817000000000)
    assert maxloss<F(11,20000)
    f,b,m,_,_=band(F(305,1000),F(3064,10000),600,True)
    assert b[0]==0
    assert F(306,1000)*F(998,997)<F(3064,10000)
    print("ZERO_EXCESS_TOP",str(b[0]),flush=True)
    l=F(305,1000)
    A=F(20679,80000);B=F(-10796279,40000);C=F(-5708121,80000)
    assert all(budget(r,l,F(0))==A*r*r+B*r+C for r in [0,1,2,1045])
    assert A>0 and 2*A*1045+B>0 and budget(1045,l,F(0))>0
    assert l*F(997,998)>F(3046,10000)
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v96"))
    from packed_cover import cover
    ans=cover(F(3046,10000),F(306,1000),18,F(1,1044))
    assert ans==dict(ok=True,H=18,low="1523/5000",high="153/500",f0="1/1044",
                     accepted=17975,empty=3,depth=23,largest_upper="-579905000443/42591362088960000000")
    print("POSITIVE_EXCESS_TOP",json.dumps(ans),flush=True)
    print("RANK18_NO_GAP",flush=True)

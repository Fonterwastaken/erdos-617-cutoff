"""V103: anchor mass cut and sharper excess caps for rank 20.
Only rational arithmetic; soundness of the graph reduction is in PROOF.md.
"""
from pathlib import Path
import sys,json
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v100"))
import global_cover as v

E=v.E;h=v.h;k=v.k
LOSS=F(1,500)

def budget(r,l,f):
    D=l*(r-1);F0=f*(r-1)
    return r*D+D+2*r-r*(h-1)*(h-2)+1-4*h+(r*(1-LOSS)-D/4)*F0-D*D/2

def configure(rank,loss):
    global h,k,LOSS
    h=rank;k=F(h-1,h);LOSS=F(loss)
    v.h=h;v.k=k;v.budget=budget
    v.thr.cache_clear()

def fcap(l):
    r=998;D=l*(r-1)
    f=F(v.ceil(10000*(-budget(r,l,F(0)))/((r*(1-LOSS)-D/4)*(r-1)))+1,10000)
    A,B,C=v.coeff(l,f)
    assert A>0 and 2*A*998+B>0 and budget(998,l,f)>0
    return f

def hull_of(points):
    d={}
    for q,g in points:d[q]=max(d.get(q,g),g)
    g=sorted(d.items());mx=max(t for q,t in g)
    g=g[:next(i for i,(q,t) in enumerate(g) if t==mx)+1]
    hull=[]
    for q,t in g:
        while len(hull)>=2 and (hull[-1][1]-hull[-2][1])*(q-hull[-1][0])<=(t-hull[-1][1])*(hull[-1][0]-hull[-2][0]):
            hull.pop()
        hull.append((q,t))
    assert hull and hull[0][0]==0
    slopes=[(g2-g1)/(q2-q1) for (q1,g1),(q2,g2) in zip(hull,hull[1:])]
    assert all(a>=0 for a in slopes) and all(a>=b for a,b in zip(slopes,slopes[1:]))
    for q,g in d.items():
        if q>=hull[-1][0]:assert g<=hull[-1][1]
        else:
            assert any(a<=q<=b and g<=v0+(w-v0)*(q-a)/(b-a)
                       for (a,v0),(b,w) in zip(hull,hull[1:]))
    return hull

def band(l,c,N,NX,fc=None):
    f=min(fcap(l),fc) if fc is not None else fcap(l);Xd=c/2+2*E;L=1-Xd-c/2
    assert 0<f and 0<L
    X={1:F(0),2:Xd}
    for s in range(3,h+1):X[s]=max(X[s-1],v.thr(c,s))
    P={1:F(0)}
    for s in range(2,h):P[s]=max(P[s-1],v.thr(c,s))
    H=max((X[s]-Xd)/(s-2) for s in range(3,h+1))
    pairs=[(1,s-2,X[s]+P[s-1],P[s-1]) for s in range(3,h+1)]+[
        (2,s+t-4,X[s]+P[min(h-1,s+t-2)],P[min(h-1,s+t-2)])
        for s in range(3,h+1) for t in range(2,s+1)]
    r=v.rmax(l)
    lam=F((F(999,1000)/(r-1)/f*10**6).__floor__(),10**6)
    assert lam>=0
    maxscore=None;tested=0
    for i in range(N):
        bl=c*i/N;bh=c*(i+1)/N
        de=min(F(1,30),v.sqceil(E+bl*bl)-bl)
        assert 0<=de and E<=2*bl*de+de*de
        mid=min(bh,max(bl,c/2))
        Xdj=min(c/2,v.sqceil(mid*(c-mid)))+2*E
        O=(bh+H*f)/L;T=(c-bl+H*f)/L
        p1=[(0,Xdj-bl)]+[(q,g-bl-lam*q) for n,q,g,p in pairs if n==1]
        p2=[(0,Xd+de)]+[(q,g-bl-lam*q) for n,q,g,p in pairs if n==2]
        hull1=hull_of(p1);hull2=hull_of(p2)
        pen=max([F(0)]+[(p-(bl+de if n==2 else 0))/q for n,q,g,p in pairs])*f
        for j in range(NX):
            xl=F(j,NX);xh=F(j+1,NX)
            aa=1-E+bl*(1-xh)-de*xh
            def impossible(z):
                if not z:return False
                a=aa-pen/z;den=a*a-4*k*bh
                return (a>0 and den>0 and z*den>bh*a) or (aa*z-pen-2*k*z*z>bh)
            zc=c/(1+xl)
            peak=min(zc,aa/(4*k))
            if impossible(peak):zc=peak
            if impossible(zc):
                lo=0;hi=10000
                while hi-lo>1:
                    m=(hi+lo)//2
                    if impossible(zc*m/10000):hi=m
                    else:lo=m
                zc=zc*hi/10000
                assert impossible(zc)
            hull=hull_of([((1-x)*q+x*qq,(1-x)*g+x*gg)
                for q,g in hull1 for qq,gg in hull2 for x in [xl,xh]])
            def gain(z):
                if not z or f>=hull[-1][0]*z:return hull[-1][1]
                for (p,a),(q,b) in zip(hull,hull[1:]):
                    if p*z<=f<=q*z:return a+(b-a)*(f/z-p)/(q-p)
                raise AssertionError("gain interval")
            pts=sorted(set([F(0),zc]+[z for z in [(c-O)/(1+xl),T/(1+xl),
                    *[f/q for q,t in hull if q]] if 0<z<zc]))
            def score(z):
                o=min(c-(1+xl)*z,O)
                return min(c-o,T)+E+2*o+2*k*z-1+gain(z)
            m=max(map(score,pts))
            tested+=len(pts)
            maxscore=m if maxscore is None else max(maxscore,m)
    assert maxscore<0 and (r-1)*lam*f<1
    return dict(f=str(f),rmax=r,lam=str(lam),margin=str(-maxscore),
                global_scaled=str((r-1)*lam*f),boxes=N*NX,points=tested)



if __name__=="__main__":
    configure(20,".002")
    rows=[
      (309,310,60,10,None,1301,13135,"22311070390061/3487748271000000"),
      (310,312,60,10,None,1297,10836,"2739014865459/1449003908000000"),
      (312,314,120,20,F(77,1000),1291,49130,"18299601017211816603413/1100557198739430315000000"),
      (314,316,120,20,F(77,1000),1284,44364,"1375817284070727284411/127748760647141926500000")
    ]
    prev=309
    for lo,hi,N,NX,fc,r,points,margin in rows:
        assert lo==prev;prev=hi
        out=band(F(lo,1000),F(hi,1000),N,NX,fc)
        assert out["rmax"]==r and F(out["margin"])==F(margin) and out["points"]==points,out
        print("ANCHOR_BAND",json.dumps(dict(lo=lo,hi=hi,**out)),flush=True)
    assert prev==316
    l=F(316,1000)
    A,B,C=v.coeff(l,F(0))
    assert (A,B,C)==(F(33259,125000),F(-21243759,62500),F(-9920741,125000))
    assert A>0 and 2*A*1278+B>0 and budget(1278,l,F(0))==F(12423811,125000)>0
    assert v.rmax(l)==1277
    print("RANK20_ANCHOR_LOWER_316",flush=True)

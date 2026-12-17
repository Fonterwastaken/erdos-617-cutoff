"""V101: exact two-endpoint rank-19 certificate.
Only rational arithmetic; soundness of the graph reduction is in PROOF.md.
"""
from pathlib import Path
import sys,json
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v100"))
import global_cover as v

E=v.E;h=v.h;k=v.k
assert h==19 and k==F(18,19)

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

def band(l,c,N,NX):
    f=v.fcap(l);Xd=c/2+2*E;L=1-Xd-c/2
    assert 0<f<=c and 0<L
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
                return a>0 and den>0 and z*den>bh*a
            zc=c/(1+xl)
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
    bands=[
      (2120,2500,60,10,1603,"454390293/3788600000"),
      (2500,2800,60,10,1389,"1219020126334187/15255176760000000"),
      (2800,3000,60,10,1262,"99684353256777/1318243370000000"),
      (3000,3200,60,10,1192,"2081787569149/40014719625000"),
      (3200,3350,60,10,1130,"138819876672387/5137010097500000"),
      (3350,3420,60,10,1089,"75961926410149/4576439370000000"),
      (3420,3470,60,10,1072,"231688115298999/37828886855000000"),
      (3470,3500,120,20,1059,"183280544309/13070670000000"),
      (3500,3514,120,20,1052,"148194757778928863449061/12874498721366061730000000"),
    ]
    prev=2120
    for lo,hi,N,NX,r,margin in bands:
        assert lo==prev;prev=hi
        out=band(F(lo,10000),F(hi,10000),N,NX)
        assert out["rmax"]==r and F(out["margin"])==F(margin),out
        print("BAND",json.dumps(dict(lo=lo,hi=hi,**out)),flush=True)
    assert prev==3514 and F(351,1000)*F(998,997)<F(prev,10000)
    print("RANK19_NO_GAP",flush=True)

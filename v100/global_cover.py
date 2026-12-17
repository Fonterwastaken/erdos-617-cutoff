"""V100: exact rank-19 bands, global mass and excess budget.
All bounds use rational arithmetic; not a graph-realizability checker.
"""
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
from pathlib import Path
import sys,json
E=F(1,997); h=19; k=F(18,19)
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
    return r*D+D+2*r-r*18*17+1-76+(r-F(r,1500)-D/4)*F0-D*D/2

def coeff(l,f):
    C=budget(0,l,f);A=(budget(2,l,f)-2*budget(1,l,f)+C)/2;B=budget(1,l,f)-A-C
    return A,B,C

def fcap(l):
    r=998;D=l*(r-1)
    f=F(ceil(10000*(-budget(r,l,F(0)))/((r-F(r,1500)-D/4)*(r-1)))+1,10000)
    A,B,C=coeff(l,f)
    assert A>0 and 2*A*998+B>0 and budget(998,l,f)>0
    return f

def rmax(l):
    A,B,C=coeff(l,F(0));assert A>0
    r=998
    while budget(r,l,F(0))<=0 or 2*A*r+B<0:r+=1
    assert 2*A*r+B>=0 and budget(r,l,F(0))>0
    return r-1

def band(l,c,N=400):
    f=fcap(l);Xd=c/2+2*E;L=1-Xd-c/2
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
        de=min(F(1,30),sqceil(E+bl*bl)-bl)
        assert 0<=de and E<=2*bl*de+de*de
        A=Xd+de
        O=(bh+H*f)/L; T=(c-bl+H*f)/L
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
        points=[F(0),zc]+[z for z in [c-O,T] if 0<z<zc]
        def base(z):
            o=min(c-z,O)
            return min(c-o,T)+E+2*o+2*k*z+A-1
        v=max(map(base,points))
        out.append((v,[(q,g-bl-A) for q,g in pairs]))
    best=None
    for lam in [F(i,10000) for i in range(0,151,5)]:
        m=max(v+max([F(0)]+[g-lam*q for q,g in gs]) for v,gs in out)
        val=max(F(0),m)*c+lam*f
        if best is None or val<best[0]:best=(val,lam,m)
    return f,rmax(l),best

if __name__=='__main__':
    expected=[
      (179,190,1865,"515545465581/4015766450000000"),
      (190,195,1767,"4191/20000000"),
      (195,200,1727,"339/1000000"),
      (200,202,1688,"987/2500000"),
      (202,204,1674,"91/200000"),
      (204,206,1659,"1283/2500000"),
      (206,208,1645,"11403/20000000"),
      (208,210,1631,"11259/20000000"),
      (210,212,1617,"247/400000")]
    prev=179
    for lo,hi,r0,loss in expected:
        assert lo==prev;prev=hi
        f,r,b=band(F(lo,1000),F(hi,1000))
        assert r==r0 and b[0]==F(loss) and b[0]*(r-1)<1
        print("GLOBAL_BAND",json.dumps(dict(lo=lo,hi=hi,f=str(f),rmax=r,loss=str(b[0]),lam=str(b[1]),m=str(b[2]))),flush=True)
    assert prev==212
    assert rmax(F(212,1000))==1603
    assert coeff(F(212,1000),F(0))==(F(23691,125000),F(-18997191,62500),F(-9404309,125000))
    assert F(762,10000)-F(4675,10000)**2/3==F(1607,480000)>0
    assert all(1-F(38,100)-F(39,100)/s-F(2,100)*max(0,s-3)>=F(39,100) for s in range(2,14))
    assert all(1-F(38,100)-F(39,100)/s-F(2,100)*max(0,s-3)>=F(279,1000) for s in range(14,20))
    assert F(111,1000)**2/(4*F(39,100))<F(1,125)
    print("RANK19_GLOBAL_MASS_PARTIAL",flush=True)

"""V95 exact arithmetic: weighted packed-exchange cap, rank-16 support
thresholds and finite residual parameter bounds. No graph-realization claim."""
from fractions import Fraction as F
import json

c=F(238,1000);X=F(180798,10**6);P=F(229927,10**6)
e=F(1,997);k=F(15,16);B=F(99,1000)
a=1-P-e;C=1-2*c-X-P-e
p2=C+2*a-6*k+1;p1=a*a+C*(2*a-4*k)-(2*k-1)*a
assert X*X>=10*e+F(2,5)*c*c
assert P*P>=28*e+F(7,16)*c*c
assert 2*a+2*B<=4*k and (a+B)**2>4*k*B
assert p2<=0 and p1<=0
small=C*a*a+p2*B*B+p1*B
large=1-(c+X+P+e+2*k*c-B)
assert small>0 and large>0
assert F(3,4)*F(203,750)**2-F(406,1000)*F(203,750)+F(6054,100000)==F(2098,375000)
assert all(F(19,1000)*(s-3)*s+F(33,50)<=F(17,50)*s for s in range(4,19))
print("RANK16_MAX_SUPPORT_AT_LEAST_SIX",json.dumps(dict(small_margin=str(small),large_margin=str(large))),flush=True)

def budget(r,h,D,F0):
    return r*D+D+2*r-r*(h-1)*(h-2)+1-4*h+(r-F(D,4))*F0-F(D*D,2)

def residual(r,h,lo,hi,F0):
    rows=[]
    for D in range(lo,hi+1):
        C0=r*D+D+2*r-r*(h-1)*(h-2)+1-4*h
        upper=(2*D*D-4*C0)//(4*r-D)
        if upper>=F0:rows.append((D,upper))
    return dict(h=h,r=r,minimum_F=F0,D_min=min(D for D,f in rows),
                D_max=max(D for D,f in rows),F_max=max(f for D,f in rows),
                E_max=max(D+f for D,f in rows))

for h,lo,hi,F0,r0,expected in [
    (16,191,244,5,1177,(229,36,234)),
    (17,187,279,2,1393,(273,71,275)),
    (18,183,319,0,1625,(319,108,320))
]:
    out=residual(998,h,lo,hi,F0)
    assert (out["D_max"],out["F_max"],out["E_max"])==expected
    print("RESIDUAL",json.dumps(out),flush=True)
    threshold=F({16:191,17:187,18:183}[h],1000)
    def f(r):return budget(r,h,threshold*(r-1),F0)
    # Exact coefficients of quadratic f(r)=A*r^2+B*r+C.
    C0=f(0);A=(f(2)-2*f(1)+C0)/2;B0=f(1)-A-C0
    assert A>0 and 2*A*r0+B0>0 and f(r0)>0 and f(r0-1)<=0
    print("TAIL",json.dumps(dict(h=h,r0=r0,A=str(A),B=str(B0),C=str(C0),
          margin=str(f(r0)))),flush=True)

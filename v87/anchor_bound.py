"""Exact arithmetic for the balanced two-anchor excess bound.
This checks a necessary inequality, not a graph-realizability test.
"""
from fractions import Fraction as F
import json

def ceil(x):
    return -((-x.numerator)//x.denominator)

def lower(r,h):
    assert 3<=h<r
    t=h-1
    H=t*(t-1)
    d=max(0,r+1-2*t)
    old=max(0,d-H//2)
    if not d:
        return dict(r=r,h=h,old=old,joint=0,combined=old)
    # Minimum of (11-3*x)^2/(H+d*(1-x)) over 0<=x<=1/2.
    x=min(F(1,2),max(F(0),F(6*H-5*d,3*d)))
    f=F(d*d,121)*(11-3*x)**2/(H+d*(1-x))
    # Check the derivative sign at the clamped minimizer.
    derivative=5*d-6*H+3*d*x
    assert (x==0 and derivative>=0) or (x==F(1,2) and derivative<=0) or derivative==0
    q=ceil(f)
    if 13*d<=12*H:
        assert q==ceil(F(361*d*d,242*(2*H+d)))
    return dict(r=r,h=h,d=d,H=H,old=old,joint=q,combined=max(old,q),minimizer=str(x),exact=str(f))

if __name__=="__main__":
    for r in (998,1200,1759):
        tab=[lower(r,h) for h in range(3,r)]
        print(json.dumps(dict(r=r,ranks=len(tab),strictly_improved=sum(x["joint"]>x["old"] for x in tab),
            positive_joint=sum(x["joint"]>0 for x in tab))),flush=True)
    for h in (18,22,30,40,50,100,200,300,413,500):
        print(json.dumps(lower(998,h)),flush=True)
    assert lower(998,40)["joint"]==326
    assert lower(998,40)["old"]==180
    assert lower(998,50)["joint"]==217

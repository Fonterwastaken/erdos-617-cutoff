"""Exact rational adaptive cover for V77C.

Domain: r>=998, h<=21, E=D, 3/5<=D/r<=1.
This verifies the scalar contradiction derived in PROOF.md, not the
original conjecture or the weighted high-support branch.
"""
from fractions import Fraction as F
import json

EPS=F(1,998)

def quad_upper(A,s,c,U,c0):
    assert s>=0 and c>0 and U>=0 and c0>=0
    if U<=c0:
        return A+s*U
    if s<=c*c0:
        return A+s*c0
    if s+c*c0>=2*c*U:
        return A+s*U-c*U*(U-c0)
    return A+(s+c*c0)**2/(4*c)

def uniform_box(dl,dh,tl,th,yl,yh):
    # Domain t<=d and 2*y<=t. Empty boxes may be discarded.
    if tl>dh or 2*yl>th:
        return True,None
    th=min(th,dh)
    dl=max(dl,tl)
    yh=min(yh,th/2)
    tl=max(tl,2*yl)
    if tl>th or dl>dh or yl>yh:
        return True,None
    xlo=max(F(0),tl-yh,tl/2)
    xhi=th-yl
    zhi=max(F(0),dh-1+th)
    clo=max(F(0),min(yl,dl-th))
    chi=min(yh,dh-tl)
    U=th
    c0=xhi+EPS
    c=4*dl-2*zhi-yh
    if c<=0:
        return False,None
    C=dl+(dl-418)*EPS-43*EPS*EPS
    assert C>=0 and chi>=0 and xhi>=0
    A=(4*dh+zhi)*(xhi*dh+chi*th+EPS*(dh-tl)) \
       +zhi*chi*(dh-tl)-4*dl*(C+xlo*xlo+yl*yl)
    s=(4*dh+zhi)*(yh-clo)
    m=quad_upper(A,s,c,U,c0)
    return m<0,m

def uniform_cover():
    stack=[(F(3,5),F(1),F(0),F(1),F(0),F(1,2),0)]
    accepted=discarded=maxdepth=0
    worst=None
    while stack:
        dl,dh,tl,th,yl,yh,depth=stack.pop()
        ok,m=uniform_box(dl,dh,tl,th,yl,yh)
        if ok:
            if m is None:
                discarded+=1
            else:
                accepted+=1
                worst=m if worst is None else max(worst,m)
            maxdepth=max(maxdepth,depth)
            continue
        if depth>42:
            raise RuntimeError("unclosed exact box")
        a=[dl,dh,tl,th,yl,yh]
        widths=[dh-dl,th-tl,yh-yl]
        i=widths.index(max(widths))
        mid=(a[2*i]+a[2*i+1])/2
        left=a[:]; right=a[:]
        left[2*i+1]=mid
        right[2*i]=mid
        stack.extend([(*left,depth+1),(*right,depth+1)])
    assert accepted==44100 and discarded==568 and maxdepth==27
    assert worst==F(-2822199327099,4269449519562752000)
    return dict(accepted=accepted,discarded=discarded,
                maxdepth=maxdepth,largest_upper=str(worst))

def fixed_rank20():
    # The integer checker used by Rank20Certificate.lean.
    worst=None
    count=0
    for t in range(872,980):
        tail=997-t;U=t-17
        for b2 in range(1,t//2+1):
            b1=t-b2;cap=min(b2,tail);q=cap*tail
            c0=b1+1;c=3992-2*t-max(0,U-c0)
            A=(3992+t)*(998*b1+q+tail+cap*U) \
              -3992*(619717+b1*b1+b2*b2+q)
            slope=(3992+t)*(b2-cap)
            m=quad_upper(F(A),F(slope),F(c),F(U),F(c0))
            assert m<0
            worst=m if worst is None else max(worst,m)
            count+=1
    assert count==49950
    return dict(profiles=count,largest_upper=str(worst))

if __name__=="__main__":
    print("FIXED_RANK20",json.dumps(fixed_rank20()))
    print("UNIFORM_COVER",json.dumps(uniform_cover()))

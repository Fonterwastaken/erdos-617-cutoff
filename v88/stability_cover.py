"""V88 exact rational coverage with the foreign-colour stability surplus.
Brouwer is an explicit mathematical dependency; not a full Lean graph proof.
"""
from fractions import Fraction as F
import json
EPS=F(1,998)
def quad_upper(A,s,c,U,c0):
    assert s>=0 and c>0 and U>=0 and c0>=0
    if U<=c0: return A+s*U
    if s<=c*c0: return A+s*c0
    if s+c*c0>=2*c*U: return A+s*U-c*U*(U-c0)
    return A+(s+c*c0)**2/(4*c)
def box(dl,dh,tl,th,yl,yh,H,mode):
    if tl>dh or 2*yl>th: return True,None
    th=min(th,dh); dl=max(dl,tl); yh=min(yh,th/2); tl=max(tl,2*yl)
    if tl>th or dl>dh or yl>yh: return True,None
    xlo=max(F(0),tl-yh,tl/2); xhi=th-yl
    zhi=max(F(0),dh-1+th)
    clo=max(F(0),min(yl,dl-th)); chi=min(yh,dh-tl)
    U=th; c0=xhi+EPS; c=4*dl-2*zhi-yh
    if c<=0:return False,None
    if mode=='brouwer': C=dl+(dl+2-(H-1)*(H-2))*EPS-(4*H-1)*EPS**2
    elif mode=='elementary': C=dl+(dl+2-H*(H-2))*EPS-(1+3*H)*EPS**2
    else: raise ValueError(mode)
    if C<0: return False,None
    A=(4*dh+zhi)*(xhi*dh+chi*th+EPS*(dh-tl))+zhi*chi*(dh-tl)-4*dl*(C+xlo*xlo+yl*yl)
    coef=(4*dh+zhi)*yh-4*min(dl*(1-dl),dh*(1-dh))+4*dh*F(H,999-H)
    A+=max(F(0),coef)*(1-dl)
    s=(4*dh+zhi)*(yh-clo)
    m=quad_upper(A,s,c,U,c0)
    return m<0,m
def cover(low,high,H,mode,limit=36):
    stack=[(low,high,F(0),high,F(0),high/2,0)]
    accepted=empty=depthmax=0;worst=None
    while stack:
        dl,dh,tl,th,yl,yh,depth=stack.pop()
        ok,m=box(dl,dh,tl,th,yl,yh,H,mode)
        if ok:
            if m is None:empty+=1
            else:
                accepted+=1;worst=m if worst is None else max(worst,m)
            depthmax=max(depthmax,depth);continue
        if depth>=limit: return dict(ok=False,H=H,low=str(low),high=str(high),mode=mode,accepted=accepted,empty=empty,unclosed=[str(x) for x in (dl,dh,tl,th,yl,yh)],upper=str(m))
        a=[dl,dh,tl,th,yl,yh];widths=[dh-dl,th-tl,yh-yl];i=widths.index(max(widths));mid=(a[2*i]+a[2*i+1])/2
        l=a[:];q=a[:];l[2*i+1]=mid;q[2*i]=mid
        stack.extend([(*l,depth+1),(*q,depth+1)])
    return dict(ok=True,H=H,low=str(low),high=str(high),mode=mode,accepted=accepted,empty=empty,depth=depthmax,largest_upper=str(worst))


def low_rank():
    # V83 shared occupancy plus the V82B rank-dependent transversal.
    # c=.15 bounds D/R and X is rounded UP.
    c=F(3,20);X=F(136617,500000)
    assert c*c+F(52,997)<=X*X
    assert 3*c+2*X+F(1,997)<1
    # If D/R>c, then D/r>c*(1-1/r)>=c*997/998>.149.
    assert c*F(997,998)>F(149,1000)
    return dict(c=str(c),X=str(X),margin=str(1-3*c-2*X-F(1,997)))

if __name__=="__main__":
    cases=[
      (13,"149/1000","9/50","brouwer",76,1,9,"-27999617659/99600400000000"),
      (14,"9/50","41/200","brouwer",88,1,9,"-154037329/31872128000000"),
      (15,"41/200","49/200","brouwer",232,4,12,"-43355363/3187212800000"),
      (16,"49/200","7/25","brouwer",188,2,11,"-19572413/498002000000"),
      (17,"7/25","8/25","brouwer",386,2,13,"-72403/4980020000"),
      (18,"8/25","9/25","brouwer",812,7,14,"-14645027/996004000000"),
      (19,"19/50","21/50","brouwer",442,4,12,"-185030773/3984016000000"),
      (20,"21/50","47/100","brouwer",1415,8,15,"-11914990681/1019908096000000"),
      (21,"47/100","51/100","brouwer",3267,15,17,"-285579779/509954048000000"),
      (22,"27/50","14/25","brouwer",3894,20,16,"-17612091/10199080960000"),
      (22,"14/25","3/5","brouwer",2874,31,16,"-34450831/63744256000000"),
      (22,"3/5","1","brouwer",160028,2086,28,"-1117556449/6377281342668800"),
      (23,"33/50","7/10","brouwer",59496,294,22,"-1028531843236186837/2959291649929039052800000"),
      (21,"51/100","14/25","elementary",2532,23,16,"-527032981/127488512000000"),
      (22,"3/5","4/5","elementary",53390,387,26,"-142601/254977024000"),
    ]
    for H,lo,hi,mode,n,e,depth,worst in cases:
        got=cover(F(lo),F(hi),H,mode)
        assert got==dict(ok=True,H=H,low=lo,high=hi,mode=mode,accepted=n,empty=e,depth=depth,largest_upper=worst),got
        print(json.dumps(got),flush=True)
    print("LOW_RANK",json.dumps(low_rank()),flush=True)

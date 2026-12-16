"""V78/V79 exact rational coverage; no floating-point arithmetic.
Proof of interval bounds and scope in PROOF.md.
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
def box(dl,dh,tl,th,yl,yh,H):
    if tl>dh or 2*yl>th: return True,None
    th=min(th,dh); dl=max(dl,tl); yh=min(yh,th/2); tl=max(tl,2*yl)
    if tl>th or dl>dh or yl>yh: return True,None
    xlo=max(F(0),tl-yh,tl/2); xhi=th-yl
    zhi=max(F(0),dh-1+th)
    clo=max(F(0),min(yl,dl-th)); chi=min(yh,dh-tl)
    U=th; c0=xhi+EPS; c=4*dl-2*zhi-yh
    if c<=0:return False,None
    C=dl+(dl+2-H*(H-1))*EPS-(1+2*H)*EPS**2
    if C<0: return False,None
    A=(4*dh+zhi)*(xhi*dh+chi*th+EPS*(dh-tl))+zhi*chi*(dh-tl)-4*dl*(C+xlo*xlo+yl*yl)
    coef=(4*dh+zhi)*yh-4*min(dl*(1-dl),dh*(1-dh))+4*dh*F(H,999-H)
    A+=max(F(0),coef)*(1-dl)
    s=(4*dh+zhi)*(yh-clo)
    m=quad_upper(A,s,c,U,c0)
    return m<0,m
def cover(low,high,H,limit=36):
    stack=[(low,high,F(0),high,F(0),high/2,0)]
    accepted=empty=depthmax=0;worst=None
    while stack:
        dl,dh,tl,th,yl,yh,depth=stack.pop()
        ok,m=box(dl,dh,tl,th,yl,yh,H)
        if ok:
            if m is None:empty+=1
            else:
                accepted+=1;worst=m if worst is None else max(worst,m)
            depthmax=max(depthmax,depth);continue
        if depth>=limit: return dict(ok=False,H=H,low=str(low),high=str(high),accepted=accepted,empty=empty,unclosed=[str(x) for x in (dl,dh,tl,th,yl,yh)],upper=str(m))
        a=[dl,dh,tl,th,yl,yh];widths=[dh-dl,th-tl,yh-yl];i=widths.index(max(widths));mid=(a[2*i]+a[2*i+1])/2
        l=a[:];q=a[:];l[2*i+1]=mid;q[2*i]=mid
        stack.extend([(*l,depth+1),(*q,depth+1)])
    return dict(ok=True,H=H,low=str(low),high=str(high),accepted=accepted,empty=empty,depth=depthmax,largest_upper=str(worst))

def residual():
    # A support multigraph, not a graph realization of a coloured core.
    r=998;h=22;D=998;E=D;F_=0
    b=[578,399]+[1]*20
    a=[998,958]+[2]*20
    assert sum(b)==D-1 and sum(a)==2*D+F_
    assert all(bi+1<=ai<=D for bi,ai in zip(b,a))
    # 958 edges on {0,1}; two edges on {0,i} for each i>=2.
    # Proper nonempty subsets have internal edges <= total deficit:
    # without 0 there are no edges; with 0 but not 1, 2k<=578+k;
    # with both, 958+2k<=977+k whenever k<=19.
    assert 958+2*19==977+19
    assert 2*20<=578+20
    P=sum(bi*ai for bi,ai in zip(b,a));Q=sum(bi*bi for bi in b)
    C0=r*D+D+2*r-1-r*h*(h-1)-2*h
    Z=max(0,D-r+b[0]+b[1]);u=max(0,a[0]+a[1]-D-F_);g=max(0,u-b[0]-1)
    left=4*D*(C0+Q);right=(4*D+Z)*P-u*g*(4*D-2*Z-g)
    assert right-left==47065512
    return dict(r=r,h=h,D=D,E=E,deficits=b,incidences=a,P=P,Q=Q,left=left,right=right,slack=right-left)

if __name__=='__main__':
    cases=[(21,'3/5','1',157876,2055,28,'-81821509/4255872502988800'),
           (21,'11/20','3/5',4463,23,17,'-2281616823/101174883123200'),
           (20,'47/100','11/20',3746,33,19,'-354871/2039816192000'),
           (19,'21/50','47/100',1406,8,15,'-1240592607/509954048000000'),
           (18,'9/25','21/50',1968,20,17,'-78119919/254977024000000'),
           (22,'33/50','7/10',58374,277,22,'-204454556593/1044385890304000000')]
    for H,lo,hi,n,e,depth,worst in cases:
        result=cover(F(lo),F(hi),H)
        assert result==dict(ok=True,H=H,low=lo,high=hi,accepted=n,empty=e,depth=depth,largest_upper=worst),result
        print(json.dumps(result),flush=True)
    print("RESIDUAL",json.dumps(residual()),flush=True)

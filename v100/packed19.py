"""V100 exact rational rank-19 interval certificate.
Each interval is a necessary-condition exclusion, not a graph-realizability test."""
from fractions import Fraction as F
import json
EPS=F(1,998)
def quad_upper(A,s,U,c0):
    if U<=c0:return A+s*U
    if s<=c0:return A+s*c0
    if s+c0>=2*U:return A+s*U-U*(U-c0)
    return A+(s+c0)**2/4

def box(dl,dh,tl,th,yl,yh,H,f0):
    if tl>dh or 2*yl>th:return True,None
    th=min(th,dh); dl=max(dl,tl); yh=min(yh,th/2); tl=max(tl,2*yl)
    if tl>th or dl>dh or yl>yh:return True,None
    xlo=max(F(0),tl-yh,tl/2); xhi=th-yl
    clo=max(F(0),min(yl,dl-th)); chi=min(yh,dh-tl)
    C=dl+(dl+2-(H-1)*(H-2))*EPS-(4*H-1)*EPS**2
    A=xhi*dh+chi*th+EPS*(dh-tl)-C-xlo*xlo-yl*yl-(1-F(1,1500)-yh)*f0
    s=yh-clo
    m=quad_upper(A,s,th,xhi+EPS)
    return m<0,m

def cover(low,high,H,f0,limit=39):
    stack=[(low,high,F(0),high,F(0),high/2,0)]
    accepted=empty=depthmax=0;worst=None
    while stack:
        dl,dh,tl,th,yl,yh,depth=stack.pop()
        ok,m=box(dl,dh,tl,th,yl,yh,H,f0)
        if ok:
            if m is None:empty+=1
            else:
                accepted+=1;worst=m if worst is None else max(worst,m)
            depthmax=max(depthmax,depth);continue
        if depth>=limit:return dict(ok=False,H=H,low=str(low),high=str(high),f0=str(f0),accepted=accepted,empty=empty,unclosed=[str(x) for x in (dl,dh,tl,th,yl,yh)],upper=str(m))
        a=[dl,dh,tl,th,yl,yh];widths=[dh-dl,th-tl,yh-yl];i=widths.index(max(widths));mid=(a[2*i]+a[2*i+1])/2
        l=a[:];q=a[:];l[2*i+1]=mid;q[2*i]=mid
        stack.extend([(*l,depth+1),(*q,depth+1)])
    return dict(ok=True,H=H,low=str(low),high=str(high),f0=str(f0),accepted=accepted,empty=empty,depth=depthmax,largest_upper=str(worst))

if __name__=="__main__":
    ans=cover(F(351,1000),F(38,100),19,F(0))
    assert ans==dict(ok=True,H=19,low="351/1000",high="19/50",f0="0",accepted=26885,empty=21,depth=28,largest_upper="-1275553/50995404800000"),ans
    print("RANK19_HIGH",json.dumps(ans),flush=True)

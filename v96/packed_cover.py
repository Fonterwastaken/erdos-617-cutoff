"""V96 exact rational interval and finite-ratio certificates.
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
    A=xhi*dh+chi*th+EPS*(dh-tl)-C-xlo*xlo-yl*yl-(1-yh)*f0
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

def six_support():
    h=16;c=F(226,1000);X=F(1906,10000);P=F(248,1000);B=F(93,1000);e=F(1,997);k=F(15,16)
    assert X*X>=15*e+F(5,12)*c*c
    qs=[1000000]
    for m in range(2,11):
        rho=max(c*c/4,(m-1)*e+(c-(h+1)*e)**2/4)
        z=10**6*(1-rho/(P*P*F(qs[-1],10**6)))
        qs.append(z.numerator//z.denominator)
    assert qs==[1000000,792387,734873,691932,649244,601064,541954,461904,333344,27314]
    a=1-P-e;C=1-2*c-X-P-e;p2=C+2*a-6*k+1;p1=a*a+C*(2*a-4*k)-(2*k-1)*a
    assert 2*a+2*B<=4*k and (a+B)**2>4*k*B and p2<=0 and p1<=0
    small=C*a*a+p2*B*B+p1*B;large=1-(c+X+P+e+2*k*c-B)
    assert small>0 and large>0
    print("SIX_SUPPORT",json.dumps(dict(qs=qs,small=str(small),large=str(large))),flush=True)

if __name__=="__main__":
    for H,lo,hi,f0,n,empty,depth,margin in [
        (16,F(225,1000),F(237,1000),F(5,1176),1875,5,17,"-100137708581/299852980224000000"),
        (17,F(267,1000),F(28,100),F(2,1392),1208,4,15,"-2411413/3466093920000"),
        (18,F(306,1000),F(32,100),F(0),14235,13,24,"-24623/796803200000"),
    ]:
        ans=cover(lo,hi,H,f0)
        assert ans==dict(ok=True,H=H,low=str(lo),high=str(hi),f0=str(f0),accepted=n,empty=empty,depth=depth,largest_upper=margin),ans
        print("COVER",json.dumps(ans),flush=True)
    six_support()
    ans=cover(F(222,1000),F(225,1000),16,F(6,1176))
    assert ans==dict(ok=True,H=16,low="111/500",high="9/40",f0="1/196",accepted=220630,empty=7,depth=34,largest_upper="-11864153423/131007766079733760000"),ans
    print("COVER",json.dumps(ans),flush=True)
    for h,lo,hi,f0,expected in [(16,191,221,6,(221,36,232)),(17,187,266,2,(266,71,273)),(18,183,305,0,(305,108,317))]:
        rows=[]
        for D in range(lo,hi+1):
            C0=998*D+D+1996-998*(h-1)*(h-2)+1-4*h
            up=(2*D*D-4*C0)//(3992-D)
            if up>=f0:rows.append((D,up))
        assert (max(d for d,f in rows),max(f for d,f in rows),max(d+f for d,f in rows))==expected
        print("RESIDUAL",json.dumps(dict(h=h,Dmax=expected[0],Fmax=expected[1],Emax=expected[2])),flush=True)
    def J(r):
        D=F(191,1000)*(r-1)
        return r*D+D+2*r-210*r+1-64+(r-D/4)*6-D*D/2
    A=F(345519,2000000);B=F(-202250019,1000000);C=F(-125845481,2000000)
    assert all(J(r)==A*r*r+B*r+C for r in [0,1,2,1171,1172])
    assert A>0 and 2*A*1172+B>0 and J(1172)>0 and J(1171)<=0
    print("TAIL16",json.dumps(dict(r0=1172,margin=str(J(1172)))),flush=True)

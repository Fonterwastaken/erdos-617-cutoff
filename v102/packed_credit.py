"""V102 partial exchange credits for ranks 20, 21, 22.
Each interval is a necessary-condition exclusion, not a graph-realizability test."""
from fractions import Fraction as F
import json
EPS=F(1,998)
G=F(22,25)
LOSS=F(1,500)
BASE=F(0)
def quad_upper(A,s,U,c0):
    if U<=c0:return A+s*U
    if s<=G*c0:return A+s*c0
    if s+G*c0>=2*G*U:return A+s*U-G*U*(U-c0)
    return A+(s+G*c0)**2/(4*G)

def box(dl,dh,tl,th,yl,yh,H,f0):
    if tl>dh or 2*yl>th:return True,None
    th=min(th,dh); dl=max(dl,tl); yh=min(yh,th/2); tl=max(tl,2*yl)
    if tl>th or dl>dh or yl>yh:return True,None
    xlo=max(F(0),tl-yh,tl/2); xhi=th-yl
    clo=max(F(0),min(yl,dl-th)); chi=min(yh,dh-tl)
    C=dl+(dl+2-(H-1)*(H-2))*EPS-(4*H-1)*EPS**2
    A=xhi*dh+chi*th+EPS*(dh-tl)-C+BASE*dh-xlo*xlo-yl*yl-(1-LOSS-yh)*f0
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
    for H,dc,ec,C,B,eta,loss,base,low,n,empty,depth,margin in [
        (20,".42",".45",".021",".342",".98",".002","0",".401",59183,17,30,"-9531623/13054823628800000"),
        (21,".47",".53",".022",".380",".88",".015","0",".458",24688,8,25,"-1028104659/13054823628800000"),
        (22,".54",".67",".023",".431",".74",".071","441/26800",".535",90226,5,28,"-1522089209/699738546503680000")
    ]:
        dc,ec,C,B,G,LOSS,BASE,low=map(F,(dc,ec,C,B,eta,loss,base,low))
        a=1-C
        assert a-F(5,4)*dc>0
        assert a*ec-B-(1-a-F(5,4)*ec)**2/3>0
        assert F(H,998)<=C
        assert F((H-1)*(H-2)-1,998)+max(0,2*dc-1)*dc/4<=B
        delta=ec+dc-1
        assert BASE==max(0,delta)**2/(4*ec)
        assert dc+max(0,delta)<=2*ec
        # Chord bound on the loss for the retained gain g0<=dc/2.
        assert (max(0,delta+dc/2)**2-max(0,delta)**2)/(4*ec)<=(1-G)*dc/2
        for s in range(3,H+1):
            L=1-dc-ec/s-C*(s-3)
            z=max(0,ec-L)
            assert z*z/(4*ec)<=LOSS*(s-2)
        assert 1-LOSS-dc/2>0
        ans=cover(low,dc,H,F(0),limit=39)
        assert ans==dict(ok=True,H=H,low=str(low),high=str(dc),f0="0",accepted=n,empty=empty,depth=depth,largest_upper=margin),ans
        print("PACKED_CREDIT",json.dumps(ans),flush=True)

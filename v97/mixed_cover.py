"""V97 exact arithmetic for mixed-payment bands.
All band limits and recurrence inequalities are rational.
This is not a graph-realizability checker or an original-statement Lean proof.
"""
from fractions import Fraction as F
import json

EPS=F(1,997)
rows={
 16:[("191/1000","223/1000","47/1250","2863/10000","2799/10000")],
 17:[("187/1000","57/250","29/400","369/1250","2889/10000"),
     ("57/250","1/4","97/2500","3099/10000","3039/10000"),
     ("1/4","261/1000","211/10000","127/400","3117/10000"),
     ("261/1000","267/1000","31/2500","1609/5000","79/250"),
     ("267/1000","67/250","77/10000","129/400","3167/10000")],
 18:[("183/1000","197/1000","219/2000","141/500","1377/5000"),
     ("197/1000","41/200","979/10000","1433/5000","1401/5000"),
     ("41/200","21/100","457/5000","181/625","177/625"),
     ("21/100","213/1000","873/10000","1457/5000","2851/10000"),
     ("213/1000","43/200","849/10000","1463/5000","2863/10000"),
     ("43/200","27/125","833/10000","733/2500","2869/10000"),
     ("27/125","217/1000","33/400","1469/5000","23/80")]
}

def ratios(h,c,X,n):
    q=1000000; qs=[q]
    for m in range(2,n+1):
        rho=max(c*c/4,(m-1)*EPS+(c-(h+1)*EPS)**2/4)
        y=10**6*(1-rho/(X*X*F(q,10**6)))
        qnext=y.numerator//y.denominator
        assert 0<qnext<=10**6
        assert rho<=X*X*F(q,10**6)*(1-F(qnext,10**6))
        q=qnext;qs.append(q)
    return qs

def budget(r,h,l,f):
    D=l*(r-1);F0=f*(r-1)
    return r*D+D+2*r-r*(h-1)*(h-2)+1-4*h+(r-D/4)*F0-D*D/2

def check(h,l,c,f,X,P):
    assert 0<l<c and c<=F(32,100) and 0<f<=c
    qx=ratios(h,c,X,h); qp=ratios(h,c,P,h-1)
    C0=budget(0,h,l,f)
    Q=(budget(2,h,l,f)-2*budget(1,h,l,f)+C0)/2
    W=budget(1,h,l,f)-Q-C0
    assert Q>0 and 2*Q*998+W>0 and budget(998,h,l,f)>0
    k=1-F(1,h);Xd=c/2+2*EPS;H=X-Xd
    L=1-Xd-c/2;A=Xd+F(1,30)
    B=X+P-A-L*c+H*f;D=2*c+EPS+A-1
    assert EPS<=F(1,30)**2
    assert H>=0 and 0<=L<=1 and 2*k>=1 and B>=0
    m1=-(D+B+(2*k-1+L)*f)
    m2=-(D+(2*k-1)*c+L*f+B*f/c)
    assert m1>0 and m2>0
    return dict(h=h,lo=str(l),hi=str(c),f=str(f),X=str(X),P=str(P),
      ratio_X=qx[-1],ratio_P=qp[-1],small_margin=str(m1),large_margin=str(m2),
      budget_margin=str(budget(998,h,l,f)),quadratic=str(Q),derivative=str(2*Q*998+W))

if __name__=="__main__":
    for h,data in rows.items():
        prev=F({16:191,17:187,18:183}[h],1000)
        for row in data:
            l,c,f,X,P=map(F,row)
            assert l==prev
            print("BAND",json.dumps(check(h,l,c,f,X,P)),flush=True)
            prev=c
        assert prev==F({16:223,17:268,18:217}[h],1000)
    assert F(222,1000)*F(998,997)<F(223,1000)
    assert F(267,1000)*F(998,997)<F(268,1000)
    print("RANK16_RANK17_NO_GAP",flush=True)
    print("RANK18_LOWER_D_AT_998",int(F(217,1000)*997)+1,flush=True)

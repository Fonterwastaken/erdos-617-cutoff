"""V93: exact finite-size independent-transversal and payment certificates.
Graph deductions in PROOF.md; no graph-realizability claim.
"""
from fractions import Fraction as F
import json

EPS=F(1,997)
SCALE=10**6
rows=[
 (15,"393/2000","13173/50000","12827/50000","17/200"),
 (16,"191/1000","266373/1000000","32439/125000","39/500"),
 (17,"187/1000","33779/125000","263459/1000000","3/40"),
 (18,"183/1000","137063/500000","133719/500000","73/1000"),
 (19,"179/1000","278053/1000000","5429/20000","7/100"),
 (20,"7/40","282013/1000000","275493/1000000","17/250"),
 (21,"43/250","143239/500000","5601/20000","69/1000"),
 (22,"21/125","145239/500000","28413/100000","33/500"),
 (23,"41/250","294507/1000000","288237/1000000","63/1000"),
 (30,"139/1000","162177/500000","31861/100000","53/1000"),
 (40,"13/125","73559/200000","181339/500000","1/25"),
]

def ratio_certificate(h,c,X,n):
    qs=[SCALE]
    for m in range(2,n+1):
        rho=max(c*c/4,(m-1)*EPS+(c-(h+1)*EPS)**2/4)
        q=F(qs[-1],SCALE)
        bound=SCALE*(1-rho/(X*X*q))
        qnext=bound.numerator//bound.denominator
        assert 0<qnext<=SCALE
        assert rho<=X*X*q*(1-F(qnext,SCALE))
        qs.append(qnext)
    return qs

def check(h,c,X,P,B):
    qx=ratio_certificate(h,c,X,h)
    qp=ratio_certificate(h,c,P,h-1)
    k=1-F(1,h)
    a=1-P-EPS
    C=1-2*c-X-P-EPS
    p2=C+2*a-6*k+1
    p1=a*a+C*(2*a-4*k)-(2*k-1)*a
    p0=C*a*a
    assert 2*k>=1 and B>=0
    assert 2*a+2*B<=4*k
    den=(a+B)**2-4*k*B
    assert den>0
    assert p2<=0 and p1<=0
    small=p0+p2*B*B+p1*B
    large=1-(c+X+P+EPS+2*k*c-B)
    assert small>0 and large>0
    return dict(h=h,c=str(c),X=str(X),P=str(P),B=str(B),
                last_ratio_X=qx[-1],last_ratio_P=qp[-1],
                small_polynomial_margin=str(small),large_margin=str(large),
                minimum_D_at_998=int(997*c)+1)

if __name__=="__main__":
    for h,*v in rows:
        print(json.dumps(check(h,*map(F,v))),flush=True)
    h,c,X,P,B=15,F(393,2000),F(13173,50000),F(12827,50000),F(17,200)
    assert ratio_certificate(h,c,X,h)==[1000000,860929,830203,806513,782912,757911,730860,701127,667842,629650,584237,527186,448609,319817,722]
    assert ratio_certificate(h,c,P,h-1)==[1000000,853325,819323,793224,767207,739448,709057,675093,636171,589955,532000,452370,322282,1434]
    assert c*F(997,998)-F(49,250)==F(121,399200)>0
    print("RANK15_NO_GAP",flush=True)

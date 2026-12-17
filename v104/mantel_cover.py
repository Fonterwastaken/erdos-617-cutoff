"""V104 exact outward interval verifier for rank 20 and F<=3.
All coordinates are real numbers enclosed by closed integer-grid intervals.
No graph-realizability claim or floating-point arithmetic.
"""
from math import isqrt
import json
N=1000000
E=(N+996)//997
C=402000
K=3
LAM=300000
SLOPE=166
X=(C+1)//2+2*E
L=N-X-(C+1)//2
F=K*E

def ceildiv(a,b):return -((-a)//b)
def csqrt(a):
    n=isqrt(a);return n+(n*n<a)
def threshold(s):
    return csqrt(s*(s-1)//2*E*N+ceildiv((s-1)*C*C,2*s))
Ys={s:max(X,threshold(s)) for s in range(3,min(20,K+2)+1)}
H=max(ceildiv(y-X,s-2) for s,y in Ys.items())
RHO=max(ceildiv(threshold(min(19,q+2)),q) for q in range(1,K+1))
assert LAM*K*N + 1276*SLOPE*C < N*N
assert C%2==0 and E*N<=ceildiv(N,30)**2 and L>0

def box(a):
    bl,bh,ol,oh,ul,uh,vl,vh=a
    for _ in range(2):
        # OUTWARD rounding, including when coordinates are not grid points.
        bl=max(bl,(L*ol-H*F)//N)
        oh=min(oh,ceildiv(bh*N+H*F,L),C-ul-2*vl,C+2*F-ul-3*vl)
        uh=min(uh,C-ol-2*vl,C+2*F-ol-3*vl)
        vh=min(vh,ceildiv(C-ol-ul,2),ceildiv(C+2*F-ol-ul,3))
        if bl>bh or ol>oh or ul>uh or vl>vh:return 0,0,None
    zl=ul+vl;zh=min(uh+vh,C-ol-vl,C+2*F-ol-2*vl)
    if zh<zl:return 0,0,None
    mid=max(bl,min(bh,C//2));Xj=min((C+1)//2,csqrt(mid*(C-mid)))+2*E
    de=min(ceildiv(N,30),csqrt(E*N+bl*bl)-bl)
    assert 2*bl*de+de*de>=E*N
    sender=min(C-ol,ceildiv((C-bl)*N+H*F,L))
    w=min(vh,ceildiv(C-ol-ul,4),ceildiv(5*(C-ol-ul-2*vl+F),7))
    p=(bh+de)*w
    ML=(N-E+bl)*zl-p-RHO*F
    if ML>0 and 5*ML*ML>bh*N*(5*ML+19*zh*zh):return 0,0,None
    if 10*ML-19*zh*zh>10*bh*N:return 0,0,None
    Q=min(F,K*zh)
    Hj=max(ceildiv(y-Xj,s-2) for s,y in Ys.items())
    A=(sender+Xj)*uh+(sender+X)*vh
    B=Xj*(C-ol)+(sender+X)*vh
    cost0=min(A+max(0,Hj-LAM)*Q,B+max(0,sender+Hj-LAM)*Q)
    cost1=min(A+max(0,Hj+RHO-LAM)*Q,B+max(0,sender+Hj+RHO-LAM)*Q)
    assert E+2*oh-N-bl<0
    val=min(cost0+(oh-bl)*N,cost1+p+(E+2*oh-N-bl)*zl+ceildiv(19*zh*zh,10))
    score=sender+X+de+E+2*oh-N+ceildiv(19*zh,10)
    val=min(val,max(score*zl,score*zh)+max(0,H+RHO-LAM)*Q)
    if val<=bl*SLOPE:return 1,val,None
    return 2,val,(bl,bh,ol,oh,ul,uh,vl,vh)

def check():
    stack=[(N//1276,C,0,C,0,C,0,ceildiv(C+2*F,3))]
    n=empty=accepted=0;worst=-10**30
    while stack:
        a=stack.pop();n+=1;res,v,b=box(a)
        if res==0:empty+=1
        elif res==1:accepted+=1;worst=max(worst,v)
        else:
            widths=[b[2*i+1]-b[2*i] for i in range(4)]
            i=max(range(4),key=widths.__getitem__)
            assert widths[i]>1 and n<5000000,(b,v)
            mid=(b[2*i]+b[2*i+1])//2;l=list(b);r=list(b);l[2*i+1]=mid;r[2*i]=mid
            stack.extend([tuple(l),tuple(r)])
    return dict(ok=True,n=n,accepted=accepted,empty=empty,worst=worst)

if __name__=='__main__':
    out=check()
    assert out==dict(ok=True,n=356861,accepted=174411,empty=4020,worst=65282372),out
    print("RANK20_F_LE_3_EXCLUDED",json.dumps(out),flush=True)

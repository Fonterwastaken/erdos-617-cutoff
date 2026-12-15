from fractions import Fraction as F
from math import isqrt
E=F(1,998); ep=E+E*E; SCALE=10**9
def root(x):
    z=x*SCALE*SCALE; n=isqrt(z.numerator//z.denominator)
    return n+int(F(n*n,SCALE*SCALE)<x)
def data(K,A,Q):
    B=(A-Q+2)*E; J=min(K-1,2*Q-2)
    def lim(j): return min(F(j-1,2*j)*B*B+ep*j*(j-1)/2,B*B+4*(j-1)*ep)
    return B,J,[root(lim(Q)),root(B*B/4+ep),root(lim(J)),root(B*B/12+3*ep/4)]
def check(K,A,Q,segments):
    B,J,ints=data(K,A,Q); X,p,P,p3=[F(i,SCALE) for i in ints]; t=(1-E-P)/2
    lim=lambda j:min(F(j-1,2*j)*B*B+ep*j*(j-1)/2,B*B+4*(j-1)*ep)
    assert X*X>=lim(Q) and P*P>=lim(J) and p*p>=B*B/4+ep and p3*p3>=B*B/12+3*ep/4
    assert 0<=X<1 and 2*(1-X)>=B
    def tau(o): return t-o+(o*(1-X)-o*o/2)/2
    def beta(o):return B-o+X
    def M(o):
        s=B-o;c=A*E-o
        return min((X+s/2)*s,p*c+s*s/2,p3*c+s*s/2+max(0,E+B/2-p3)**2)
    margins=[]
    for i in range(segments):
        lo=B*i/segments;hi=B*(i+1)/segments
        th=tau(hi);be=beta(lo)
        N=(th*th-max(0,be-th)**2)/2
        assert th>0 and N>M(lo),(K,Q,i,float(N-M(lo)))
        margins.append(N-M(lo))
    return ints,min(margins)
assert F(221)-F(221**2,4*999)>208+F(63,999)
assert F(223)-F(223**2,4*999)>210
for K,A in [(16,220),(15,222)]:
    for seg in (64,256):
        m=[]
        for Q in range(2,K+1):
            ints,mar=check(K,A,Q,seg);m.append(mar)
            print("EXACT",K,A,Q,seg,*ints,float(mar))
        print("PASS",K,A,seg*(K-1),"intervals", "MIN",min(m),float(min(m)))

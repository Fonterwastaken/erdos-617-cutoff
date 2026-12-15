from fractions import Fraction as F
from random import Random
from itertools import product
rng=Random(617)
# exact lattice envelope: endpoint differences and concavity.
for _ in range(5000):
    r=rng.randint(999,5000);rho=F(1,r);eps=F(1,999)
    z=F(rng.randint(0,800),1000);p=F(rng.randint(1,int((1-z)*500)),1000)
    if p<eps/2:continue
    a=2*p-rho;b=2*p
    fun=lambda h:h*(1-z-rho/2-h/2)
    assert fun(b)-fun(a)==rho*(1-z-2*p)>=0
    j=int(2*p/rho);h=j*rho
    assert a<h<=b and fun(h)>=fun(a)==(2*p-rho)*(1-z-p)
# exact identity for shifted double bound and monotone gap.
for _ in range(5000):
    rho=F(1,rng.randint(999,5000));eps=F(1,999)
    a=F(rng.randint(3,100),1000);w=a+eps*eps/(a-eps)
    f=lambda t:(w-t)**2-(a-t)**2-t*t
    assert f(rho)>=f(eps)>0
    di=F(rng.randint(1,100),1000);dj=F(rng.randint(1,100),1000)
    x=F(rng.randint(0,100),100);y=F(rng.randint(0,100),100)
    assert di*dj-rho*(di+dj)+rho*rho+rho*(x+y)-x*y==(di-rho)*(dj-rho)+rho*rho-(x-rho)*(y-rho)
for r in range(4,2000):
    for f in [int(F(2*(r+1),5)),int(F(2*(r+1),5))+1]:
        if 5*f>2*(r+1):assert f+(f+1)//2>r-f+1
assert 5*401>2*1000
assert F(999-411,999)<F(3,5)
print("PASS: 10000 exact scalar checks and integer deletion thresholds")

from fractions import Fraction as F
from random import Random
from math import isqrt
r=3803
assert all(r%i for i in range(2,isqrt(r)+1))
rho=F(1,r)
for n in range(2,31):
    ordered=n*r*r+r*n*(n-1)
    phi=2*n-rho*rho*ordered
    assert phi==n-rho*n*(n-1)
    I=rho*n*(n-1)
    B=rho*(n*n-1)-rho*(n-1)
    assert I==B
    assert F(57,100)*rho*(n*n-1)-rho*(n-1)<I
rng=Random(617)
for _ in range(500):
    p,k,mu,a,T,v,c,C,S=[F(rng.randrange(-1000,1001),100) for _ in range(9)]
    for b in (0,1):
        orig=p-k+mu*mu+rho*(T*T-k)-v-2*b*(mu*(1-rho*T)+rho*c)
        plus=p+1-a*a-2*C-(k+1)+(mu-a)**2+rho*((T+1)**2-(k+1))-v-2*b*((mu-a)*(1-rho*(T+1))+rho*c)-2*S
        gain=2*(C+S-rho*T+mu*a-b*(rho*mu+a*(1-rho*(T+1))))
        assert plus==orig-gain
print("PASS: 29 exact affine rank equalities; 1000 reserve identities. Not a global cutoff certificate.")

from fractions import Fraction as F
from random import Random
from itertools import product
rng=Random(617)
for _ in range(300):
    rho=F(1,rng.randint(999,3000)); K=rng.randint(3,25); n=rng.randint(1,6)
    q=[F(rng.randint(0,10),10) for i in range(n)]
    a=[F(rng.randint(0,10),100) for i in range(n)]
    d=F(rng.randint(-10,10),10)
    T=K+sum(q); mu=d-sum(x*y for x,y in zip(q,a)); c=sum(x*(1-x)*y for x,y in zip(q,a)); v=sum(x*x*(y*y+rho) for x,y in zip(q,a))
    E=[F(0)]*3
    for X in product((0,1),repeat=n):
        p=F(1)
        for x,y in zip(X,q):p*=y if x else 1-y
        J=K+sum(X); D=d-sum(x*y for x,y in zip(X,a))
        E[0]+=p*(D*D+rho*J*(J-1)-sum(x*y*y for x,y in zip(X,a)))
        E[1]+=p*(1-rho*J)*D
        E[2]+=p*(-rho*(J-1)*D)
    assert E[0]==mu*mu+rho*(T*T-K)-v
    assert E[1]==(1-rho*T)*mu+rho*c
    assert E[2]==-rho*(T-1)*mu+rho*c
for _ in range(1000):
    rho=F(1,rng.randint(999,3000)); eps=F(1,999); K=rng.randint(3,25)
    T=K+F(rng.randint(0,100),10); Tu=T+F(rng.randint(0,100),10)
    H=F(rng.randint(0,100),100); mu=F(rng.randint(-int(H*100),100),100)
    lhs=mu*mu+rho*(T*T-K)-2*max((1-rho*T)*mu,-rho*(T-1)*mu)
    rhs=eps*(Tu*Tu-K)+max(0,H*H-2*eps*(Tu-1)*H)
    assert lhs<=rhs
print('PASS: 300 exact Bernoulli expectation checks, 1000 exact envelope checks (not a proof of cutoff)')

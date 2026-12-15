from fractions import Fraction as F
from itertools import combinations
from random import Random
rng=Random(617)
count=0
# Exhaustive graphs through 5 vertices; exact combinatorial identities.
for n in range(1,6):
    pairs=list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        edges={p for i,p in enumerate(pairs) if mask>>i&1}
        adj=[set() for _ in range(n)]
        for x,y in edges: adj[x].add(y);adj[y].add(x)
        rem=set(range(n));blocks=[];pivots=[]
        while rem:
            p=min(rem,key=lambda v:(len(adj[v]&rem),v));pivots.append(p)
            B={p}|(adj[p]&rem);rem-=B;blocks.append(B)
        assert all(y not in adj[x] for x,y in combinations(pivots,2))
        r=len(blocks)
        assert r>=1
        b=sum(len(B)*(len(B)-1)//2 for B in blocks)
        inside=sum((x,y) in edges for B in blocks for x,y in combinations(sorted(B),2))
        m=b-inside;c=len(edges)-inside
        q,t=divmod(n,r);L=(r-t)*q*(q-1)//2+t*q*(q+1)//2
        Delta=len(edges)-L
        assert c>=2*m and b>=L and m<=Delta and c<=2*Delta and 2*(b-L)+c<=2*Delta
        count+=1
# Exact expansion of the reweighted moment; no graph assumptions needed.
def bound(p,k,mu,rho,T,v,c,b):
    return p-k+mu*mu+rho*(T*T-k)-v-2*b*(mu*(1-rho*T)+rho*c)
for _ in range(1000):
    p,k,mu,a,T,v,c,H=[F(rng.randrange(-1000,1001),100) for _ in range(8)]
    rho=F(1,3800);t=F(rng.randrange(101),100)
    for b in (0,1):
        B0=bound(p,k,mu,rho,T,v,c,b)
        D0=H-rho*T+mu*a-b*(rho*mu+a*(1-rho*(T+1)))
        Bt=bound(p,k,mu-t*a,rho,T+t,v+t*t*(a*a+rho),c+t*(1-t)*a,b)
        assert Bt==B0+2*t*(H-D0)
        I0=min(B0,B0-2*D0)-F(1,17)
        gain=max(2*(1-t)*D0,-2*t*D0)
        assert gain>=0 and I0+2*t*H<=Bt-gain
print("PASS:",count,"exhaustive small graph checks; 2000 exact endpoint identities and bounds")

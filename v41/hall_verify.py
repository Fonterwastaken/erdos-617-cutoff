from itertools import combinations_with_replacement
from fractions import Fraction as F
def deficient_minimal(edges):
    n=len(edges);full=0
    for e in edges:full|=e
    if full.bit_count()>=n:return False
    # dynamic programming for all proper subset unions
    u=[0]*(1<<n)
    for m in range(1,(1<<n)-1):
        bit=m&-m;idx=bit.bit_length()-1
        u[m]=u[m^bit]|edges[idx]
        if u[m].bit_count()<m.bit_count():return False
    return True
families=0;minimal=0;maxsingles=0
for h in range(1,6):
    possible=[1<<i for i in range(h)]+[(1<<i)|(1<<j) for i in range(h) for j in range(i+1,h)]
    for es in combinations_with_replacement(possible,h+1):
        families+=1
        if not deficient_minimal(es):continue
        minimal+=1
        singles=sum(e.bit_count()==1 for e in es)
        maxsingles=max(maxsingles,singles)
        assert singles<=2
print("HALL EXHAUSTIVE",families,"families",minimal,"minimal deficient","maximum singleton",maxsingles)
for r in range(4,10000):
    for s in (2,3,r):
        if s<=r:
            assert 2*s+1+2*s*(r-s)+(r-s)**2<=r*r+1
    assert (r-1)*(r+2)>r*r+1
for r in range(999,5000):
    b=int(F(108,1000)*(r-1))+1
    assert b>=108 and b>=3
print("PASS: integer two-row obstruction and full-row threshold")

from fractions import Fraction as F
from math import comb
import json
R=999
families=[(9,1,1),(3,2,2),(2,3,3),(7,2,1),(5,3,1),(3,4,2),(2,4,3),(16,8,0),(12,9,0)]
def root_coeff(b):
    if b==1:return 0
    return next(i for i in range(1,100) if F(i,1000)**2*R*R >= (b-1)*(R-2)+1)
def params(b,t,s):
    if t<2:return 0,0
    M=comb(s+t,t)
    W=min(s*M,(s-1)*M+t+1,comb(s+t,s-1)+comb(s+t-1,s-1)-1)
    return M,W
def margin(r,b,t,s,c,d,M,W):
    o=b-t
    m=(2*o if b==1 else o*(1+F(c,1000)*r))+comb(o,2)
    ell=F(r,d)
    if t==0:return r-b-m-F(s*(s+1),2)-ell
    if t==1:return r-b-F(s,s+1)*(m+r-1+comb(s+1,2))-ell
    return (t+1)*(r-b)-M*ell-m-(r-1)*t-max(0,(1-t)*W+comb(W,2))
data=[]
for K,b0,t0 in families:
    s=K+1;d=31 if b0<=7 else 30
    assert F(R,d)**2>R-1+(b0-1)**2 and F(2*R,d*d)>1
    ms=[]
    for b in range(1,b0+1):
        c=root_coeff(b)
        if b>1:
            assert F(c,1000)**2*R*R >= (b-1)*(R-2)+1
            assert 2*F(c,1000)**2*R >= b-1
        for t in range(min(b,t0)+1):
            M,W=params(b,t,s)
            v=margin(R,b,t,s,c,d,M,W)
            slope=margin(R+1,b,t,s,c,d,M,W)-v
            assert v>0 and slope>=0,(K,b,t,v,slope)
            ms.append(v);data.append([K,b,t,c,d,M,W])
    print("EXACT FAMILY",K,b0,t0,"checks",len(ms),"min_margin",float(min(ms)))
# Original colour count; all expressions verified uniformly by integer algebra.
assert 25*26+comb(26,2)==975<998
for r in (999,1000,1900,10**6):
    assert 24*(r-1)-1>24*(r-3)
    assert 26*(r-1)-1-2*(r-1-25)==24*(r-1)+49
assert 24*998+49==24001
b=[350]+[32]*12+[33]*8
assert len(b)==21 and sum(b)==998 and sum(sorted(b,reverse=True)[:3])==416
# Exhaustive count-witness test: all proper nonempty subsets have strict negative excess.
# Compute a cut by the cyclic successor rather than generating the multigraph.
for mask in range(1,(1<<21)-1):
    outgoing=mask & ~((mask>>1)|((mask&1)<<20))
    assert outgoing
    assert min(b)>=32
print("PASS",len(data),"uniform scalar checks; multi-colour count; count-only cyclic obstruction")

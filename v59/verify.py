from fractions import Fraction as F
from collections import defaultdict
from math import comb
r=998;R=r-1
assert 997+45**2==3022 and 54**2<=3022<55**2
for k in range(1,18):
 s=k+1;cost=r-46-55-comb(s+1,2)
 assert cost>=0
 assert (r-46-cost-comb(s+1,2))**2>3022
 print('COMPONENT',k,'family',s,'safe symmetric integer cost',cost)
assert r-46-55-3==894 and r-46-55-171==726
for s,target in [(2,945),(18,777)]:
 l=r-46-comb(s+1,2)
 ell=3022//l+1
 assert ell==4 and l-ell==target and l*ell>3022 and l*(ell-1)<=3022
 print('ASYMMETRIC',s,'zero-cost partner list',l,'safe integer cost',target)
assert (F('.057')**2-F('.047')**2)*R>1
# Exact numeric-only diagnostic. No graph realization is asserted.
b=[200,100,80]+[36]*16+[41];n=len(b);assert n==20 and sum(b)==997
out=[v+(i==0) for i,v in enumerate(b)]
directed={};groups=defaultdict(int)
for i,d in enumerate(out):
 dest=list(range(3,n)) if i<3 else [0,1,2]
 q,rem=divmod(d,len(dest))
 for z,j in enumerate(dest):
  w=q+(z<rem);assert w>=1
  directed[i,j]=w;groups[tuple(sorted((i,j)))]+=w
assert sum(directed.values())==998 and len(groups)==51
# The underlying directed complete bipartite pattern gives the cut bound.
# If a subset has a heavy and l light labels, its outgoing arc count is:
# a(17-l)+l(3-a), at least three for each nontrivial subset.
for a in range(4):
 for l in range(18):
  if 0<a+l<n:assert a*(17-l)+l*(3-a)>=3
assert sum(b[:3])>F('.2975')*R and max(b[3:])<=F('.047')*R
margins=[]
for (i,j),w in groups.items():
 assert i<3<=j
 x,y=1,900
 K=(b[i]-1)*(b[j]-1)+R
 assert x<=r-b[i]-1 and y<=r-b[j]-1
 assert (x-1)*(y-1)<=(b[i]-1)*(b[j]-1)+1 and x*y<=K
 assert (R-x-y)*w<=K-x*y
 margins.append(K-x*y-(R-x-y)*w)
assert min(margins)==1230
assert all(900*z>F('.72')*R for z in b[3:])
print('PASS numeric-only diagnostic: 51 support groups, minimum parallel margin',min(margins))
print('PASS exact component, path and asymmetric thresholds')

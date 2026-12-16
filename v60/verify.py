from fractions import Fraction as F
from collections import defaultdict
a,p=F('.047'),F('.057')
assert (p*p-a*a)*997>1
rows=[('.56','2','.086'),('.60','1.85','.080'),('.70','1.56','.069'),('.82','1.32','.060'),('.90','1.19','.054')]
for zs,ls,xs in rows:
 z,l,x=map(F,[zs,ls,xs]);q=z-p;C=x+l*a
 assert F(1,2)<z and 0<x<z and 1<x*997 and 1<z*997
 assert (x*z-a)*997>x+z
 assert 1<=l<=2 and l*q>=1
 assert (l*q-1)*997+l/2-l*l/2>0 and (q-F(1,2))*997>1
 assert C<1
 print('EXACT',float(z),float(q),float(l),float(x),C,float(C))
r=998;R=r-1
b=[600,100,70]+[13]*16+[19]
n=len(b);assert n==20 and sum(b)==997
out=[v+(i==0) for i,v in enumerate(b)]
directed={};groups=defaultdict(int)
for i in range(3):
 dest=list(range(3,n));q,rem=divmod(out[i],len(dest))
 for z,j in enumerate(dest):
  w=q+(z<rem);assert w>=1
  directed[i,j]=w;groups[i,j]+=w
for i in range(3,n):
 redirect=1 if i in (3,4) else 2 if i in (5,6) else None
 w=out[i]-(redirect is not None)
 assert w>=2
 directed[i,0]=w;groups[0,i]+=w
 if redirect is not None:directed[i,redirect]=1;groups[redirect,i]+=1
assert sum(directed.values())==998 and len(groups)==51
# Every proper nonempty set has >=2 outgoing count: test the
# structural proof directly on the finite 20-label witness.
assert all(directed[0,j]>=2 and directed[j,0]>=2 for j in range(3,n))
assert sum(directed.get((j,1),0) for j in range(3,n))>=2
assert sum(directed.get((j,2),0) for j in range(3,n))>=2
assert all(directed[i,j]>=1 for i in [1,2] for j in range(3,n))
margins=[]
for (i,j),w in groups.items():
 x,y=1,900
 K=(b[i]-1)*(b[j]-1)+R
 assert x<=r-b[i]-1 and y<=r-b[j]-1
 assert (x-1)*(y-1)<=(b[i]-1)*(b[j]-1)+1 and x*y<=K
 assert (R-x-y)*w<=K-x*y
 margins.append(K-x*y-(R-x-y)*w)
o=[sum(w for (i,j),w in groups.items() if i==k) for k in range(3)]
assert o==[824,102,72],o
for i in range(3):
 g=max(w for (ii,j),w in groups.items() if i==ii)
 ms=[F(w*(w-g),2)-R*(w-b[i]) for w in range(b[i]+1,o[i]+1)]
 assert min(ms)>=0,(i,g,min(ms))
 print('INDIVIDUAL ROW',i,'owned',o[i],'max group',g,'min row margin',min(ms))
assert sum(b[3:])==227
C=F('.054')+F('1.19')*a
assert F(900)>=F('.90')*R and F(227+1)>C*998
print('PASS stronger diagnostic: pair margins',min(margins),'all individual row checks passed; V60 excludes it')

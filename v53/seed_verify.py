from fractions import Fraction as F
from math import isqrt
from itertools import product
import sys
E=F(1,997);S=10**9
C0=F(sys.argv[2] if len(sys.argv)>2 else 1);B=C0+E
KAP=F(sys.argv[3] if len(sys.argv)>3 else '.6')
assert 0<KAP<=1
def root(x):
 assert x>=0
 y=x*S*S;n=isqrt(y.numerator//y.denominator)
 z=F(n+int(F(n*n,S*S)<x),S)
 assert z*z>=x
 return z
def up(x):return F(-((-x.numerator*S)//x.denominator),S)
def miss(a,b):
 t=min(a,b,E);x=max(root(a*b),t+root((a-t)*(b-t)+t*t))
 assert x>=t and x*x>=a*b and (x-t)**2>=(a-t)*(b-t)+t*t
 return x
def rebate(d):
 s=root(E*d)
 if s<=2*E:return 2*E
 return s*s/(2*(s-E))
def own(a,x):
 u=B
 for _ in range(6):
  den=1-x-u/2
  if den<=0:return None
  u=min(u,up(a/den))
 return u
def envelope(box,j):
 D,Y,Z=box[:3];d=box[j] if j<2 else box[3];dlo,dhi=d
 def par(a,b):
  x=miss(a,b);u=own(a,x)
  if u is None:return None
  assert 1-x-u/2>0
  return x,u,(x+u/2)/(1-x-u/2)
 ds=[D[1],Y[1],Z[1]]
 p=[par(ds[0],ds[1]),par(ds[1],ds[0]),par(ds[2],ds[0])]
 if any(x is None for x in p):return None
 r=p[j] if j<2 else par(dhi,ds[0])
 if r is None:return None
 P=root(dhi*(ds[1] if j==0 else ds[0])+E)*(KAP if j==0 else 1/KAP)
 A=1-dhi-E-P;ZZ=1-dhi
 tau=(1+dlo-E-P)/2-r[1]
 if min(A,ZZ,tau)<=0:return None
 classes=[]
 for i in range(2):
  if i==j:continue
  a=ds[i];x0,o,c=p[i];x=min(x0,miss(a,dhi));theta=o/A+x/ZZ
  classes.append((min(c*a,theta*(max(dhi,c*(1-dlo))*a+E*(1+o+E))),o+x))
 b=C0-D[0]-Y[0]-(dlo if j==2 else 0)
 x0,o,c=p[2];x=min(x0,miss(ds[2],dhi));theta=o/A+x/ZZ
 classes.append((min(c*b,theta*max(dhi,c*(1-dlo))*b+(1+o+E)*b*(E/A+rebate(dhi)/ZZ)),o+x))
 margins=[]
 for bits in product([0,1],repeat=len(classes)):
  selected=[(C,beta) for (C,beta),bit in zip(classes,bits) if bit and C>0]
  assert all(beta>0 for C,beta in selected)
  z=sum((C/beta for C,beta in selected),F(0))
  if z==0:continue
  C=sum(C for C,beta in selected);t=min(z,tau/2)
  margins.append((2*tau*t-2*t*t-C)/z)
 return min(margins,default=F(1))
def tighten(box,seed,j):
 b=[list(x) for x in box]
 for _ in range(3):
  for i in range(2):
   b[i][0]=max(b[i][0],b[i+1][0]);b[i+1][1]=min(b[i+1][1],b[i][1])
  if j==2:b[2][0]=max(b[2][0],b[3][0]);b[3][1]=min(b[3][1],b[2][1])
  for i in range(3):b[i][1]=min(b[i][1],seed-sum(b[k][0] for k in range(3) if k!=i))
  if any(lo>hi for lo,hi in b):return None
 return tuple(tuple(x) for x in b)
def check(seed,j):
 b=((F(0),seed),(F(0),seed/2),(F(0),seed/3));b=b+(((F(0),seed/3),) if j==2 else ())
 stack=[b];leaves=nodes=0;mm=None
 while stack:
  b=tighten(stack.pop(),seed,j)
  if b is None:continue
  nodes+=1;m=envelope(b,j)
  if m is not None and m>0:
   leaves+=1;mm=m if mm is None else min(mm,m);continue
  i=max(range(len(b)),key=lambda i:b[i][1]-b[i][0]);lo,hi=b[i]
  if hi-lo<F(1,10**5):raise ValueError((j,b,float(m) if m is not None else m))
  mid=(lo+hi)/2
  for v in [(lo,mid),(mid,hi)]:stack.append(b[:i]+(v,)+b[i+1:])
 print('EXACT',seed,C0,KAP,j,'nodes',nodes,'leaves',leaves,'min',float(mm),flush=True)
 return leaves,mm
if __name__=='__main__':
 seed=F(sys.argv[1] if len(sys.argv)>1 else '.2975')
 res=[check(seed,j) for j in range(3)]
 if (seed,C0,KAP)==(F('.2975'),F(1),F('.6')):assert [x[0] for x in res]==[808,1384,70]
 if (seed,C0,KAP)==(F('.275'),F('1.275'),F('.6')):assert [x[0] for x in res]==[613,88,52]
 print('PASS',sum(x[0] for x in res),'exact leaf comparisons')

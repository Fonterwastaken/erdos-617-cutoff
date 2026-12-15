from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import sys,json
class P(dict):
 def __add__(a,b):
  if not isinstance(b,P):b=P({(0,0):F(b)})
  c=P(a)
  for k,v in b.items():c[k]=c.get(k,F(0))+v
  return P({k:v for k,v in c.items() if v})
 __radd__=__add__
 def __neg__(a):return P({k:-v for k,v in a.items()})
 def __sub__(a,b):return a+-b
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  if not isinstance(b,P):return P({k:v*b for k,v in a.items() if v*b})
  c=P()
  for (i,j),v in a.items():
   for (k,l),w in b.items():c[i+k,j+l]=c.get((i+k,j+l),F(0))+v*w
  return P({k:v for k,v in c.items() if v})
 __rmul__=__mul__
 def __truediv__(a,b):return a*(1/F(b))
 def __pow__(a,n):
  r=P({(0,0):F(1)})
  for _ in range(n):r=r*a
  return r
 def compose(a,x,y):
  n=max((i+j for i,j in a),default=0);xp=[x**i for i in range(n+1)];yp=[y**i for i in range(n+1)]
  return sum((xp[i]*yp[j]*v for (i,j),v in a.items()),P())
X=P({(1,0):F(1)});Y=P({(0,1):F(1)})
def constraints(q,z,tau,c,w,coef):
 t,t3,e,l=w;d=len(coef)-1
 g=lambda u:sum((coef[i]*comb(d,i)*u**(i+1)*(1-u)**(d-i) for i in range(d+1)),P())
 gu,gv=g(X),g(Y);A=X*gu+Y*gv;B=z/q*(gu+gv);R=e+l*X*Y;W=4*t+3*t3
 square=[((0,0),(1,0),(1,1)),((0,0),(1,1),(0,1))]
 low=[((0,0),(c,0),(0,c))]
 high=[((c,0),(1,0),(1,1)),((c,0),(1,1),(0,1)),((c,0),(0,1),(0,c))]
 return [(R-B,square),(R+3*t+2*t3-B-tau*A,square),(A+W+l*X*Y-1-tau*A,square),((1-tau*(c-X-Y))*A+W*(c-X-Y)+l*X*Y-1,low),(A+l*X*Y-1,high)]
def falling(n,k):return 0 if n<k else comb(n,k)*factorial(k)
def bern(p):
 d=max((i+j for i,j in p),default=0)
 return [sum((v*F(falling(i,k)*falling(j,l),falling(d,k+l)) for (k,l),v in p.items() if i>=k and j>=l),F(0)) for i in range(d+1) for j in range(d-i+1)]
def certify(p,tri,depth=0):
 a,b,c=tri;x=a[0]+(b[0]-a[0])*X+(c[0]-a[0])*Y;y=a[1]+(b[1]-a[1])*X+(c[1]-a[1])*Y
 if min(bern(p.compose(x,y)))>=0:return 1,depth
 assert depth<15
 dist=lambda a,b:(a[0]-b[0])**2+(a[1]-b[1])**2
 if dist(b,c)>=max(dist(a,b),dist(a,c)):a,b,c=a,b,c
 elif dist(a,c)>=dist(a,b):a,b,c=b,a,c
 else:a,b,c=c,a,b
 m=tuple((u+v)/2 for u,v in zip(b,c));l=certify(p,(a,b,m),depth+1);r=certify(p,(a,m,c),depth+1)
 return l[0]+r[0],max(l[1],r[1])
def verify(path,q,C,m0,ini):
 U=F(".042");end=ini+F(".84");prev=F(0);count=0;deep=0;slack=F(1);nrows=0
 for line in path.read_text().splitlines():
  if not line.strip():continue
  lo,hi,z,tau,c,*v=[F(int(x),10**8) for x in line.split()];w=v[:4];g=v[4:];t,t3,e,l=w
  assert len(v)==8 and lo==prev and lo<hi<=end and z>0 and hi*U<=z*z and C<=tau*(C+z) and tau<=1 and 0<=c<=1-z*z/(q*q)
  assert min(v)>=0 and t+t3<1 and 4*t+3*t3>=1
  for x in [lo,hi]+([m0+F(".84")] if lo<m0+F(".84")<hi else []):
   m=max(m0,x-F(".84"));s=m-(t*(m+1-x)+t3*(m+F(".84")-x)+e*x+2*l*x*x*U/(q*q));assert s>0;slack=min(slack,s)
  for p,ts in constraints(q,z,tau,c,w,g):
   for tri in ts:
    n,d=certify(p,tuple(tuple(F(v) for v in x) for x in tri));count+=n;deep=max(deep,d)
  prev=hi;nrows+=1
 assert prev==end
 return dict(bands=nrows,triangles=count,depth=deep,min_margin=str(slack))
root=Path(__file__).parent
one=verify(root/"stage1.txt",F(".941"),F("1.059"),F(".82"),F("1.38"))
two=verify(root/"stage2.txt",F(".963"),F("1.036"),F(".54"),F(".82"))
assert one["bands"]==20 and one["triangles"]==1390
assert two["bands"]==31 and two["triangles"]==2316
# exact obstruction of the old aggregate at U=.066
U=F(".066");q=F(".945");z=F(".3");x=z*z/U;c=1-z*z/q**2;w=z/(q*c);alpha=2*x*x*U/q**2
assert 0<alpha/c**2<x and x<=F(".54")+F(".84")
bound=w*x+alpha*w/c**2
assert bound==F(300754962900,500071759099)>F(".54")
# exact initial partition parameter feasibility
a=F(4);b=F("3.81");d=F(".084");s=F(".71");L=F(".907");fee=F("1.455")
assert L*(1-L)>d and (1-s)**2>=d and a*s>2 and b*s>=2
assert d<=4*(b-2)*(a-b)/a**2 and fee<=b*L-2
assert F("1.38")*fee>=F("2.0004")
# exact row bounds if eta<=.001 and rho<=1/3800
rho=F(1,3800);raw=F(".042")
for M,q,C in [(F("1.38")*raw,F(".941"),F("1.059")),(F(".82")*raw,F(".963"),F("1.036"))]:
 assert q<=1-F(".001")-M/(1-rho) and C>=1+M/(1-rho)
print("PASS EXACT",json.dumps(dict(first=one,second=two,barrier=str(bound),partition_constants="PASS")))

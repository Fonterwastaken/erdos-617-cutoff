from fractions import Fraction as F
from math import isqrt
E=F(1,997);ep=E+E*E;S=10**9
def root(x):
 y=x*S*S;n=isqrt(y.numerator//y.denominator)
 return n+int(F(n*n,S*S)<x)
def data(K,A,Q):
 B=(A-Q+2)*E;J=min(K-1,2*Q-2)
 def lim(j):return min(F(j-1,2*j)*B*B+ep*j*(j-1)/2,B*B+4*(j-1)*ep)
 return B,J,[root(lim(Q)),root(B*B/4+ep),root(lim(J)),root(B*B/12+3*ep/4)]
families=[(16,220,16),(15,222,15),(17,254,6),(18,291,3)]
for K,A,Q0 in families:
 delta=210 if K==15 else K*(K-3)+F(4*K-1,998)
 assert F(A+1)-F((A+1)**2,4*998)>delta
 for seg in (64,256):
  ms=[]
  for Q in range(2,Q0+1):
   B,J,ints=data(K,A,Q);X,p,P,p3=[F(i,S) for i in ints]
   lim=lambda j:min(F(j-1,2*j)*B*B+ep*j*(j-1)/2,B*B+4*(j-1)*ep)
   assert X*X>=lim(Q) and P*P>=lim(J) and p*p>=B*B/4+ep and p3*p3>=B*B/12+3*ep/4
   assert 0<=X<1 and 2*(1-X)>=B
   def tau(o):return (1-E-P)/2-o+(o*(1-X)-o*o/2)/2
   def cost(o):
    s=B-o;c=A*E-o
    return min((X+s/2)*s,p*c+s*s/2,p3*c+s*s/2+max(0,E+B/2-p3)**2)
   for i in range(seg):
    lo=B*i/seg;hi=B*(i+1)/seg;th=tau(hi);be=B-lo+X
    N=(th*th-max(0,be-th)**2)/2
    assert th>0 and N>cost(lo),(K,Q,i)
    ms.append(N-cost(lo))
  print("LOCAL998",K,A,Q0,seg*(Q0-1),float(min(ms)))
assert int(F(".36")*997)+1==359 and int(F(".39")*997)+1==389 and int(F(".025")*997)+1==25
b=[350]+[36]*17+[35]
assert len(b)==19 and sum(b)==997 and sum(sorted(b,reverse=True)[:3])==422 and min(b)>F(".034")*997
for mask in range(1,(1<<19)-1):
 assert mask & ~((mask>>1)|((mask&1)<<18))
print("PASS: local rank certificate at 998, two conditional rank extensions, coverage witness")

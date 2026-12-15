from fractions import Fraction as F
from math import isqrt
E=F(1,998);eps=E+E*E;S=10**9
def root(x):
 y=x*S*S;n=isqrt(y.numerator//y.denominator)
 return n+(F(n*n,S*S)<x)
assert 5>F(135*135+100,4)/999
print("SUPPORT SURPLUS <=134, uniform integer check")
terms=[]
for Q in range(2,13):
 B=(136-Q)*E;J=min(11,2*Q-2)
 X0=root(B*B/2+eps*Q*(Q-1)/2);p=root(B*B/4+eps);P=root(B*B/2+eps*J*(J-1)/2)
 x,v,w=F(X0,S),F(p,S),F(P,S)
 assert x*x>=B*B/2+eps*Q*(Q-1)/2 and v*v>=B*B/4+eps and w*w>=B*B/2+eps*J*(J-1)/2
 t=(1-E-w)/2;tau=t-B;beta=B+x
 M=min((x+B/2)*B,v*134*E+B*B/2)
 N=(tau*tau-max(0,beta-tau)**2)/2
 assert tau>0 and N>M
 print("LOCAL EXACT",Q,"roots",X0,p,P,"M",float(M),"N",float(N),"margin",float(N-M))
 terms.append((Q,X0,p,P))

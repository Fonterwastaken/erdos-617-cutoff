from fractions import Fraction as F
E=F(1,997)
a,H,X,Xh,O,U,PL,PH,B,S,xll,W=map(F,['.034','.36','.112','.181','.04','.39','.06','.222','1.002','.0031','.035','.025'])
assert F(998,997)<B and E<a and X>=E and Xh>=E and xll>=E
assert X*X>=a*H and (X-E)**2>=(a-E)*(H-E)+E*E
assert Xh*Xh>=H*H/4 and (Xh-E)**2>=(H/2-E)**2+E*E
assert xll*xll>=a*a and (xll-E)**2>=(a-E)**2+E*E
assert O*(1-X-O/2)>a and B*(1-X-B/2)>a
assert PL**2>=a*a+E+E*E and PL*PH>=a*H+E+E*E and PH**2>=H*H/4+E+E*E
assert S*S>=E*E+a*E/4 and 11*a>H
A=1-a-E-PL;Z=1-a;c0=(X+O/2)/(1-X-O/2)
assert 0<A<=Z and H<=U and X+U/2>=a
N=lambda t,b:(t*t-max(0,b-t)**2)/2
CL=(O/A+xll/Z)*(c0+a)*B+(1+O+E)*B*(E/A+(E+S)/Z)
CH=(U/A+X/Z)*((X+U/2)*U+(Xh-X)*W)+E*(1+U+E)*(U/A+10*X/Z)
TL=(1-E-PL)/2-O
assert TL>0 and N(TL,U+X)>CH+CL
print('LIGHT',float(N(TL,U+X)-CH-CL),N(TL,U+X)-CH-CL)
ms=[]
for i in range(128):
 lo=U*i/128;hi=U*(i+1)/128
 t=(1-E-PH)/2-hi+(hi*(1-X)-hi*hi/2-(Xh-X)*min(W,hi))/2
 bl=O+X;bh=max(bl,U-lo+Xh);v=U-lo;w=min(v,W)
 def rate(z):
  x=min(z,t/2)
  return (2*t*x-2*x*x)/z
 assert t>0 and w>0 and v>0
 for m in [rate(w)-bh,rate(v)-bl-(bh-bl)*w/v]:
  assert m>0,(i,m)
  ms.append(m)
print('HEAVY 256 comparisons',float(min(ms)),min(ms))
print('PASS: pooled heavy budgets and two-class weights at r>=998')

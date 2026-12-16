from fractions import Fraction as F
E=F(1,997)
def N(t,b):return (t*t-max(0,b-t)**2)/2
for vals in [('1.107','.105','.105006','.126221','.4836','.00523'),('.195','.195','.195004','.195','.4836','.00707')]:
 B,a,X,O,t,S=map(F,vals)
 assert E<=a<=X and (X-E)**2>=(a-E)**2+E*E
 assert 0<O<=B and (O==B or (O*(1-X-O/2)>a and B*(1-X-B/2)>a))
 assert 1-E-2*t>=0 and (1-E-2*t)**2>=E+E*E and S*S>=E*E+a*E/4
 A=2*(t-a);Z=1-a;M=(X+O/2)*B
 C=min(M,(O/A+X/Z)*M+(1+O+E)*B*(E/A+(E+S)/Z))
 assert 0<A<=Z and t-O>0 and N(t-O,O+X)>C
 print("ROUTING998",vals,float(N(t-O,O+X)-C))
r=998;b0=int(F(".105")*(r-1))+1;d0=int(F(".195")*(r-1))+1
n=(b0-2)*(r-1)-1;d=r+b0-2-d0
g=1+(n+d-1)//d
assert b0==105 and d0==195 and d==906 and n==102690 and g==115
assert b0*(r-1)-1-2*(r-g)+1==102919
print("MULTICOLOUR998",g,102919)
a,H,X,O,U,PL,PH,B,S=map(F,['.037','.36','.116','.043','.39','.065','.221','1.002','.075'])
assert E<a and X>=E and X*X>=a*H and (X-E)**2>=(a-E)*(H-E)+E*E
assert O*(1-X-O/2)>a and B*(1-X-B/2)>a
assert PL*PL>=a*a+E+E*E and PL*PH>=a*H+E+E*E
A=1-a-E-PL;Z=1-a
assert 0<A<=Z and H<=U and X+U/2>=a
ML=(X+O/2)/(1-X-O/2)*S;CH=(U/A+X/Z)*((X+U/2)*U+E*(1+U+E))
TL=(1-E-PL)/2-O
assert TL>0 and N(TL,U+X)>CH+ML
ms=[]
for i in range(128):
 lo=U*i/128;hi=U*(i+1)/128
 t=(1-E-PH)/2-hi+(hi*(1-X)-hi*hi/2)/2
 margin=N(t,O+X)-min(ML,(O+X)*(U-lo))
 assert t>0 and margin>0
 ms.append(margin)
assert F(36,997)<=a and F(350,997)<=H and F(72,997)<=S and F(387,997)<=U
print("SPARSE998",float(N(TL,U+X)-CH-ML),float(min(ms)))

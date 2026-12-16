from fractions import Fraction as F
E=F(1,998)
a,H,X,O,U,PL,PH,B,S=map(F,[".034",".36",".112",".04",".39",".075",".18","1.002",".075"])
assert X>=E and X*X>=a*H and (X-E)**2>=(a-E)*(H-E)+E*E
assert O*(1-X-O/2)>a and B*(1-X-B/2)>a
assert PL*PL>=a*a+E+E*E and PL*PH>=a*H+E+E*E
A=1-a-E-PL;Z=1-a;assert 0<A<=Z
ML=(X+O/2)/(1-X-O/2)*S;MH=(X+U/2)*U
CH=(U/A+X/Z)*(MH+a*H+E*(1+U+E))
N=lambda t,b:(t*t-max(0,b-t)**2)/2
TL=(1-E-PL)/2-O;TH=(1-E-PH)/2-U+(U*(1-X)-U*U/2)/2
assert TL>0 and TH>0 and CH+ML<N(TL,U+X) and ML<N(TH,O+X)
print("SPARSE light margin",N(TL,U+X)-CH-ML,float(N(TL,U+X)-CH-ML))
print("SPARSE heavy margin",N(TH,O+X)-ML,float(N(TH,O+X)-ML))
assert F(33,998)<=a and F(350,998)<=H and F(66,998)<=S and F(384,998)<=U
B,a,X,O,t,S=map(F,["1.107",".105",".105006",".126221",".4836",".005227"])
assert E<=a<=X and (X-E)**2>=(a-E)**2+E*E
assert 0<O<=B and O*(1-X-O/2)>a and B*(1-X-B/2)>a
assert 1-E-2*t>=0 and (1-E-2*t)**2>=E+E*E and S*S>=E*E+a*E/4
A=2*(t-a);Z=1-a;beta=O+X;tau=t-O;M=(X+O/2)*B
C=min(M,(O/A+X/Z)*M+(1+O+E)*B*(E/A+(E+S)/Z))
assert 0<A<=Z and tau>0 and N(tau,beta)>C
print("MULTICOLOUR margin",N(tau,beta)-C,float(N(tau,beta)-C))
for r in [999,1000,1001,10000,1000000]:
 b0=int(a*(r-1))+1
 assert B*(r-1)>=r+b0-1
 assert b0>=105 and (b0-2)*(r-1)-1>(b0-2)*(r-2)
assert int(a*998)+1==105 and 105*998-1==104789 and 103*998+207==103001
print("PASS: sparse routing, cyclic obstruction, all-colour arithmetic")

# V45B: dense light graph; no neighbouring-deficit cap.
a,H,X,O,U,PL,PH,B,S0,xll=map(F,[".034",".36",".112",".04",".39",".06",".222","1.002",".0031",".035"])
assert PL**2>=a*a+E+E*E and PL*PH>=a*H+E+E*E
assert xll>=a and (xll-E)**2>=(a-E)**2+E*E
assert S0*S0>=E*E+a*E/4
A=1-a-E-PL;Z=1-a;c0=(X+O/2)/(1-X-O/2)
assert 0<A<=Z and H<=U and X+U/2>=a
MH=(X+U/2)*U
CH=(U/A+X/Z)*(MH+E*(1+U+E))
CL=(O/A+xll/Z)*(c0+a)*B+(1+O+E)*B*(E/A+(E+S0)/Z)
TL=(1-E-PL)/2-O
assert N(TL,U+X)>CH+CL
margins=[]
for i in range(128):
 lo=U*i/128;hi=U*(i+1)/128
 th=(1-E-PH)/2-hi+(hi*(1-X)-hi*hi/2)/2
 margin=N(th,O+X)-(O+X)*(U-lo)
 assert th>0 and margin>0
 margins.append(margin)
print("DENSE light",N(TL,U+X)-CH-CL,float(N(TL,U+X)-CH-CL))
print("DENSE heavy 128 intervals",min(margins),float(min(margins)))

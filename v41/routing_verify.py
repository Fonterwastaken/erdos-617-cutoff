from fractions import Fraction as F
E=F(1,998);t=F(".4836")
for values in [("1.002",".108",".108005",".130645",".005297"),
               (".6",".126",".126005",".158547",".005707"),
               (".194",".194",".194004",".194",".007043")]:
 B,a,X,O,S=map(F,values)
 assert E<=a<=X and X>=E and (X-E)**2>=(a-E)**2+E*E
 assert 0<O<=B and (O==B or (O*(1-X-O/2)>a and B*(1-X-B/2)>a))
 assert 1-E-2*t>=0 and (1-E-2*t)**2>=E+E*E
 assert S>=0 and S*S>=E*E+a*E/4
 A=2*(t-a);Z=1-a;M=(X+O/2)*B;theta=O/A+X/Z
 C=min(M,theta*M+(1+O+E)*B*(E/A+(E+S)/Z))
 tau=t-O;beta=O+X;N=(tau*tau-max(0,beta-tau)**2)/2
 assert 0<A<=Z and tau>0 and N>0 and C<N
 print("EXACT ROUTING CERTIFICATE",values,"C",C,"N",N,"margin",float(N-C))

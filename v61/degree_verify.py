from fractions import Fraction as F
a,p,z,q,s=map(F,['.047','.057','.56','.503','.943'])
R0,R1=997,1808
assert q==z-p and s==1-p and q>s/2
assert (p*p-a*a)*R0>1 and (z*z-a)*R0>2*z
assert (2*q-1)*R0>1 and (q-a)*R0>1
assert F('.89')**2-s*F('.89')+a==F('-.00017')
assert F('.89')-a+4*a==F('1.031')
assert s*q*R0-2*q-a*R0>0
c=a*(q*p+a);d=14*s*q+a*(25*q-13);e=26*q
assert (c,d,e)==tuple(map(F,['.003556537','6.620631','13.078']))
margin=(d-c*R1)*R0-e
assert margin==F('176.762867688') and margin>0
print('PASS pure mixed .56 analytic band 998..1809; exact lower margin',margin,float(margin))
C=F('.75');U=F('.65');lo=C*q
assert lo==F('.37725')
poly=lambda u:u*u-C*s*u+C*a
assert poly(lo)==F(-35697,400000) and poly(U)==F(-157,80000)
factor=1-F('.052')/q
assert factor==F(451,503) and F(103,123)*factor==F(1133,1509)>C
print('PASS joint degree reserve; uniform group cap',U,'at r=998',int(U*997),'factor',factor)

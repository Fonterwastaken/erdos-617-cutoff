from fractions import Fraction as F
from math import ceil, floor
R=997
rows=[
('.047','.057','.32','5.69'),('.047','.057','.36','3.87'),
('.047','.057','.40','3.18'),('.047','.057','.45','2.66'),
('.047','.057','.50','2.30'),('.047','.057','.52','2.19'),
('.047','.057','.55','2.04'),('.047','.057','.60','1.85'),
('.047','.057','.70','1.56'),('.047','.057','.82','1.32'),
('.047','.057','.90','1.19'),
('.025','.041','.25','6.66'),('.025','.041','.27','5.37'),
('.025','.041','.30','4.37'),('.025','.041','.45','2.49'),
('.01','.034','.17','11.13'),('.01','.034','.18','9.09'),
('.01','.034','.20','7.16'),('.01','.034','.25','4.99'),
('.01','.034','.30','3.91')]
den=1-F('.047012')-F('.052')/2
c0=(1-den)/den
def quad(q,b,w,R):return (q*R+b-1)*w-F(w*(w-1),2)
for vals in rows:
 a,p,z,l=map(F,vals);q=z-p
 assert 0<a<=F('.047') and (p*p-a*a)*R>1 and 0<p<z
 assert (z*z-a)*R>2*z and z*R>1 and l>=1
 assert (l*q-1+min(F(0),l-l*l/2)*a)*R>l/2
 assert (q-(l-1)*a)*R>1 and 0<l*a<1
 # Additional integer sample regression at the target, independent of
 # the symbolic uniform proof. All positive integer light deficits.
 for b in range(1,floor(a*R)+1):
  n=ceil(l*b)
  assert l*b<=n<l*b+1 and quad(q,b,n,R)>R*b
 Bmax=ceil(l*a*(R+1))-2
 assert Bmax>=1
 gmin=floor(F(R,l)*(1+F(1,Bmax)))+1
 assert Bmax+1<l*a*(R+1)<=Bmax+2
 assert F(gmin)>F(R,l)*(1+F(1,Bmax))>=gmin-1
 if a==F('.047'):
  K=q-a*(c0+l/2)-F(1,2*R)
  assert K>0
  gsafe=floor(F(103,123)*K*R)
  print('EXACT',*vals,'BLmax',Bmax,'dominant min',gmin,
    'heavy deficit min',gmin-floor(a*R)+1,'joint reserve cap',gsafe,
    'K',float(K))
 else: print('EXACT',*vals,'BLmax',Bmax,'dominant min',gmin)
print('PASS',len(rows),'uniform rational parameter sets and all target integer samples')
# A genuinely mixed tier budget, for demonstration only. If all 998 doubles
# are mixed with 100 in .32 tier, 898 in .90 tier, B_L+1 < .047*(5.69*100+1.19*898).
# This improves use of the .32 threshold for the entire frame.
u=F('.047')*(F('5.69')*100+F('1.19')*898)
assert ceil(u)-2==75 and ceil(F('.047')*F('5.69')*998)-2==265
print('PASS mixed-tier example: maximum light deficit',ceil(u)-2)

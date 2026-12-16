from fractions import Fraction as F
from math import comb,isqrt
R=998
for b,k in [(22,0),(20,1),(19,2),(17,3),(15,4),(13,5)]:
 c=F(isqrt(((b-1)*(R-2)+1)*10**12)+1,10**6*R)
 assert c*c*R*R>=(b-1)*(R-2)+1 and 2*c*c*R>=b-1
 # Use the affine majorant 1+c*r-b for the mixed penalty.
 # It is nonnegative at R and increasing (k=0 needs no penalty).
 assert 1+c*R-b>=0
 cap=(b+1)*b+k*(1+c*R-b)+comb(b+1,2)
 m=b*b+k*(1+c*R-b)+comb(b,2)
 L=R-b-m-171; slope=1-k*c
 assert cap<R-1 and slope>0 and L>0
 assert L*L>R-1+(b-1)**2 and 2*L*slope>1
 print("SATURATED",b,k,"root majorant",c,"min list",float(L),"cross margin",float(L*L-(R-1+(b-1)**2)))
# Asymmetric t=1: r-2-(12/13)(r+79)=(r-974)/13.
Ls=F(R-85);Lu=F(R-974,13)
assert Lu>0 and Ls*Lu>R and Ls*Ls>R
assert Lu+Ls/13>1 and 2*Ls>1
r=998;b=int(F('.275')*(r-1))-1;d0=int(F('.315')*(r-1))+1
n=(b-2)*(r-1)-1;d=r+b-2-d0;g=1+(n+d-1)//d
assert (b,d0,n,d,g)==(273,315,270186,954,285)
assert b*(r-1)-1-2*(r-g)+1==270755
bs=[180,95,90]+[37]*16+[40]
assert len(bs)==20 and sum(bs)==997 and sum(sorted(bs,reverse=True)[:3])==365
assert min(bs)>F('.037')*997 and min(bs)>=19
for k in range(1,20):assert k*(20-k)>1
print("PASS: six saturated families, asymmetric t=1, critical counts, dense count obstruction")

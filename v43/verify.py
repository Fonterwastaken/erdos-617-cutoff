from fractions import Fraction as F
from math import isqrt, comb
# Uniform root majorants: quadratic f(r)=a*r²-r+c is increasing on r>=999.
for a,k,c in [(F(9,100)**2,8,15),(F(34,1000)**2,1,-63)]:
    R=999
    assert a*R*R-k*R+c>=0 and 2*a*R-k>0
for r in [999,1000,1001,1500,1900,10**6]:
    assert F(9,100)*r+55/F(10) < F(r-1,10) # scaled form of .9r+55<r-1
    assert F(844,1000)*r+57<r
    assert F(34,100)*r+111<r
    assert F(99,100)*r<=r-2
    for b in range(1,10):
        X=1+isqrt((b-1)*(r-2)+1)
        P=isqrt((b-1)**2+r-1)
        assert X<=1+F(9,100)*r and P<=F(34,1000)*r
        for o in range(b+1):
            t=b-o;s=t+1;m=o*X+comb(o,2)
            assert s*(r-b-P)>m+(r-1)*t+2*s*(1-t)+comb(2*s,2)
    assert 6*(r-(r+1)//2-3)-15>2*r
    assert 3*(r+1-12-2)-15>2*r
for r in range(999,5000):
    for o in (0,6,7,(r+1)//2):
        if o>=7 and 2*o<=r+1:
            assert 6*(r-o-3)-15>2*r
        if o<=6:
            assert 3*(r+1-2*o-2)-15>2*r
    assert r-1>8
# If l stars each omit at most one possible centre-centre edge, and each
# such edge must be omitted by one of its endpoints, l<=3.
for l in range(4,10000): assert comb(l,2)>l
print("PASS: uniform polynomial bounds, matching inequalities, both heavy cases")

# Direct extension across up to six light rows represented by the selected set.
z=F(998);L=z/7-18
assert L*L>15*z and 2*z/49-F(36,7)>15
for r in (999,1000,1900,10**6):
    z=F(r-1);L=z/7-18
    assert L>0 and L*L>15*z
    for s in range(2,7):
        assert z/(s+1)-F(s*s,2)>=L and z-3*s>=L
print("PASS: direct simultaneous extension, K<=5, unit-deficit light rows")

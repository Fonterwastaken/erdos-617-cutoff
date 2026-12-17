"""Exact rational constants for V94. No graph-realizability claim."""
from fractions import Fraction as F
import json

e=F(1,997)
B=F(51,1000)
ds=F(4,125)
dl=F(500,50847)

for c,k in [(F(141,500),F(1)),(F(291,1000),F(17,18))]:
    Y=c/2-ds
    assert Y>=0 and 2*B<=c
    assert B*(c-B)<=Y*Y
    assert e<=ds*ds and e<=2*B*dl
    margin=1-((F(3,2)+2*k)*c+3*e+dl)
    assert margin>0
    print(json.dumps(dict(c=str(c),k=str(k),margin=str(margin),
          small_square_margin=str(Y*Y-B*(c-B)),
          minimum_D_at_998=int(c*997)+1)),flush=True)
assert F(291,1000)*F(997,998)>F(7,25)
assert F(291,1000)**2+64*e<F(2,5)**2
assert F(2,5)+F(291,1000)<1
print("RANK16_17_ORDINARY_AND_ONE_HIGH_OVERLAP",flush=True)

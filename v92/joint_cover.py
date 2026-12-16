"""V92 exact two-branch receiver certificate, rank-specific.
All comparisons use rational arithmetic; not an original-statement Lean proof.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v88"))
from stability_cover import cover
from fractions import Fraction as F
import json

rows=[
 (14,"169/1000","11017/40000","49/1000","77/1000","92/1000","224/1000"),
 (15,"33/200","3499/12500","23/500","1443/20000","8509/100000","20913/100000"),
 (16,"161/1000","284433/1000000","11/250","6929/100000","8133/100000","19683/100000"),
 (18,"77/500","293963/1000000","11/250","1399/20000","2087/25000","552/3125"),
 (20,"73/500","37881/125000","39/1000","6251/100000","7313/100000","16027/100000"),
 (22,"139/1000","312559/1000000","39/1000","789/12500","3749/50000","1839/12500"),
 (30,"11/100","87527/250000","3/100","5043/100000","2953/50000","11207/100000"),
 (40,"37/500","396927/1000000","17/1000","751/25000","3321/100000","8833/100000"),
]

def check(h,c,X,B,U,Z,J):
    e=F(1,997);k=1-F(1,h)
    a=1-X-e;L=1-X-c/2
    assert X*X>=(c-(h+1)*e)**2+4*(h-1)*e
    assert 2*c*(h+1)<=4*(h-1)
    assert 0<L<=2 and k>=0 and a>=0
    assert B<=L*U and 0<=J<=1 and 2-2*k<=J*L
    assert 2*a+2*B<=4*k
    den=(a+B)**2-4*k*B
    assert den>0 and B*(a+B)<=den*Z
    lo=c+2*X+e+(2-L)*U+2*k*Z
    hi=c+2*X+e+2*k*c+(J-1)*B
    assert lo<1 and hi<1
    return dict(h=h,c=str(c),X=str(X),B=str(B),low_margin=str(1-lo),
        high_margin=str(1-hi),minimum_D_at_998=int(997*c)+1)

if __name__=="__main__":
    for h,*values in rows:
        print("LOW",json.dumps(check(h,*map(F,values))),flush=True)
    for h,lo,hi,n,e,depth,worst in [
       (14,"21/125","9/50",434,7,13,"-29285361/79680320000000"),
       (15,"49/250","41/200",2301,10,17,"-22621043841/407963238400000000"),
    ]:
        got=cover(F(lo),F(hi),h,"brouwer")
        assert got==dict(ok=True,H=h,low=lo,high=hi,mode="brouwer",
          accepted=n,empty=e,depth=depth,largest_upper=worst),got
        print("HIGH",json.dumps(got),flush=True)
    assert F(169,1000)*F(997,998)>F(168,1000)
    print("RANK14_NO_GAP",flush=True)

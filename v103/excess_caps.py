"""V103 exact support-excess caps. The input budget is V102 (102.2).
A passing box cover excludes the asserted lower F/R for its full D/R band.
"""
from pathlib import Path
import sys,json
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v102"))
import packed_credit as p
CAPS=[
(309,320,77,3171,15,18,"-244871/996004000000"),
(320,330,68,3188,20,18,"-1228668279/4079632384000000"),
(330,340,60,3315,9,17,"-42113559/203981619200000"),
(340,350,52,3227,8,17,"-10123573271/4079632384000000"),
(350,360,44,3208,8,17,"-107452657/254977024000000"),
(360,370,36,3236,6,17,"-737811203/4079632384000000"),
(370,380,28,3320,6,17,"-208763259/254977024000000"),
(380,390,20,3598,6,18,"-406124837/815926476800000"),
(390,402,12,4082,6,18,"-605091/1992008000000")]
if __name__=="__main__":
    p.G=F(98,100);p.LOSS=F(2,1000);p.BASE=F(0)
    prev=309;count=0
    for lo,hi,fc,n,empty,depth,margin in CAPS:
        assert lo==prev;prev=hi
        l=F(lo,1000)*F(997,998);c=min(F(hi,1000),F(401,1000))
        f0=F(fc,1000)*F(997,998)
        ans=p.cover(l,c,20,f0)
        assert ans==dict(ok=True,H=20,low=str(l),high=str(c),f0=str(f0),
                         accepted=n,empty=empty,depth=depth,largest_upper=margin),ans
        count+=n
        print("EXCESS_CAP",json.dumps(dict(lo=lo,hi=hi,cap=fc,certificate=ans)),flush=True)
    assert count==30345
    assert F(401,1000)*F(998,997)<F(prev,1000)
    print("RANK20_EXCESS_CAPS",count,flush=True)

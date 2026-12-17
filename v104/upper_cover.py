"""V104 upper rank-20 budget exclusion, after the F<=3 branch."""
from pathlib import Path
import sys,json
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v102"))
import packed_credit as p
import mixed_credit as m

if __name__=="__main__":
    m.configure(20,".002")
    l=F(396,1000)
    A,B,C=m.v.coeff(l,F(0))
    assert (A,B,C)==(F(39699,125000),F(-21240199,62500),F(-9934301,125000))
    assert A>0 and 2*A*1071+B>0 and m.budget(1071,l,F(0))==F(299401,1250)>0
    assert m.v.rmax(l)==1070
    p.G=F(98,100);p.LOSS=F(2,1000);p.BASE=F(0)
    ans=p.cover(l,F(401,1000),20,F(4,1070),limit=39)
    assert ans==dict(ok=True,H=20,low="99/250",high="401/1000",f0="2/535",accepted=165414,empty=6,depth=32,largest_upper="-662931503973/1787988644200448000000"),ans
    print("RANK20_UPPER_396",json.dumps(ans),flush=True)

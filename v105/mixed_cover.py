"""V105: exact lower-band replay using the analytic necessary budget."""
from pathlib import Path
import sys,json
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v103"))
import anchor_cover as m
import analytic_budget as q

ROWS={
20:[
(316,320,60,10,1208,6297,"8549850781/505449090000"),
(320,325,60,10,1195,5375,"28726125419/4013772450000"),
(325,330,60,10,1179,5332,"1187488859/1659980075000"),
(330,334,120,20,1164,21939,"425591624983/99002399100000"),
(334,337,120,20,1152,22104,"3861468468637/394220380200000"),
(337,340,120,20,1143,24547,"5061032155081/539592850500000"),
(340,343,120,20,1134,24497,"56831690042929138863/4812543425138098000000"),
(343,346,120,20,1126,24267,"476609926172531016513/118349679995692830800000")],
21:[
(270,277,60,10,1558,14449,"184594646637353/15050164647000000"),
(277,282,60,10,1524,13358,"4832011/1308562500")],
22:[
(168,210,60,10,2704,18602,"4861447161829/43080021050000"),
(210,240,60,10,2201,14999,"3943350444707/82879812400000"),
(240,260,60,10,1951,14929,"1113423846451/242078977800000")]}
if __name__=="__main__":
    total=0
    for h,rows in ROWS.items():
        _,ell,_,_,lo,_,F0,_,_,_=q.constants(h)
        m.configure(h,ell)
        m.fcap=lambda l:q.fcap(h,l)
        m.v.rmax=lambda l:q.tail(lambda r:q.J(h,r,l*(r-1),F0))-1
        prev=lo
        for l,c,N,NX,r,points,margin in rows:
            l,c=F(l,1000),F(c,1000)
            assert l==prev;prev=c
            out=m.band(l,c,N,NX)
            assert out["rmax"]==r and out["points"]==points and F(out["margin"])==F(margin),out
            total+=out["boxes"]
            print("BAND",json.dumps(dict(h=h,l=str(l),c=str(c),**out)),flush=True)
        assert prev==q.NEWLOW[h]
        print("LOWER",h,str(prev),flush=True)
    assert total==16800
    print("V105_LOWER_BANDS_OK",total,flush=True)

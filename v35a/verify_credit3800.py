from fractions import Fraction as F
from pathlib import Path
import json
p=json.loads(Path(__file__).with_name('weighted_3800_2288.json').read_text())
assert p['R']==3800 and F(p['g'])==F('0.2288') and p['scale']==10**8
E=F(1,p['R']);G=F(p['g']);prev=F(0);count=0;least=None
for l,u,*nums in p['rows']:
    l,u=F(l),F(u);assert prev==l<u<=G and len(nums)==8;prev=u
    w,v,A,B,W,V,q0,q1=(F(x,p['scale']) for x in nums)
    h=min(u,G-l)
    c=1-2*E-W-2*q0;cc=1-2*E-V-2*q1
    d=1-E-w-2*q0;dd=1-E-v-2*q1
    t=(v+B/2)/(1-E);assert 0<t<1
    x=max(F(0),(l-t)/(1-t))
    guards=[w,v,A,B,W,V,q0,q1,w*v-E-u*h,v*v-E-h*h,W*V-E-u*h,V*V-E-h*h,(1-E)*(A-u)-w*A-A*A/2,(1-E)*(B-h)-v*B-B*B/2,1-2*E-w-A,1-2*E-v-B,1-q0,1-q1,q0-v-B,q1-w-A,q1-v-B,d-A,c+l-2*A,dd-B,cc-2*B,1-t,A-x,q1*(cc+h)-h,q0*(c+u)+d*x-x*x/2-u]
    assert all(z>0 for z in guards),(l,u,guards)
    count+=len(guards);least=min(guards) if least is None else min(least,*guards)
assert prev==G and count==1885 and least==F(749,1900000000)

print('PASS',count,'strict rational guards at 3800; minimum',least)

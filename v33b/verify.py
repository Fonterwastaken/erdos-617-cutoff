from fractions import Fraction as F
from pathlib import Path
import json
p=json.loads(Path(__file__).with_name('weighted_3807_2288.json').read_text())
assert p['R']==3807 and F(p['g'])==F('0.2288') and p['scale']==10**8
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
assert prev==G and count==1885 and least==F(518497,380700000000)
a0=F('.0701');q0=F('.46078');t0=F('.374432');lam0=a0/q0-a0+E+q0/2
assert all(z>0 for z in [4*a0/q0+q0-1-a0+3*E,4*a0-q0*q0,q0*q0-2*a0,2*a0-t0*t0,2*lam0-(1-E-t0)])
N=13;x=F(N*(N+1),2*p['R']);raw=(x*x+E*((N+3*(1+x))**2-N))/(2*F('.84'))
assert raw>F('.038')
assert 1-G-11*a0==F(1,10000)
a=F('.07009');q=F('.46060');lam=F('.312646');V=F('.6252945');pad=(1-V+E)/2
assert all(z>0 for z in [q*(lam+a-E-q/2)-a,1-a-V-lam+(q-2*a)/2-(lam+a-E-q/2),V-2*lam,(2*pad-2*E)*(1-V-pad)-a,1-q-2*E,1-2*(lam+a)])
assert 1-G-F(1,4500)-11*a==F(-11,900000)
print('PASS',count,'strict rational guards; written pair lemma only; no global cutoff claim')

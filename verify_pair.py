"""Exact sufficient scalar conditions for the standalone two-deficit lemma.
The graph proof is in PAIR_PROOF.md; no graph enumeration is used.
"""
from fractions import Fraction as F
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
entry=json.loads((HERE/'pair_204.json').read_text())
g=F(entry['g']);beta=F(entry['beta']);assert g==F(51,250) and beta==1
out=[]
for R in [3000,9500]:
 e=F(1,R);left=F(0);count=0;least=None
 for row in entry['rows']:
  l,u=map(F,row[:2]);w,v,A,H=(F(x,10**7) for x in row[2:]);assert l==left and l<u<=g;left=u
  h=min(u,g-l);Q=max(w+A,v+H);c=1-2*e-w-2*Q;cc=1-2*e-v-2*Q;t=(v+H/2)/(1-e);assert 0<t<1
  x0=max(F(0),(l-t)/(1-t))
  guards=[w,v,A,H,w*v-e-u*h,v*v-e-h*h,(1-e)*(A-u)-w*A-A*A/2,(1-e)*(H-h)-v*H-H*H/2,1-2*e-w-A,1-2*e-v-H,1-Q,c-A,c+l-2*A,cc-H,cc-2*H,1-t,A-x0,Q*(cc+h)-h,Q*(c+u)+c*x0-x0*x0/2-u]
  assert all(q>0 for q in guards),(R,l,u,guards)
  count+=len(guards);least=min(guards) if least is None else min(least,*guards)
 assert left==g
 out.append(dict(r_min=R,bands=len(entry['rows']),strict_guards=count,min_margin=str(least),gamma=str(g)))
print(json.dumps(out,indent=2));(HERE/'pair_receipt.json').write_text(json.dumps(out,indent=2)+'\n')

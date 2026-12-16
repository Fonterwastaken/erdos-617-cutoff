"""Replay actual 1760 row guards, then generate unmodified Lean row probes."""
from fractions import Fraction as F
from pathlib import Path
import csv,re,sys
root=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
rows=list(csv.DictReader((root/'tables/rows.tsv').open(),delimiter='\t'))
blocks=list(csv.DictReader((root/'tables/schedule.tsv').open(),delimiter='\t'))
assert len(rows)==279 and len(blocks)==40
for R in [1760,998]:
 e=F(1,R);counts={k:0 for k in ['w','p0','p']};bad=0
 for r in rows:
  a,w,V,p0,p=map(lambda k:F(r[k]),['a','w','V','p0','p'])
  tests=dict(w=w*w-a*a-e,p0=2*(p0-e)*(1-w-p0)-a,p=2*(p-e)*(1-V-p)-a)
  for k,v in tests.items():counts[k]+=v<=0
  bad+=min(tests.values())<=0
 print("EXACT GUARDS",R,counts,"any",bad)
 assert bad==(0 if R==1760 else 279)
 if R==998:assert counts==dict(w=39,p0=279,p=279)
plan=(root/'proof/LowTry1760Plan.lean').read_text()
terms=dict((int(i),s) for i,s in re.findall(r'(?m)^def p(\d+) : Row := (row .*)$',plan))
assert len(terms)==279
def lit(v):
 x=F(v);return f'(({x.numerator}:Rat)/{x.denominator})'
lines=['import LowNewArithmetic','open Private617','set_option maxHeartbeats 0','set_option maxRecDepth 100000']
for r in rows:
 i=int(r['row']);b=int(r['block']);tail=lit(blocks[b]['B']);u=lit(r['prior_mass']);off=int(r['offset'])
 lines.append(f'def p{i} : Row := {terms[i]}')
 for R in [1760,998]:
  lines.append(f'#eval ("ROW", {R}, {i}, rowOK p{i} {R} 3 {tail}, fixed p{i} {R} {off} {tail} {u})')
(out/'LowNewArithmetic.lean').write_bytes((root/'proof/LowNewArithmetic.lean').read_bytes())
(out/'Probe.lean').write_text('\n'.join(lines)+'\n')
assert F(".564")-11*F(".0513827")==F("-.0012097")
assert F(".76")-11*F(".0513827")==F(".1947903")
print("SCHEDULE old/new residual",F(".564")-11*F(".0513827"),F(".76")-11*F(".0513827"))

from pathlib import Path
from fractions import Fraction as F
import zipfile, csv, io, sys, json, re
z=zipfile.ZipFile(sys.argv[1])
root="Tilley-Erdos617-1900-Lean/"
def read(n):return z.read(root+n).decode()
rows=list(csv.DictReader(io.StringIO(read("tables/rows.tsv")),delimiter="\t"))
rect=list(csv.DictReader(io.StringIO(read("tables/rectangles.tsv")),delimiter="\t"))
assert len(rows)==280 and len(rect)==326
for R in [1900,1600,1300,1100,999]:
 e=F(1,R);out=[]
 for r in rows:
  a,m,w,V,p,p0,p1,p2,lam,sigma,q=map(lambda x:F(r[x]),["a","m","w","V","p","p0","p1","p2","lambda","sigma","q"])
  # Only guards printed in sections 5.1 and 5.2 of the paper, not the full checker.
  guards={"w_square":w*w-a*a-e,"pad_w":2*(p0-e)*(1-w-p0)-a,
          "pad_V":2*(p-e)*(1-V-p)-a,"w_sigma":sigma-w-a/(1-w-p0),
          "pad_order":min(p1-p0,p2-p1,p-p2),"V_range":1-(m+e)/2-V}
  out.append({k: v for k,v in guards.items()})
 counts={k:sum(g[k]<=0 for g in out) for k in out[0] if k!="pad_order"}
 counts["any_strict_guard"]=sum(any(g[k]<=0 for k in counts) for g in out)
 print("PARTIAL ROW GUARDS",R,counts)
 if R==999:
  failing=[int(r["row"]) for r,g in zip(rows,out) if any(g[k]<=0 for k in counts if k in g)]
  print("FAIL ROWS",failing)
# All source predicates need new valid epsilon, irrespective of how much numerical slack there was.
E=F(1003,10**6);eps=F(1005,10**6)
assert E>=F(1,998) and eps>=F(1,998)+F(1,998)**2
print("RANK EPS",E,eps,"old",rect[0]["E"],rect[0]["epsilon"])
# Output source of executable predicates for transparent, targeted next run.
for name in ["Arithmetic.lean","RankPlan.lean","Block0.lean","Plan.lean","RankCells000.lean","Erdos617.lean","Makefile"]:
 s=read("proof/"+name)
 print("SOURCE-BEGIN",name)
 if name in ["Block0.lean","RankCells000.lean"]:
  lines=s.splitlines(); print("\n".join(l[:500] for l in lines[:12]+lines[-10:]))
 elif name=="Plan.lean":
  print("\n".join(s.splitlines()[:42]+s.splitlines()[-24:]))
 else: print(s)
 print("SOURCE-END",name)
for n in z.namelist():
 if n.endswith(".lean") and "RankCells" not in n:
  s=z.read(n).decode()
  if re.search(r"\bdef completeCheck\b",s):
   print("COMPLETECHECK FILE",n)
   print("\n".join(s.splitlines()[:25]))
   i=s.index("def completeCheck");print(s[max(0,i-500):i+2500])

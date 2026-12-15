from pathlib import Path
from fractions import Fraction as F
import hashlib, importlib.util, json, re, sys
root=Path(sys.argv[1])
lean=root/"lean"
target=lean/"New617/Config.lean"
setup=target.read_text().split("structure Setup where",1)[1]
groups={
    "base_major":["bx","bx'","b1","b1'"],
    "base_small":["uneg","upos","upos'"],
    "coarse":["cneg0","cneg","cmid","cpos","cpos'"],
    "auxiliary":["aneg0","aneg","amid","apos","apos'"],
    "one_point":["s0","s1"],"two_point":["t0","t1"]}
positive={"bx","b1","upos","cpos","apos","s0","t0"}
fields=[n for g in groups.values() for n in g]
assert len(fields)==len(set(fields))==21
defs=dict(re.findall(r"^  (\w+'*) : (.*)$",setup,re.M))
found=[n for n,s in defs.items() if "eps*" in s and "^2-N" in s]
assert set(found)==set(fields),(found,fields)
files=[p for p in (lean/"New617").glob("*.lean") if not re.fullmatch(r"Table\d+\.lean",p.name)]
receipt={"status":"SOURCE_AUDIT_ONLY","config_sha256":hashlib.sha256(target.read_bytes()).hexdigest(),"fields":{}}
for group,names in groups.items():
    for field in names:
        refs=[]
        pat=r"\bu\."+re.escape(field)+r"(?![\w'])"
        for p in files:
            for i,line in enumerate(p.read_text().splitlines(),1):
                if re.search(pat,line):
                    refs.append({"file":p.name,"line":i,"text":line.strip()})
        receipt["fields"][field]={"group":group,"definition":defs[field],"positive_square":field in positive,"references":refs}
        print(field,group,"positive" if field in positive else "retain",defs[field])
        for r in refs: print(" ",r["file"],r["line"],r["text"])
        assert refs,field
energy=(lean/"New617/Energy.lean").read_text()
assert "M.weighted F.floor F.Y F.k F.d" in energy and "F.count" in energy
print("PASS: all 21 source fields; 7 positive residual fields; no rank factor reduction certified")
# The original pinned generator is a diagnostic only, NOT the absent relaxed V35A generator.
spec=importlib.util.spec_from_file_location("gen",root/"bin/generate.py")
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
g.e=F(1,3800)
plan=json.loads(Path(__file__).resolve().parents[1].joinpath("v35a/plan_3800.json").read_text())
probes=[]
for row in plan["rows"]:
    k=row["k"]
    try:
        dat=dict(zip(defs,g.row(k,k,F(row["paid"]),F(plan["A"]),F(plan["a"]),*map(F,row["params"]))))
        def parse(s):
            v,b,h,c,M,disc,Q,T,B,R,rise=map(F,s[1:-1].split(", "))
            return lambda z:T+c*z
        x=F(dat["x"]);A=F(dat["A"]);fee=F(dat["surcharge"])
        b=parse(dat["base"]);c=parse(dat["coarse"]);s=parse(dat["single"]);t=parse(dat["two"])
        bounds=[b(F(1)),b(x),c(x)+fee*A,F(k)+F(3,4)*(c(x)+fee*A-k),s(x),t(x)]
        assert all(z>=0 for z in bounds)
        probes.append({"k":k,"max_rank":str(max(bounds)),"half_rank_guard":max(bounds)<=1900,"bounds":[str(z) for z in bounds]})
    except Exception as exc:
        probes.append({"k":k,"error":str(exc)})
receipt["original_generator_probe"]=probes
print(json.dumps(probes,indent=2))
Path(sys.argv[2]).write_text(json.dumps(receipt,indent=2)+"\n")

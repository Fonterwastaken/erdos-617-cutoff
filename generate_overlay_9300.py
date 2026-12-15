"""Generate the V32 overlay using the pinned upstream arithmetic generator.
No upstream source is redistributed. A successful build is conditional on PairInput.
"""
import importlib.util
import json
import re
import sys
from pathlib import Path
from fractions import Fraction as F

ROOT=Path(__file__).resolve().parent
def lit(x):
    if isinstance(x,str): return x
    x=F(x)
    if x<0: return "(-"+lit(-x)+")"
    if x.denominator==1: return str(x.numerator)
    S=10**12
    if (x*S).denominator!=1: return f"({x.numerator}/{x.denominator})"
    n=int(x*S)
    return f"{n//S}.{n%S:012d}".rstrip("0").rstrip(".")

def main(project,dest):
    spec=importlib.util.spec_from_file_location("pinned_gen",project/"bin/generate.py")
    g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
    g.e=F(1,9300);g.literal=lit
    schedule=json.loads((ROOT/"schedule_9300.json").read_text())
    fields=re.findall(r"^  (\w+'*) :", (project/"lean/New617/Config.lean").read_text().split("structure Setup where")[1].split("end CaseA")[0],re.M)
    dst=dest/"New617";dst.mkdir(parents=True,exist_ok=False)
    assert len(schedule)==20
    rank=2;b=F(".7712");bands=0
    code="module\npublic import New617.RankCredit\n"+''.join(f"public import New617.Table{i}\n" for i in range(1,len(schedule)+1))+"""@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace CaseA
set_option maxHeartbeats 12000000 in
theorem seed_exists {V : Type*} (P : Finset V) (d : V → ℝ)
    (sz : 9300 ≤ P.card) (nn : ∀ i ∈ P, 0 ≤ d i) (base : Spent P d 2 0.7712) :
    ∃ c T, Seed c P T d := by
  by_contra! no
  have h0 : Spent P d 2 0.7712 := base
"""
    for i,p in enumerate(schedule,1):
        N,A,a,m=p["N"],F(p["A"]),F(p["a"]),p["after"]
        assert 2<=rank<=N<=9300 and 0<=b<=A and 2<=m<=N+1 and a>0 and p["mode"] in ("reset","ordinary")
        text="module\npublic import New617.Rank\n@[expose] public section\nnoncomputable section\nnamespace CaseA\n"
        plan=f"""set_option maxHeartbeats 24000000 in
def table{i} : Plan where
  N := {N}
  a := {lit(a)}
  A := {lit(A)}
  ncap := by decide
  cover := by
"""
        paid=F(0);next_=N;payment="0"
        for j,(_,n,k,*w) in enumerate(p["profiles"],1):
            w=list(map(F,w))
            assert n==next_ and n<=k<=9300 and 0<=paid<=1
            data=g.row(n,k,paid,A,a,*w)
            assert len(fields)==len(data)+129,(len(fields),len(data))
            text+=g.witness(i,j,fields,data)
            plan+=f"""    refine Bands.step band{i}_{j} rfl ?_ rfl rfl ?_
    · change ({lit(paid)}:ℝ) ≤ {payment}
      norm_num
"""
            payment=f"{lit(paid)}+{lit(w[0])}*((({k}:ℕ):ℝ)+1-({n}:ℕ))"
            paid+=w[0]*(k+1-n);next_=k+1;bands+=1
        assert paid>1 and paid==F(p["paid"])
        plan+=f"""    apply Bands.done
    change (1:ℝ) < {payment}
    norm_num
end CaseA
"""
        (dst/f"Table{i}.lean").write_text(text+plan)
        oldbase=F(".7712") if p["mode"]=="reset" else b
        oldrank=2 if p["mode"]=="reset" else rank
        ref="base" if p["mode"]=="reset" else f"h{i-1}"
        assert oldrank<=m
        B=oldbase-(m-oldrank)*a
        code+=f"""  have h{i} : Spent P d {m} {lit(B)} := by
    have t := next_rank_credit sz nn no table{i} h{i-1} (by decide) (by change ({lit(b)}:ℝ) ≤ {lit(A)}; norm_num) {ref} (m:={m}) (by decide) (by decide)
    change Spent P d {m} ({lit(oldbase)}-((({m}:ℕ):ℝ)-({oldrank}:ℕ))*{lit(a)}) at t
    norm_num at t ⊢
    exact t
"""
        b=B;rank=m
    assert bands==162 and b==F(-9318343,2500000000)
    code+=f"  obtain ⟨S,_,_,h⟩ := h{len(schedule)}\n  have q : 0 ≤ ∑ i ∈ P \\ S, d i := sum_nonneg fun _ h => nn _ (mem_sdiff.mp h).1\n  linarith only [h,q]\nend CaseA\n"
    (dst/"Selector.lean").write_text(code)
    print(f"Generated {len(schedule)} plans, {bands} bands, terminal {b}; not a kernel check.")
if __name__=="__main__":
    main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())

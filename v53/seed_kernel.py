"""Independent Lean scalar replay for every V53 interval leaf.
The coverage proof and graph reduction are deliberately not asserted here.
Usage: python seed_kernel.py output.lean shard shard_count
"""
from fractions import Fraction as F
from pathlib import Path
import sys
# seed_verify reads its CLI arguments at import time; reset only for import.
args=sys.argv[:];sys.argv=[sys.argv[0]]
import seed_verify as sv
sys.argv=args
def lit(x):
 x=F(x)
 return f"({x.numerator}/{x.denominator})"
def leaves(seed,j):
 b=((F(0),seed),(F(0),seed/2),(F(0),seed/3))
 if j==2:b+=((F(0),seed/3),)
 stack=[b]
 while stack:
  b=sv.tighten(stack.pop(),seed,j)
  if b is None:continue
  m=sv.envelope(b,j)
  if m is not None and m>0:
   yield b;continue
  i=max(range(len(b)),key=lambda i:b[i][1]-b[i][0])
  lo,hi=b[i];assert hi-lo>=F(1,10**5)
  mid=(lo+hi)/2
  for v in [(lo,mid),(mid,hi)]:stack.append(b[:i]+(v,)+b[i+1:])
head="""import Init
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace V53Seed
def E : Rat := 1/997
def sq (x : Rat) : Rat := x*x
structure Part where
  x : Rat
  o : Rat
def missOK (a b X : Rat) : Bool :=
  let t := min E (min a b)
  decide (0≤a ∧ 0≤b ∧ t≤X ∧ a*b≤sq X ∧ (a-t)*(b-t)+sq t≤sq (X-t))
def step (a x u : Rat) : Rat := min u (a/(1-x-u/2))
def ownRaw (a x B : Rat) : Rat :=
  step a x (step a x (step a x (step a x (step a x (step a x B)))))
def partOK (a b B : Rat) (p : Part) : Bool :=
  missOK a b p.x && decide (0≤p.o ∧ p.o≤B ∧ 0<1-p.x-B/2 ∧ ownRaw a p.x B≤p.o ∧ 0<1-p.x-p.o/2)
def cost (p : Part) : Rat := (p.x+p.o/2)/(1-p.x-p.o/2)
def rebate (S : Rat) : Rat := if S≤2*E then 2*E else sq S/(2*(S-E))
def single (a dl dh A Z : Rat) (p : Part) (X : Rat) : Rat × Rat :=
  let c := cost p
  let x := min p.x X
  let theta := p.o/A+x/Z
  (min (c*a) (theta*(max dh (c*(1-dl))*a+E*(1+p.o+E))),p.o+x)
def vertices (cs : List (Rat × Rat)) : List (Rat × Rat) :=
  match cs with
  | [] => [(0,0)]
  | (c,b)::ts =>
    let vs := vertices ts
    vs ++ vs.map (fun v => (v.1+c/b,v.2+c))
def vertexOK (tau : Rat) (v : Rat × Rat) : Bool :=
  let z := v.1
  let y := min z (tau/2)
  decide (0≤z ∧ 0≤v.2 ∧ v.2≤2*tau*y-2*sq y)
def check (C0 kappa : Rat) (j : Nat) (Dl Dh Yl Yh Zh dl dh : Rat)
    (p0 p1 p2 pr : Part) (P0 X0 X1 X2 S : Rat) : Bool :=
  let B := C0+E
  let P := if j=0 then kappa*P0 else P0/kappa
  let A := 1-dh-E-P
  let Z := 1-dh
  let r := if j=0 then p0 else if j=1 then p1 else pr
  let tau := (1+dl-E-P)/2-r.o
  let b := C0-Dl-Yl-(if j=2 then dl else 0)
  let c := cost p2
  let x := min p2.x X2
  let theta := p2.o/A+x/Z
  let rest := (min (c*b) (theta*max dh (c*(1-dl))*b+
    (1+p2.o+E)*b*(E/A+rebate S/Z)),p2.o+x)
  let cs := (if j=0 then [] else [single Dh dl dh A Z p0 X0]) ++
    (if j=1 then [] else [single Yh dl dh A Z p1 X1]) ++ [rest]
  partOK Dh Yh B p0 && partOK Yh Dh B p1 && partOK Zh Dh B p2 &&
  (if j=2 then partOK dh Dh B pr else true) &&
  missOK Dh dh X0 && missOK Yh dh X1 && missOK Zh dh X2 &&
  decide (0<kappa ∧ kappa≤1 ∧ j≤2 ∧ 0≤Dl ∧ Dl≤Dh ∧ 0≤Yl ∧ Yl≤Yh ∧
    0≤dl ∧ dl≤dh ∧ 0≤b ∧ 0≤P0 ∧ dh*(if j=0 then Yh else Dh)+E≤sq P0 ∧
    0≤S ∧ E*dh≤sq S ∧ 0<A ∧ A≤Z ∧ 0<tau) &&
  cs.all (fun c => decide (0≤c.1 ∧ 0≤c.2 ∧ (0<c.1 → 0<c.2))) &&
  (vertices cs).all (vertexOK tau)
"""
lines=[head]
shard=int(args[2]) if len(args)>2 else 0
shards=int(args[3]) if len(args)>3 else 1
assert 0<=shard<shards
total=selected=0
for seed,C0,k in [(F('.2975'),F(1),F('.6')),(F('.275'),F('1.275'),F('.6'))]:
 sv.C0=C0;sv.B=C0+sv.E;sv.KAP=k
 for j in range(3):
  n=0
  for box in leaves(seed,j):
   index=total;total+=1;n+=1
   if index%shards!=shard:continue
   selected+=1
   D,Y,Z=box[:3];d=box[j] if j<2 else box[3];dl,dh=d
   def part(a,b):
    x=sv.miss(a,b);o=sv.own(a,x);assert o is not None
    u=sv.B
    for _ in range(6):u=min(u,a/(1-x-u/2))
    assert u<=o
    return f"⟨{lit(x)},{lit(o)}⟩"
   p0=part(D[1],Y[1]);p1=part(Y[1],D[1]);p2=part(Z[1],D[1])
   pr=part(dh,D[1]) if j==2 else p0
   rr=[sv.root(dh*(Y[1] if j==0 else D[1])+sv.E),sv.miss(D[1],dh),sv.miss(Y[1],dh),sv.miss(Z[1],dh),sv.root(sv.E*dh)]
   data=' '.join(map(lit,[C0,k]))+f' {j} '+' '.join(map(lit,[D[0],D[1],Y[0],Y[1],Z[1],dl,dh]))+' '+' '.join([p0,p1,p2,pr])+' '+' '.join(map(lit,rr))
   name=f"leaf{index}"
   lines.append(f"theorem {name} : check {data} = true := by decide +kernel")
   lines.append(f"#print axioms {name}")
  print("GENERATED",seed,C0,j,n)
assert total==3015,total
assert selected==(total+shards-1-shard)//shards
lines.append("end V53Seed")
Path(args[1]).write_text('\n'.join(lines)+'\n')
print("PASS",selected,"exact leaf predicates in shard",shard,"of",shards)

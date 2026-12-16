"""Independent Lean scalar replay for every leaf of the adaptive V50 cover.
Coverage and graph deductions remain outside this Lean file."""
from fractions import Fraction as F
from pathlib import Path
import sys
import seed_verify as sv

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

def lit(x):
 x=F(x)
 return f"({x.numerator}/{x.denominator})"

head="""import Init
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace V50Seed
def E : Rat := 1/997
def sq (x : Rat) : Rat := x*x
structure Part where
  x : Rat
  o : Rat
def step (a x u : Rat) : Rat := min u (a/(1-x-u/2))
def ownRaw (a x B : Rat) : Rat :=
  step a x (step a x (step a x (step a x (step a x (step a x B)))))
def partOK (a b B : Rat) (p : Part) : Bool :=
  decide (0≤a ∧ 0≤b ∧ E≤p.x ∧ a*b≤sq (p.x-E) ∧ 0≤p.o ∧ p.o≤B ∧
    0<1-p.x-B/2 ∧ ownRaw a p.x B≤p.o ∧ 0<1-p.x-p.o/2)
def cost (p : Part) : Rat := (p.x+p.o/2)/(1-p.x-p.o/2)
def miss (p : Part) (R : Rat) : Rat := min p.x (E+R)
def single (a dl dh A Z : Rat) (p : Part) (R : Rat) : Rat :=
  let c := cost p
  let theta := p.o/A+miss p R/Z
  min (c*a) (theta*(max dh (c*(1-dl))*a+E*(1+p.o+E)))
def check (C0 : Rat) (j : Nat) (Dl Dh Yl Yh Zh dl dh : Rat)
    (p0 p1 p2 pr : Part) (P R0 R1 R2 Sr : Rat) : Bool :=
  let B := C0+E
  let A := 1-dh-E-P
  let Z := 1-dh
  let r := if j=0 then p0 else if j=1 then p1 else pr
  let tau := (1+dl-E-P)/2-r.o
  let b := C0-Dl-Yl-(if j=2 then dl else 0)
  let c := cost p2
  let x := miss p2 R2
  let theta := p2.o/A+x/Z
  let rest := min (c*b) (theta*max dh (c*(1-dl))*b+
    (1+p2.o+E)*b*(E/A+(E+Sr)/Z))
  let C := (if j=0 then 0 else single Dh dl dh A Z p0 R0)+
    (if j=1 then 0 else single Yh dl dh A Z p1 R1)+rest
  let beta := max (p2.o+x) (max (if j=0 then 0 else p0.o+miss p0 R0)
    (if j=1 then 0 else p1.o+miss p1 R1))
  let N := (sq tau-sq (max 0 (beta-tau)))/2
  partOK Dh Yh B p0 && partOK Yh Dh B p1 && partOK Zh Dh B p2 &&
  (if j=2 then partOK dh Dh B pr else true) &&
  decide (j≤2 ∧ 0≤Dl ∧ Dl≤Dh ∧ 0≤Yl ∧ Yl≤Yh ∧ 0≤dl ∧ dl≤dh ∧ 0≤b ∧
    0≤P ∧ sq dh+E≤sq P ∧ 0≤R0 ∧ Dh*dh≤sq R0 ∧ 0≤R1 ∧ Yh*dh≤sq R1 ∧
    0≤R2 ∧ Zh*dh≤sq R2 ∧ 0≤Sr ∧ sq E+dh*E/4≤sq Sr ∧
    0<A ∧ A≤Z ∧ 0<tau ∧ C<N)
"""
lines=[head]
total=0
for seed,C0 in [(F('.24'),F(1)),(F('.23'),F('1.23'))]:
 sv.C0=C0;sv.B=C0+sv.E
 for j in range(3):
  n=0
  for box in leaves(seed,j):
   D,Y,Z=box[:3];d=box[j] if j<2 else box[3];dl,dh=d
   def part(a,b):
    x=sv.E+sv.root(a*b);o=sv.own(a,x);assert o is not None
    # Compare rounded ownership with the unrounded six-step chain.
    u=sv.B
    for _ in range(6):u=min(u,a/(1-x-u/2))
    assert u<=o
    return f"⟨{lit(x)},{lit(o)}⟩"
   p0=part(D[1],Y[1]);p1=part(Y[1],D[1]);p2=part(Z[1],D[1])
   pr=part(dh,D[1]) if j==2 else p0
   rr=[sv.root(dh*dh+sv.E),sv.root(D[1]*dh),sv.root(Y[1]*dh),sv.root(Z[1]*dh),sv.root(sv.E*sv.E+dh*sv.E/4)]
   args=' '.join(map(lit,[C0]))+f' {j} '+' '.join(map(lit,[D[0],D[1],Y[0],Y[1],Z[1],dl,dh]))+' '+' '.join([p0,p1,p2,pr])+' '+' '.join(map(lit,rr))
   name=f"leaf{total}"
   lines.append(f"theorem {name} : check {args} = true := by decide +kernel")
   lines.append(f"#print axioms {name}")
   n+=1;total+=1
  print("GENERATED",seed,C0,j,n)
assert total==595,total
lines.append("end V50Seed")
Path(sys.argv[1] if len(sys.argv)>1 else 'SeedScalar.lean').write_text('\n'.join(lines)+'\n')
print("PASS",total,"leaf predicates generated; no graph theorem asserted")

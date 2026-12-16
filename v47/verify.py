from fractions import Fraction as F
from math import isqrt
from itertools import combinations
from pathlib import Path
import sys
E=F(1,997);ep=E+E*E;SCALE=10**9;N=128
def root(x):
 y=x*SCALE*SCALE;n=isqrt(y.numerator//y.denominator)
 return n+int(F(n*n,SCALE*SCALE)<x)
def data(K,A,Q):
 B=(A-Q+2)*E
 def lim(j):return min(F(j-1,2*j)*B*B+ep*j*(j-1)/2,B*B+4*(j-1)*ep)
 xs=[root(lim(q)) for q in range(2,Q+1)]
 ps=[root(lim(min(K-1,2*q-2))) for q in range(2,Q+1)]
 p=root(B*B/4+ep);p3=root(B*B/12+3*ep/4)
 X=[F(x,SCALE) for x in xs];P=[F(x,SCALE) for x in ps]
 v=F(p,SCALE);w=F(p3,SCALE)
 assert all(x*x>=lim(q) and y*y>=lim(min(K-1,2*q-2)) for q,x,y in zip(range(2,Q+1),X,P))
 assert all(x<=y for x,y in zip(X,X[1:]))
 assert v*v>=B*B/4+ep and w*w>=B*B/12+3*ep/4
 return B,xs,ps,p,p3,X,P,v,w
def check(K,A,Q):
 B,xs,ps,p,p3,X,P,v,w=data(K,A,Q)
 extra=max(0,E+B/2-w)**2
 mixes=[];min_margin=None
 for i in range(N):
  lo=B*i/N;hi=B*(i+1)/N;s=B-lo;h=A*E-lo
  M1=(X[-1]+s/2)*s;M2=v*h+s*s/2;M3=w*h+s*s/2+extra
  mr=min((X[-1]+hi/2)*hi,v*A*E+hi*hi/2,w*A*E+hi*hi/2+extra)
  assert min(M1,M2,M3,h,s)>0
  a=[1-E-y-hi-mr-(s+x) for x,y in zip(X,P)]
  assert min(a)>0
  arr=[]
  for q,x,aa in zip(range(2,Q+1),X,a):
   b=B-hi+x
   gain=max(0,w*(q-1)-x) if q>=3 else F(0)
   arr.append([aa*b/M1,aa*b/M2,aa*(b+gain)/M3,aa*(q-1)/h,aa/s])
  fp=[[float(x) for x in row] for row in arr]
  # Search only; exact replay below.
  best=max(((min((t*row[j]+(10-t)*row[k])/10 for row in fp),j,k,t)
     for j,k in combinations(range(5),2) for t in range(11)))
  _,j,k,t=best
  margin=min((t*row[j]+(10-t)*row[k])/10-2 for row in arr)
  assert margin>0,(K,A,Q,i,margin)
  mixes.append((j,k,t));min_margin=margin if min_margin is None else min(min_margin,margin)
 print("EXACT",K,Q,"bands",N,"min margin",float(min_margin),flush=True)
 return xs,ps,p,p3,mixes,min_margin
head=r"""import Init
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace V47
def sq (x : Rat) : Rat := x*x
def rt (n : Nat) : Rat := (n:Rat)/1000000000
def check (K A Q p p3 : Nat) (roots : List (Nat × Nat)) (mix : List (Nat × Nat × Nat)) : Bool :=
  let E : Rat := 1/997
  let ep := E+sq E
  let B := ((A:Rat)-(Q:Rat)+2)*E
  let v := rt p
  let w := rt p3
  let extra := sq (max 0 (E+B/2-w))
  let xm := rt ((roots.getLast!).1)
  let lim := fun n : Rat => min ((n-1)*sq B/(2*n)+ep*n*(n-1)/2) (sq B+4*(n-1)*ep)
  let entries := (List.range (Q-1)).zip roots
  decide (2≤Q ∧ Q≤K ∧ 0<B ∧ sq B/4+ep≤sq v ∧ sq B/12+3*ep/4≤sq w ∧
    roots.length=Q-1 ∧ mix.length=128) &&
  entries.all (fun e =>
    let q : Rat := (e.1:Rat)+2
    let x := rt e.2.1
    let y := rt e.2.2
    decide (0≤x ∧ 0≤y ∧ x≤xm ∧ lim q≤sq x ∧ lim (min ((K:Rat)-1) (2*q-2))≤sq y)) &&
  ((List.range (Q-2)).all (fun i => decide ((roots[i]!).1≤(roots[i+1]!).1))) &&
  ((List.range 128).zip mix).all (fun ent =>
    let lo := B*(ent.1:Rat)/128
    let hi := B*((ent.1+1:Nat):Rat)/128
    let s := B-lo
    let h := (A:Rat)*E-lo
    let M1 := (xm+s/2)*s
    let M2 := v*h+sq s/2
    let M3 := w*h+sq s/2+extra
    let mr := min ((xm+hi/2)*hi) (min (v*(A:Rat)*E+sq hi/2) (w*(A:Rat)*E+sq hi/2+extra))
    let i := ent.2.1
    let j := ent.2.2.1
    let t := (ent.2.2.2:Rat)/10
    decide (0<M1 ∧ 0<M2 ∧ 0<M3 ∧ 0<h ∧ 0<s ∧ i<5 ∧ j<5 ∧ t≤1) &&
    entries.all (fun e =>
      let q := e.1+2
      let x := rt e.2.1
      let y := rt e.2.2
      let a := 1-E-y-hi-mr-(s+x)
      let b := B-hi+x
      let gain := if q≥3 then max 0 (w*((q:Rat)-1)-x) else 0
      let R := fun n : Nat =>
        match n with
        | 0 => b/M1
        | 1 => b/M2
        | 2 => (b+gain)/M3
        | 3 => ((q:Rat)-1)/h
        | _ => 1/s
      decide (0<a ∧ 2<a*(t*R i+(1-t)*R j))))
theorem surplus17 : (255:Rat)-255*255/(4*998)>238+67/998 := by decide +kernel
theorem surplus18 : (292:Rat)-292*292/(4*998)>270+71/998 := by decide +kernel
#print axioms surplus17
#print axioms surplus18
"""
lines=[head]
all_m=[]
for K,A,Q0 in [(17,254,17),(18,291,7)]:
 assert F(A+1)-F((A+1)**2,4*998)>K*(K-3)+F(4*K-1,998)
 for Q in range(2,Q0+1):
  xs,ps,p,p3,mixes,margin=check(K,A,Q);all_m.append(margin)
  name=f"k{K}q{Q}"
  roots="["+",".join(f"({x},{y})" for x,y in zip(xs,ps))+"]"
  mix="["+",".join(f"({i},{j},{t})" for i,j,t in mixes)+"]"
  lines.extend([f"theorem {name} : check {K} {A} {Q} {p} {p3} {roots} {mix} = true := by decide +kernel",f"#print axioms {name}"])
lines.append("end V47")
Path(sys.argv[1] if len(sys.argv)>1 else "LocalClasses.lean").write_text("\n".join(lines)+"\n")
print("PASS",len(all_m)*N,"intervals; min exact dimensionless margin",min(all_m),float(min(all_m)))

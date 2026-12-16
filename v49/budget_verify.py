from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys
E=F(1,997);S=10**9;B=F(".315");X=F(".157504")
assert X>=B/2>E and (X-E)**2>=(B/2-E)**2+E**2
assert 1-X-B/2>0
def root(x):
 y=x*S*S;n=isqrt(y.numerator//y.denominator)
 return n+int(F(n*n,S*S)<x)
def own(L):
 x=B
 for _ in range(5):
  y=L/(1-X-x/2)
  n=-((-y.numerator*S)//y.denominator)
  x=min(x,F(n,S))
 return int(x*S)
roots=[];ms=[]
for i in range(256):
 lo=B*i/256;hi=B*(i+1)/256
 o0=own(hi);os0=own(B-lo)
 ints=[root(hi**2+E),root(hi*(B-lo)),root(E**2+hi*E/4)]
 roots.append((o0,os0,*ints))
 o,Os,P,V,Sr=map(lambda x:F(x,S),roots[-1])
 assert P**2>=hi**2+E and V**2>=hi*(B-lo) and Sr**2>=E**2+hi*E/4
 cs=(X+Os/2)/(1-X-Os/2);x=min(X,E+V);A=1-hi-E-P;Z=1-hi
 t=(1+lo-E-P)/2-o;beta=Os+x;M=max(hi,cs*(1-lo))*(B-lo)
 C=min(cs*(B-lo),(Os/A+x/Z)*M+(1+Os+E)*(B-lo)*(E/A+(E+Sr)/Z))
 N=(t*t-max(0,beta-t)**2)/2
 assert t>0 and 0<A<=Z and N>C,(i,float(N-C))
 ms.append(N-C)
print("EXACT V49B 256 intervals",float(min(ms)),min(ms))
assert int(B*997)+1==315 and 998+110-2-315==791
assert 1+(107675+790)//791==138 and 109669-2*(998-138)+1==107950
head="""import Init
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace V49B
def sq (x : Rat) : Rat := x*x
def rt (n : Nat) : Rat := (n:Rat)/1000000000
def B : Rat := 315/1000
def X : Rat := 157504/1000000
-- A finite chain of rational upper bounds. The final witness is obtained
-- by upward rounding, whose inequality is checked independently below.
def step (L u : Rat) : Rat := min u (L/(1-X-u/2))
def ownRaw (L : Rat) : Rat := step L (step L (step L (step L (step L B))))
def check (roots : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  let E : Rat := 1/997
  decide (E<B/2 ∧ B/2≤X ∧ sq (B/2-E)+sq E≤sq (X-E) ∧ 0<1-X-B/2 ∧ roots.length=256) &&
  ((List.range 256).zip roots).all (fun ent =>
    let lo := B*(ent.1:Rat)/256
    let hi := B*((ent.1+1:Nat):Rat)/256
    let o := rt ent.2.1
    let Os := rt ent.2.2.1
    let P := rt ent.2.2.2.1
    let V := rt ent.2.2.2.2.1
    let Sr := rt ent.2.2.2.2.2
    let cs := (X+Os/2)/(1-X-Os/2)
    let x := min X (E+V)
    let A := 1-hi-E-P
    let Z := 1-hi
    let t := (1+lo-E-P)/2-o
    let beta := Os+x
    let M := max hi (cs*(1-lo))*(B-lo)
    let C := min (cs*(B-lo)) ((Os/A+x/Z)*M+(1+Os+E)*(B-lo)*(E/A+(E+Sr)/Z))
    let N := (sq t-sq (max 0 (beta-t)))/2
    decide (ownRaw hi≤o ∧ ownRaw (B-lo)≤Os ∧ 0≤o ∧ o≤B ∧ 0≤Os ∧ Os≤B ∧
      sq hi+E≤sq P ∧ hi*(B-lo)≤sq V ∧ sq E+hi*E/4≤sq Sr ∧
      0<A ∧ A≤Z ∧ 0<t ∧ C<N))
theorem goodColours998 (g : Nat) (h : 107675≤791*(g-1)) : 138≤g := by omega
theorem componentCount998 (g c F : Nat) (hg : 138≤g) (hg2 : g≤998) (hc : 1≤c)
    (h : 109669+c≤F+2*(998-g)) : 107950≤F := by omega
#print axioms goodColours998
#print axioms componentCount998
"""
# Check final rounded witnesses also against five unrounded steps.
for i,(o,Os,*_) in enumerate(roots):
 for L,w in [(B*(i+1)/256,o),(B-B*i/256,Os)]:
  u=B
  for k in range(5):u=min(u,L/(1-X-u/2))
  assert u<=F(w,S)
rlist="["+",".join("("+",".join(map(str,x))+")" for x in roots)+"]"
Path(sys.argv[1] if len(sys.argv)>1 else "BudgetScalar.lean").write_text(head+"\ntheorem budget : check "+rlist+" = true := by decide +kernel\n#print axioms budget\nend V49B\n")

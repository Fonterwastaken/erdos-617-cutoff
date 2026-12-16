from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys
E=F(1,997);S=10**9;N=256
def root(x):
 y=x*S*S;n=isqrt(y.numerator//y.denominator)
 return n+int(F(n*n,S*S)<x)
head="""import Init
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace V49
def sq (x : Rat) : Rat := x*x
def rt (n : Nat) : Rat := (n:Rat)/1000000000
def check (B a X O : Rat) (roots : List (Nat × Nat × Nat)) : Bool :=
  let E : Rat := 1/997
  let den := 1-X-O/2
  let c0 := (X+O/2)/den
  decide (0<E ∧ E<a ∧ a<1 ∧ a≤X ∧ sq (X-E)≥sq (a-E)+sq E ∧
    0<O ∧ O≤B ∧ 0<den ∧ a≤X+O/2 ∧ a≤B ∧
    (O=B ∨ (O*(1-X-O/2)>a ∧ B*(1-X-B/2)>a)) ∧ roots.length=256) &&
  ((List.range 256).zip roots).all (fun ent =>
    let lo := a*(ent.1:Rat)/256
    let hi := a*((ent.1+1:Nat):Rat)/256
    let P := rt ent.2.1
    let x := min X (E+rt ent.2.2.1)
    let Sr := rt ent.2.2.2
    let Z := 1-hi
    let A := 1-hi-E-P
    let t := (1+lo-E-P)/2-min O (hi/den)
    let beta := O+x
    let M := c0*(1-lo)*(B-lo)
    let C := min (c0*(B-lo)) ((O/A+x/Z)*M+(1+O+E)*(B-lo)*(E/A+(E+Sr)/Z))
    let N := (sq t-sq (max 0 (beta-t)))/2
    decide (sq hi+E≤sq P ∧ a*hi≤sq (rt ent.2.2.1) ∧ sq E+hi*E/4≤sq Sr ∧
      0<A ∧ A≤Z ∧ 0<t ∧ C<N))
theorem goodColours998 (g : Nat) (h : 107675≤873*(g-1)) : 125≤g := by omega
theorem componentCount998 (g c F : Nat) (hg : 125≤g) (hg2 : g≤998) (hc : 1≤c)
    (h : 109669+c≤F+2*(998-g)) : 107924≤F := by omega
#print axioms goodColours998
#print axioms componentCount998
"""
lines=[head]
for name,v in [('ordinary',('1.002','.1135','.113505','.1391')),('allColours',('1.112','.1095','.109505','.133')),('minimumBudget',('.233','.233','.233003','.233'))]:
 B,a,X,O=map(F,v)
 assert E<a<=X and (X-E)**2>=(a-E)**2+E**2
 assert 0<O<=B and a<=B and (O==B or (O*(1-X-O/2)>a and B*(1-X-B/2)>a))
 den=1-X-O/2;c0=(X+O/2)/den
 assert den>0
 ms=[];roots=[]
 for i in range(N):
  lo=a*i/N;hi=a*(i+1)/N
  ints=[root(hi**2+E),root(a*hi),root(E**2+hi*E/4)]
  roots.append(ints);P,V,Sr=map(lambda x:F(x,S),ints)
  assert P**2>=hi**2+E and V**2>=a*hi and Sr**2>=E**2+hi*E/4
  x=min(X,E+V);Z=1-hi;A=1-hi-E-P;t=(1+lo-E-P)/2-min(O,hi/den);beta=O+x
  M=c0*(1-lo)*(B-lo)
  C=min(c0*(B-lo),(O/A+x/Z)*M+(1+O+E)*(B-lo)*(E/A+(E+Sr)/Z))
  N0=(t*t-max(0,beta-t)**2)/2
  assert 0<A<=Z and t>0 and N0>C,(v,i,float(N0-C))
  ms.append(N0-C)
 def lit(x):return f'({x.numerator}/{x.denominator})'
 rlit="["+",".join("("+",".join(map(str,x))+")" for x in roots)+"]"
 lines.extend([f"theorem {name} : check {' '.join(map(lit,[B,a,X,O]))} {rlit} = true := by decide +kernel",f"#print axioms {name}"])
 print("EXACT",name,N,float(min(ms)),min(ms))
r=998;b0=int(F(".1095")*(r-1))+1;d0=int(F(".233")*(r-1))+1
n=(b0-2)*(r-1)-1;d=r+b0-2-d0;g=1+(n+d-1)//d
assert (b0,d0,n,d,g)==(110,233,107675,873,125)
assert b0*(r-1)-1-2*(r-g)+1==107924
print("PASS",3*N,"intervals; colour count",g,"full components",107924)
lines.append("end V49")
Path(sys.argv[1] if len(sys.argv)>1 else "ReceiverScalar.lean").write_text("\n".join(lines)+"\n")

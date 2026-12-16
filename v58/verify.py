from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys
E=F(1,997);B,a,X,O=map(F,['1.002','.047','.047012','.052']);den=1-X-O/2;c0=(X+O/2)/den
scale=10**9
def root(x):
 y=x*scale*scale;n=isqrt(y.numerator//y.denominator)
 z=n+int(F(n*n,scale*scale)<x)
 assert F(z,scale)**2>=x
 return z
assert E<a<=X and (X-E)**2>=(a-E)**2+E*E
assert 0<O<=B and O*(1-X-O/2)>a and B*(1-X-B/2)>a and den>0
roots=[];margins=[]
for i in range(128):
 lo=a*i/128;hi=a*(i+1)/128
 z=[root(hi*hi+E),root(a*hi),root(E*E+hi*E/4)];roots.append(z)
 P,V,Sr=[F(v,scale) for v in z]
 Z=1-hi;A=1-hi-E-P;x=min(X,E+V);tau=(1+lo-E-P)/2-min(O,hi/den);beta=O+x
 C=min(c0*(B-lo),(O/A+x/Z)*c0*(1-lo)*(B-lo)+(1+O+E)*(B-lo)*(E/A+(E+Sr)/Z))
 assert 0<A<=Z and tau>0 and beta>0
 margin=2*tau/beta-2*C/(beta*beta)-F(123,20)
 assert margin>0
 margins.append(margin)
print('EXACT V58 payment factor 123/20 on 128 intervals; min extra ratio',float(min(margins)),min(margins))
assert F('.176')*997>170 and (F('.057')**2-F('.047')**2)*997>1
assert F(100,103)<1 and F(60,103)<F('.72')
print('PASS: quantitative reserve, slack <=5 no overflow, saturated selector cost and cross bounds')
q=X+O
assert 1-q==F(900988,1000000)
assert all((1-q)*(t+1)>t for t in range(10))
assert F(123,103)*q<F('.119')
assert 6*F('.119')<F('.72')
print('PASS: cheap boundary Hall cuts of slack <=9; conditional cheap saturation at slack <=6')
head="""import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace V58Scalar
def sq (x : Rat) : Rat := x*x
def rt (n : Nat) : Rat := (n:Rat)/1000000000
def check (roots : List (Nat × Nat × Nat)) : Bool :=
  let E : Rat := 1/997
  let B : Rat := 1002/1000
  let a : Rat := 47/1000
  let X : Rat := 47012/1000000
  let O : Rat := 52/1000
  let den := 1-X-O/2
  let c0 := (X+O/2)/den
  decide (0<E ∧ E<a ∧ a≤X ∧ sq (X-E)≥sq (a-E)+sq E ∧
    0<O ∧ O≤B ∧ 0<den ∧ O*(1-X-O/2)>a ∧ B*(1-X-B/2)>a ∧ roots.length=128) &&
  ((List.range 128).zip roots).all (fun ent =>
    let lo := a*(ent.1:Rat)/128
    let hi := a*((ent.1+1:Nat):Rat)/128
    let P := rt ent.2.1
    let V := rt ent.2.2.1
    let Sr := rt ent.2.2.2
    let A := 1-hi-E-P
    let Z := 1-hi
    let x := min X (E+V)
    let tau := (1+lo-E-P)/2-min O (hi/den)
    let beta := O+x
    let C := min (c0*(B-lo)) ((O/A+x/Z)*c0*(1-lo)*(B-lo)+
      (1+O+E)*(B-lo)*(E/A+(E+Sr)/Z))
    decide (sq hi+E≤sq P ∧ a*hi≤sq V ∧ sq E+hi*E/4≤sq Sr ∧
      0<A ∧ A≤Z ∧ 0<tau ∧ 0<beta ∧ 2*tau*beta-2*C>(123:Rat)/20*sq beta))
set_option maxHeartbeats 0 in
"""
rlist="["+",".join("("+",".join(map(str,x))+")" for x in roots)+"]"
tail="""
theorem reserveFactor (s c C tau beta : Rat) (hb : 0<beta) (hc : 0<c) (hcap : c≤C)
    (hs : s≥2*tau*(c/beta)-2*sq (c/beta))
    (hprice : (123:Rat)/20*sq beta<2*tau*beta-2*C) :
    (123:Rat)/20*c<s := by
  have hdiff : 0 < 2*tau*beta-2*c-(123:Rat)/20*sq beta := by linarith
  have hpos := mul_pos hc hdiff
  have heq : 2*tau*(c/beta)-2*sq (c/beta)-(123:Rat)/20*c =
      c*(2*tau*beta-2*c-(123:Rat)/20*sq beta)/sq beta := by
    unfold sq
    field_simp [ne_of_gt hb]
  have he : 0 < 2*tau*(c/beta)-2*sq (c/beta)-(123:Rat)/20*c := by
    rw [heq]
    exact div_pos hpos (mul_pos hb hb)
  linarith
theorem sumBudget (M S e t : Rat)
    (hS : S=M+e*t) (hp : (123:Rat)/20*M≤S) :
    103*M≤20*e*t := by linarith
theorem integerSlack (M t R n : Nat)
    (h : 103*M≤20*R*t) (hn : n≤t+M) :
    103*n≤(20*R+103)*t := by
  have h1 := Nat.mul_le_mul_left 103 hn
  rw [Nat.mul_add] at h1
  rw [Nat.add_mul]
  omega
theorem listSafety (R b m : Rat) (hR : 997≤R)
    (hb : b≤47/1000*R) (hm : m≤18/25*R) :
    57/1000*R < R+1-b-m-171 := by linarith
theorem crossingSafety (R : Rat) (hR : 997≤R) :
    sq (47/1000*R)+R < sq (57/1000*R) := by
  have hp : 0<R := by linarith
  have h1 : 0 < (104/100000:Rat)*R-1 := by linarith
  have h2 := mul_pos hp h1
  unfold sq
  nlinarith
theorem boundaryBudget (e t F ci ce s : Rat) (he : 0<e) (hi : 0≤ci)
    (hs : s=ci+ce+e*(t-F)) (hp : (123:Rat)/20*ci≤s)
    (hx : ce≤(99012:Rat)/1000000*e*F) :
    (900988:Rat)/1000000*F≤t := by
  by_contra hn
  have hh : t-(900988:Rat)/1000000*F<0 := by linarith
  have hh2 := mul_neg_of_pos_of_neg he hh
  nlinarith
theorem boundaryCutSmall (t F : Nat) (ht : t≤9)
    (h : 900988*F≤1000000*t) : F≤t := by omega
theorem filledCost (e t ci ce s : Rat)
    (hs : s=ci+ce) (hp : (123:Rat)/20*ci≤s)
    (hx : ce≤(99012:Rat)/1000000*e*t) :
    ci+ce≤(123:Rat)/103*((99012:Rat)/1000000)*e*t := by linarith
theorem filledSix : (123:Rat)/103*(99012/1000000)*6<18/25 := by decide +kernel
#print axioms boundaryBudget
#print axioms boundaryCutSmall
#print axioms filledCost
#print axioms filledSix
#print axioms payment
#print axioms reserveFactor
#print axioms sumBudget
#print axioms integerSlack
#print axioms listSafety
#print axioms crossingSafety
end V58Scalar
"""
Path(sys.argv[1] if len(sys.argv)>1 else 'Payment.lean').write_text(head+"theorem payment : check "+rlist+" = true := by decide +kernel\\n".replace("\\n","\n")+tail)

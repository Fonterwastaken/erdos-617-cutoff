"""Candidate downstream tangent integration on a fresh reconstructed 9300 tree.

Only seven positive residual guards are weakened. Six explicit half-rank guards
are added. Original negative guards, rank term, lower beta bounds and pricing
constants remain unchanged. The original 9300 branch is never modified.
A successful text transformation is not a kernel proof.
"""
from pathlib import Path
import re,sys
root=Path(sys.argv[1])/"New617"
def edit(s,a,b,n=1):
    assert s.count(a)==n,(a,s.count(a),n)
    return s.replace(a,b)
def file(name,fn):
    p=root/(name+".lean");s=p.read_text();p.write_text(fn(s))
caps={
"tangentBase1":"eps*base.T 1 ≤ 1/2",
"tangentBaseX":"eps*base.T x ≤ 1/2",
"tangentCoarse":"eps*(coarse.T x+surcharge*A) ≤ 1/2",
"tangentAux":"eps*(K+0.75*(coarse.T x+surcharge*A-K)) ≤ 1/2",
"tangentSingle":"eps*single.T x ≤ 1/2",
"tangentTwo":"eps*two.T x ≤ 1/2"}
def config(s):
    for name in ("bx","b1","upos","cpos","apos","s0","t0"):
        pat=r"(?m)^  "+name+r" : (.*)$"
        line=re.search(pat,s).group(0)
        if name=="b1":new=line.replace("1+eps*","eps*",1)
        else:new=line.replace("x^2+eps*","eps*",1)
        assert new!=line,name
        s=edit(s,line,new)
    return edit(s,"\nend CaseA","\n"+"\n".join(f"  {n} : {v}" for n,v in caps.items())+"\nend CaseA")
file("Config",config)
# Existing 9300 data still satisfy the weaker guards. Add explicit rank certificates.
for p in root.glob("Table*.lean"):
    s=p.read_text()
    count=len(re.findall(r"(?m)^def band\d+_\d+ : Setup where",s))
    fields="".join(f"  {n} := by norm_num [eps, Scale.T]\n" for n in caps)
    s,n=re.subn(r"(?m)^(  tpaid := [^\n]+\n)",lambda m:m[0]+fields,s)
    assert n==count and count>0,(p,n,count)
    p.write_text(s)
def base(s):
    s=edit(s,"public import New617.Energy","public import New617.Energy\npublic import FrameTangent")
    helper="""omit [Fintype V] in
private lemma halfRank_mono {s : Scale} {x y : ℝ} (cp : 0 ≤ s.c) (xy : x ≤ y)
    (cap : eps*s.T y ≤ 1/2) : eps*s.T x ≤ 1/2 := by
  apply le_trans _ cap
  apply mul_le_mul_of_nonneg_left _ (by norm_num [eps])
  unfold Scale.T
  linarith only [mul_le_mul_of_nonneg_left xy cp]

"""
    s=edit(s,"lemma baseMoment {s : Scale}",helper+"lemma baseMoment {s : Scale}")
    s=edit(s,"(lo : F.d ≤ z) (nn : 0 ≤ z) (b : ℝ)","(lo : F.d ≤ z) (nn : 0 ≤ z) (cap : eps*s.T z ≤ 1/2) (b : ℝ)")
    s=edit(s,"(pos : 0 ≤ F.d → z^2 + eps*(s.T z^2-u.N) ≤ b)","(pos : 0 ≤ F.d → eps*(s.T z^2-u.N) ≤ b)")
    s=edit(s,"F.moment val (Q:=L*s.RQ z)","F.moment_tangent val (Q:=L*s.RQ z)")
    s=edit(s,"(by rw [eq];simpa using ll.2)","(by rw [eq];simpa using ll.2) cap")
    old="""  rcases le_total F.d (∑ i ∈ F.L, q i*F.a i) with m|m
  · rcases neg with a|⟨o,a⟩
    · have x := pow_le_pow_left₀ (sub_nonneg.mpr m) (sub_le_sub_right g F.d) 2
      rw [← mul_assoc,sub_sq_comm] at x;rw [add_assoc];exact add_le_add_right ((add_le_add_left x _).trans a) _
    have x := pow_le_pow_left₀ (sub_nonneg.mpr m) ((sub_le_self _ o).trans g) 2
    rw [← mul_assoc,sub_sq_comm] at x;rw [add_assoc];exact add_le_add_right ((add_le_add_left x _).trans a) _
  have x := pow_le_pow_left₀ (sub_nonneg.mpr m) ((sub_le_self _ n).trans lo) 2
  linarith only [x,pos (n.trans m)]"""
    new="""  rcases le_total F.d (∑ i ∈ F.L, q i*F.a i) with m|m
  · rw [max_eq_right (sub_nonneg.mpr m)]
    rcases neg with a|⟨o,a⟩
    · have x := pow_le_pow_left₀ (sub_nonneg.mpr m) (sub_le_sub_right g F.d) 2
      linarith only [x,a]
    have x := pow_le_pow_left₀ (sub_nonneg.mpr m) ((sub_le_self _ o).trans g) 2
    linarith only [x,a]
  rw [max_eq_left (sub_nonpos.mpr m)]
  linarith only [pos (n.trans m)]"""
    s=edit(s,old,new)
    s=edit(s,"(p : F.Route s F.L (fun _ => ∅)) (dx : F.d ≤ u.x)\n    (neg :","(p : F.Route s F.L (fun _ => ∅)) (dx : F.d ≤ u.x)\n    (cap : eps*s.T u.x ≤ 1/2)\n    (neg :")
    s=edit(s,"(pos : u.x^2+eps*(s.T u.x^2-u.N) ≤ 2*E)","(pos : eps*(s.T u.x^2-u.N) ≤ 2*E)")
    s=edit(s,"F.baseMoment fit hl p dx u.xp.le _","F.baseMoment fit hl p dx u.xp.le cap _")
    s=edit(s,"apply F.baseMoment fit hl p d le_rfl","apply F.baseMoment fit hl p d le_rfl (halfRank_mono fit.cp.le u.xp.le cap)")
    # Both the scalar tilt helper and simultaneous consumer use the new positive guard.
    s=edit(s,"(pos : u.x^2+eps*((s.T u.x+δ*u.A)^2-u.N) ≤ 2*E)","(pos : eps*((s.T u.x+δ*u.A)^2-u.N) ≤ 2*E)",2)
    s=edit(s,"(d-u.a*R)^2 + eps*(((s.T (if 0 ≤ d then u.x else d)+δ*u.A)-c*R)^2-u.N) ≤ 2*E","(max 0 (u.a*R-d))^2 + eps*(((s.T (if 0 ≤ d then u.x else d)+δ*u.A)-c*R)^2-u.N) ≤ 2*E")
    s=edit(s,"    · have ss := pow_le_pow_left₀","    · rw [max_eq_right (sub_nonneg.mpr h)]\n      have ss := pow_le_pow_left₀")
    s=edit(s,"    have sq := pow_le_pow_left₀ (sub_nonneg.mpr h)\n      ((sub_le_self _ (mul_nonneg u.ap.le rp)).trans dx) 2","    rw [max_eq_left (sub_nonpos.mpr h)]")
    s=edit(s,"linarith only [sq,mul_le_mul_of_nonneg_left t ep,pos]","linarith only [mul_le_mul_of_nonneg_left t ep,pos]")
    s=edit(s,"  have dz := le_of_not_ge dd\n  have rh","  have dz := le_of_not_ge dd\n  rw [max_eq_right (show 0 ≤ u.a*R-d by linarith only [mul_nonneg u.ap.le rp,dz])]\n  have rh")
    s=edit(s,"(slope : v = 0 ∨ (v = s.B ∧ s.B*(1-u.paid) ≤ s.R ∧ s.B*(1-u.paid)+(s.h-s.B)*u.A ≤ s.R))\n    (neg0","(slope : v = 0 ∨ (v = s.B ∧ s.B*(1-u.paid) ≤ s.R ∧ s.B*(1-u.paid)+(s.h-s.B)*u.A ≤ s.R))\n    (half : eps*(s.T u.x+δ*u.A) ≤ 1/2)\n    (neg0")
    s=edit(s,"  obtain ⟨b,n,g⟩ := F.moment val (Q:=L*P)","""  have rn : 0 ≤ R := div_nonneg
    (sum_nonneg fun i hi => mul_nonneg (val i hi).1 (F.a0 hi)) u.ap.le
  have zz : (if 0 ≤ F.d then u.x else F.d) ≤ u.x := by split; exact le_rfl; exact dx
  have tt : s.T (if 0 ≤ F.d then u.x else F.d)+δ*u.A-c*R ≤ s.T u.x+δ*u.A := by
    unfold Scale.T
    linarith only [mul_le_mul_of_nonneg_left zz fit.cp.le,mul_nonneg tp rn]
  have half' : eps*(s.T (if 0 ≤ F.d then u.x else F.d)+δ*u.A-c*R) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left tt (by norm_num [eps])).trans half
  obtain ⟨b,n,g⟩ := F.moment_tangent val (Q:=L*P)""")
    s=edit(s,"hp.le]) ht\n  have rp","hp.le]) ht half'\n  have rp")
    s=edit(s,"?_ ?_ ?_ u.slope ?_ ?_ ?_ ?_ ?_","?_ ?_ ?_ u.slope ?_ ?_ ?_ ?_ ?_ ?_")
    s=edit(s,"  · rw [price];exact u.aneg0","  · rw [price];exact u.tangentAux\n  · rw [price];exact u.aneg0")
    s=edit(s,"  by_contra! h\n  have d0","  by_cases cap : u.A+eps ≤ u.x\n  · exact F.mass_major cap\n  by_contra! h\n  have d0")
    s=edit(s,"interval h.le d1 1 0","interval h.le d1 0 0")
    s=edit(s,"p le_rfl d0\n    (max (F.d^2+eps*(u.base.T F.d^2-u.N))","p le_rfl d0\n    (halfRank_mono u.fg.cp.le d1 u.tangentBase1)\n    (max (eps*(u.base.T F.d^2-u.N))")
    s=edit(s,"max_choice (F.d^2+eps*(u.base.T F.d^2-u.N))","max_choice (eps*(u.base.T F.d^2-u.N))")
    return s
file("Base",base)
def refined(s):
    s=edit(s,"p dx u.uneg u.upos u.upos'","p dx u.tangentBaseX u.uneg u.upos u.upos'")
    return edit(s,"u.tiltB u.slope u.cneg0","u.tiltB u.slope u.tangentCoarse u.cneg0")
file("Refined",refined)
def fee(s):
    s=edit(s,"(C : ℝ) (neg : 2*u.U+","(C : ℝ) (half : eps*s.T u.x ≤ 1/2) (neg : 2*u.U+")
    s=edit(s,"(pos : 2*u.U+u.x^2+eps*(s.T u.x^2-u.N) ≤ 2*C)","(pos : 2*u.U+eps*(s.T u.x^2-u.N) ≤ 2*C)")
    s=edit(s,"F.errorBound val","F.errorBound_tangent val")
    return edit(s,"weighted (by linarith only [sz,eq,up,bounds.2])\n    (by linarith only [neg]) (by linarith only [pos]) state.dx","weighted (by linarith only [sz,eq,up,bounds.2]) half\n    (by linarith only [neg]) (by linarith only [pos])")
file("Fee",fee)
def extend(s):
    s=edit(s,"(quota : (j:ℝ)*u.lam = a.v) (jn : 1 ≤ j)","(quota : (j:ℝ)*u.lam = a.v) (jn : 1 ≤ j)\n    (half : eps*a.T u.x ≤ 1/2)")
    s=edit(s,"(pos : 2*u.U+u.x^2+eps*(a.T u.x^2-u.N) ≤ 2*C)","(pos : 2*u.U+eps*(a.T u.x^2-u.N) ≤ 2*C)")
    return edit(s,"C neg pos\n  have w","C half neg pos\n  have w")
file("Extend",extend)
def tests(s):
    s=edit(s,"le_rfl (by simpa using u.s1) u.s0","le_rfl u.tangentSingle (by simpa using u.s1) u.s0")
    return edit(s,"(by decide) (by simpa using u.t1) u.t0","(by decide) u.tangentTwo (by simpa using u.t1) u.t0")
file("Tests",tests)
print("Candidate source integration: seven weakened positive guards, six explicit rank caps; no kernel claim.")

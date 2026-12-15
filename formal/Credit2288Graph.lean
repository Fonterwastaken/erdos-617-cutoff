module
public import Credit2288Bands
public import New617.DeficitAssign
@[expose] public section
noncomputable section
open Finset Davis617 CaseA Row617.Exchange
open scoped Classical
namespace Credit2288

variable {V : Type*} [Fintype V] (M : Model V) {r : ℕ}

private def nf (S : Finset V) : ℝ := M.ρ^2 * rect (gap M.G) S S / 2

omit [Fintype V] in
private lemma nf_floor (rate : M.ρ*r=1) (low : Floor M.G r) (S : Finset V) :
    (1-M.ρ)*(M.mass S-1) ≤ nf M S := by
  calc
    _ = (M.ρ*(r:ℝ)-M.ρ)*(M.ρ*(S.card:ℝ)-M.ρ*(r:ℝ)) := by rw [rate]; rfl
    _ = M.ρ^2/2*(2*((r:ℝ)-1)*((S.card:ℝ)-r)) := by ring
    _ ≤ _ := by
      unfold nf
      linarith only [mul_le_mul_of_nonneg_left (low S) (show 0 ≤ M.ρ^2/2 by positivity)]

omit [Fintype V] in
private lemma nf_union {B S : Finset V} (dis : Disjoint B S) :
    nf M (B∪S) = nf M B + nf M S + M.ρ^2*rect (gap M.G) B S := by
  unfold nf
  rw [gap_union dis]
  ring

omit [Fintype V] in
private lemma nf_within (S : Finset V) :
    nf M S ≤ ((M.mass S)^2-M.ρ*M.mass S)/2 := by
  unfold nf CaseA.Model.mass
  linarith only [mul_le_mul_of_nonneg_left (within M.G S)
    (show 0 ≤ M.ρ^2/2 by positivity)]

omit [Fintype V] in
private lemma cross_bound {C S : Finset V} {w : ℝ}
    (bd : ∀ x ∈ S, M.ρ*((holes M.G C x).card:ℝ) ≤ w) :
    M.ρ^2*rect (gap M.G) C S ≤ w*M.mass S := by
  have eq : rect (gap M.G) C S = ∑ x ∈ S, ((holes M.G C x).card:ℝ) := by
    unfold rect
    rw [sum_comm]
    exact sum_congr rfl fun x _ => gap_sum C x
  have h := sum_le_sum bd
  rw [sum_const,nsmul_eq_mul] at h
  calc
    _ = M.ρ*(∑ x ∈ S, M.ρ*((holes M.G C x).card:ℝ)) := by
      rw [eq, ← mul_sum]
      ring
    _ ≤ M.ρ*((S.card:ℝ)*w) := mul_le_mul_of_nonneg_left h M.pos.le
    _ = _ := by unfold CaseA.Model.mass; ring

private lemma assigned_upper {C X : Finset V} {w : ℝ}
    (cl : M.G.IsClique (C:Set V)) (dis : Disjoint C X)
    (bd : ∀ x ∈ X, M.ρ*((holes M.G C x).card:ℝ) ≤ w) :
    nf M (C∪X) ≤ w*M.mass X+(M.mass X)^2/2 := by
  have eq := nf_union M dis
  have zero : nf M C = 0 := by simp [nf,gap_clique cl]
  linarith only [eq,zero,nf_within M X,cross_bound M bd,
    mul_nonneg M.pos.le (M.mass_nn X)]

private lemma assigned_cap {C X : Finset V} {w A u z : ℝ}
    (rate : M.ρ*r=1) (low : Floor M.G r) (re : M.ρ ≤ e)
    (cl : M.G.IsClique (C:Set V)) (dis : Disjoint C X)
    (eq : M.mass C=1-z) (bd : ∀ x ∈ X, M.ρ*((holes M.G C x).card:ℝ) ≤ w)
    (wp : 0 < w) (Ap : 0 < A) (zu : z ≤ u)
    (cap : w*A+A^2/2 < (1-e)*(A-u)) (der : 0 < 1-2*e-w-A) :
    M.mass X ≤ A := by
  by_contra! large
  let L : ℕ := ⌊A/M.ρ⌋₊
  have hi : (L:ℝ) ≤ A/M.ρ := Nat.floor_le (div_nonneg Ap.le M.pos.le)
  have lo : A/M.ρ < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have top : M.ρ*(L:ℝ) ≤ A := by
    have h := (le_div_iff₀ M.pos).mp hi
    linarith only [h]
  have bot : A < M.ρ*((L:ℝ)+1) := by
    have h := (div_lt_iff₀ M.pos).mp lo
    linarith only [h]
  have enough : L+1 ≤ X.card := by
    by_contra! h
    have t := mul_le_mul_of_nonneg_left
      (show (X.card:ℝ) ≤ L by exact_mod_cast (show X.card ≤ L by omega)) M.pos.le
    change A < M.ρ*(X.card:ℝ) at large
    linarith only [top,t,large]
  obtain ⟨S,ss,sz⟩ := exists_subset_card_eq enough
  have ds := dis.mono_right ss
  have mass_eq : M.mass S = M.ρ*((L:ℝ)+1) := by unfold CaseA.Model.mass; rw [sz,Nat.cast_add,Nat.cast_one]
  have lower := nf_floor M rate low (C∪S)
  rw [M.mass_add ds,eq] at lower
  have upper := assigned_upper M cl ds (fun x hx => bd x (ss hx))
  exact cap_conflict (s:=M.mass S) M.pos re wp Ap zu
    (by rw [mass_eq];exact bot) (by rw [mass_eq];linarith only [top])
    cap der (by
      have h := lower.trans upper
      convert h using 1; ring)

omit [Fintype V] in
private lemma holes_filled {C B : Finset V} (sub : C ⊆ B) (x : V) :
    M.ρ*((holes M.G B x).card:ℝ) ≤
      M.ρ*((holes M.G C x).card:ℝ)+M.mass (B\C) := by
  have eq := holes_union M.G (show Disjoint C (B\C) from sdiff_disjoint.symm) x
  rw [union_sdiff_of_subset sub] at eq
  have eq' : ((holes M.G B x).card:ℝ) = (holes M.G C x).card+(holes M.G (B\C) x).card := by exact_mod_cast eq
  have bd := mul_le_mul_of_nonneg_left
    (show ((holes M.G (B\C) x).card:ℝ) ≤ (B\C).card by exact_mod_cast card_le_card (filter_subset ..)) M.pos.le
  unfold CaseA.Model.mass
  -- The cardinal identity is a natural-number equality before casting.
  rw [eq',mul_add]
  linarith only [bd]

private lemma pay_small_marks {C B S : Finset V} {W q z y : ℝ}
    (rate : M.ρ*r=1) (low : Floor M.G r) (sub : C ⊆ B)
    (dis : Disjoint B S) (eq : M.mass B=1-z+y) (yx : M.mass (B\C)=y)
    (marks : ∀ x ∈ S, M.ρ*((holes M.G C x).card:ℝ) ≤ (1-z+W)/2)
    (room : M.mass S ≤ 1+z-W-2*q-2*y-M.ρ) :
    (1-M.ρ)*(y-z)+q*M.mass S ≤ nf M B := by
  have lo := nf_floor M rate low (B∪S)
  rw [M.mass_add dis,eq,nf_union M dis] at lo
  have cb := cross_bound M (C:=B) (S:=S) (w:=(1-z+W)/2+y)
    (fun x hx => by have h := holes_filled M sub x; rw [yx] at h; linarith only [h,marks x hx])
  have t := mul_nonneg (M.mass_nn S) (sub_nonneg.mpr room)
  nlinarith only [lo,cb,nf_within M S,t]

omit [Fintype V] in
private lemma marked_charge {B L : Finset V} (charge : V → ℝ)
    (nn : ∀ x, 0 ≤ charge x)
    (bd : ∀ x ∈ B∩L, M.ρ*((holes M.G B x).card:ℝ) ≤ charge x)
    (hit : ∀ x ∈ B, ∀ y ∈ B, x ∉ L → y ∉ L → touch M.G x y) :
    nf M B ≤ M.ρ*∑ x ∈ B, charge x := by
  let U := B\L
  let T := B∩L
  have dis : Disjoint U T := disjoint_left.mpr fun _ h t => (mem_sdiff.mp h).2 (mem_inter.mp t).2
  have eq : U∪T=B := by ext; simp [U,T]
  have cl : M.G.IsClique (U:Set V) := by
    intro x hx y hy ne
    exact (hit x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
      (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2).resolve_left ne
  have decomp := gap_union (G:=M.G) dis
  rw [eq,gap_clique cl] at decomp
  have non : 0 ≤ rect (gap M.G) T T := by
    unfold rect
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold gap; split <;> norm_num
  have total : rect (gap M.G) U T + rect (gap M.G) T T = rect (gap M.G) B T := by
    unfold rect
    rw [← sum_union dis,eq]
  have first : nf M B ≤ M.ρ^2*rect (gap M.G) B T := by
    unfold nf
    have h : rect (gap M.G) B B ≤ 2*rect (gap M.G) B T := by linarith only [decomp,non,total]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ M.ρ^2/2 by positivity)]
  have sum : rect (gap M.G) B T = ∑ x ∈ T, ((holes M.G B x).card:ℝ) := by
    unfold rect
    rw [sum_comm]
    exact sum_congr rfl fun x _ => gap_sum B x
  have upper := sum_le_sum (s:=T) bd
  have larger := sum_le_sum_of_subset_of_nonneg (show T ⊆ B from inter_subset_left) (f:=charge) (fun x _ _ => nn x)
  calc
    _ ≤ M.ρ^2*rect (gap M.G) B T := first
    _ = M.ρ*(∑ x ∈ T, M.ρ*((holes M.G B x).card:ℝ)) := by rw [sum,← mul_sum]; ring
    _ ≤ M.ρ*(∑ x ∈ T, charge x) := mul_le_mul_of_nonneg_left upper M.pos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left larger M.pos.le

/-- Full weighted pair-credit bridge. No extra graph axioms or sorry.
This source is a proof candidate until its kernel replay is green. -/
theorem deficit_weighted (hr : 3800 ≤ r) (hn : Fintype.card V=r^2+1)
    (rate : M.ρ*r=1) (floor : M.Floors r) {P : Finset V} (piv : Pivots M.G P r) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ g <
      (1-M.mass (singles M.G P i))+(1-M.mass (singles M.G P j)) := by
  let C := singles M.G P
  let z := fun j => 1-M.mass (C j)
  have re : M.ρ ≤ e := by
    have h := mul_le_mul_of_nonneg_left (show (3800:ℝ) ≤ r by exact_mod_cast hr) M.pos.le
    change M.ρ ≤ 1/(3800:ℝ)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<3800)).mpr
    linarith only [h,rate]
  obtain ⟨nn,total,_⟩ := M.deficits piv hn rate
  have low := M.row_floor rate floor
  by_contra! no
  obtain ⟨i,ip,top⟩ := P.exists_max_image z (card_pos.mp (by rw [piv.size];omega))
  have er : (P.erase i).card + 1 = r := (card_erase_add_one ip).trans piv.size
  obtain ⟨j,jp⟩ := card_pos.mp (show 0 < (P.erase i).card by omega)
  have pair : z i+z j ≤ g := no i ip j (mem_of_mem_erase jp) (mem_erase.mp jp).1.symm
  obtain ⟨b,bl,bu⟩ := select (z i) (nn i ip) (by linarith only [pair,nn j (mem_of_mem_erase jp)])
  have light (k) (kp : k ∈ P) (ne : k ≠ i) : z k ≤ b.h := by
    rw [b.hu]
    exact le_min ((top k kp).trans bu) (by linarith only [no i ip k kp ne.symm,bl])
  let w := fun k : V => if k=i then b.w else b.v
  let W := fun k : V => if k=i then b.W else b.V
  let A := fun k : V => if k=i then b.A else b.B
  let Q := fun k : V => if k=i then b.q0 else b.q1
  let threshold (t : V → ℝ) (k : V) : ℕ := ⌊t k/M.ρ⌋₊+1
  have nnw (k : V) : 0 < w k := by unfold w; split; exact b.wp; exact b.vp
  have nnW (k : V) : 0 < W k := by unfold W; split; exact b.Wp; exact b.Vp
  have nnQ (k : V) : 0 < Q k := by unfold Q; split; exact b.q0p; exact b.q1p
  have fl (t : V → ℝ) (k : V) (pos : 0 ≤ t k) :
      M.ρ*((threshold t k:ℝ)-1) ≤ t k ∧ t k < M.ρ*(threshold t k:ℝ) := by
    unfold threshold
    push_cast
    have h := (le_div_iff₀ M.pos).mp (Nat.floor_le (div_nonneg pos M.pos.le))
    have h' := (div_lt_iff₀ M.pos).mp (Nat.lt_floor_add_one (t k/M.ρ))
    constructor <;> linarith only [h,h']
  have dz (k) (kp : k ∈ P) : M.ρ*((r-(C k).card:ℕ):ℝ)=z k := by
    rw [Nat.cast_sub (piv.cl _ (piv.rowClique k kp)),mul_sub,rate]
    rfl
  have cross (a c : ℝ) (ap : 0 < a) (cp : 0 < c)
      (cross : e+b.u*b.h < a*c) (small : e+b.h*b.h < c*c) :
      let t := fun k : V => if k=i then a else c
      ∀ k ∈ P, ∀ l ∈ P, k ≠ l →
        r+(r-(C k).card)*(r-(C l).card) < threshold t k*threshold t l := by
    dsimp only
    intro k kp l lp ne
    let t := fun k : V => if k=i then a else c
    have tp (x : V) : 0 < t x := by unfold t; split; exact ap; exact cp
    have prod : M.ρ+z k*z l < t k*t l := by
      by_cases ki : k=i
      · subst k
        have h := mul_le_mul bu (light l lp ne.symm) (nn l lp) (by linarith only [bl,b.lnn,bu])
        simpa [t,ne.symm] using (show M.ρ+z i*z l < a*c by linarith only [h,re,cross])
      by_cases li : l=i
      · subst l
        have h := mul_le_mul (light k kp ki) bu (nn i ip) b.hn
        simpa [t,ki,mul_comm] using (show M.ρ+z k*z i < c*a by linarith only [h,re,cross])
      have h := mul_le_mul (light k kp ki) (light l lp li) (nn l lp) b.hn
      simpa [t,ki,li] using (show M.ρ+z k*z l < c*c by linarith only [h,re,small])
    have big := prod.trans ((mul_lt_mul_of_pos_right (fl t k (tp k).le).2 (tp l)).trans_le
      (mul_le_mul_of_nonneg_left (fl t l (tp l).le).2.le ((tp k).le.trans (fl t k (tp k).le).2.le)))
    have leq : M.ρ^2*((r:ℝ)+((r-(C k).card:ℕ):ℝ)*((r-(C l).card:ℕ):ℝ)) = M.ρ+z k*z l := by
      calc
        _ = M.ρ*(M.ρ*r)+(M.ρ*((r-(C k).card:ℕ):ℝ))*(M.ρ*((r-(C l).card:ℕ):ℝ)) := by ring
        _ = _ := by rw [rate,dz k kp,dz l lp,mul_one]
    have req : M.ρ^2*((threshold t k:ℝ)*(threshold t l:ℝ)) =
        (M.ρ*(threshold t k:ℝ))*(M.ρ*(threshold t l:ℝ)) := by ring
    have h := lt_of_mul_lt_mul_left
      (show M.ρ^2*((r:ℝ)+((r-(C k).card:ℕ):ℝ)*((r-(C l).card:ℕ):ℝ)) <
        M.ρ^2*((threshold t k:ℝ)*(threshold t l:ℝ)) by rw [leq,req]; exact big) (sq_nonneg M.ρ)
    exact_mod_cast h
  let J := fun k : V => ((C k).card+threshold W k-1)/2
  obtain ⟨B,L,cover,dis,sub,assigned,apart,marks,hit⟩ :=
    assign_rows (J:=J) (p:=threshold w) (pm:=threshold W) piv low
      (cross b.w b.v b.wp b.vp b.assignCross b.assignLight)
      (cross b.W b.V b.Wp b.Vp b.markCross b.markLight)
      (by intro k _; dsimp [threshold]; omega)
      (by intro k _; dsimp [threshold]; omega)
      (by
        intro k _
        change (C k).card + threshold W k ≤ 2*(J k+1)
        dsimp [J,threshold]
        omega)
  let X := fun k => B k\C k
  let y := fun k => M.mass (X k)
  have yb (k) (kp : k ∈ P) : M.mass (B k)=1-z k+y k := by
    have h := M.mass_sub (sub k kp)
    dsimp [X,y,z]
    linarith only [h]
  have hole (k) (kp : k ∈ P) (x) (hx : x ∈ B k) :
      M.ρ*((holes M.G (C k) x).card:ℝ) ≤ w k := by
    have h := assigned k kp x hx
    change (holes M.G (C k) x).card < threshold w k at h
    have up : ((holes M.G (C k) x).card:ℝ) ≤ (threshold w k:ℝ)-1 := by
      have hh : (holes M.G (C k) x).card + 1 ≤ threshold w k := by omega
      have q : ((holes M.G (C k) x).card:ℝ)+1 ≤ (threshold w k:ℝ) := by exact_mod_cast hh
      linarith only [q]
    exact (mul_le_mul_of_nonneg_left up M.pos.le).trans (fl w k (nnw k).le).1
  have cap (k) (kp : k ∈ P) : y k ≤ A k := by
    have sep : Disjoint (C k) (X k) := sdiff_disjoint.symm
    have f : ∀ x ∈ X k, M.ρ*((holes M.G (C k) x).card:ℝ) ≤ w k :=
      fun x hx => hole k kp x (mem_sdiff.mp hx).1
    by_cases ki : k=i
    · subst k
      simp only [A,ite_eq_left rfl]
      exact assigned_cap M rate low re (piv.rowClique i ip) sep (by dsimp [z];ring)
        (by simpa [w] using f) b.wp b.Ap bu b.cap0 b.capDer0
    simp only [A,ite_eq_right ki]
    exact assigned_cap M rate low re (piv.rowClique k kp) sep (by dsimp [z];ring)
      (by simpa [w,ki] using f) b.vp b.Bp (light k kp ki) b.cap1 b.capDer1
  have upper (k) (kp : k ∈ P) : nf M (B k) ≤ w k*y k+(y k)^2/2 := by
    have f := assigned_upper M (piv.rowClique k kp)
      (show Disjoint (C k) (X k) from sdiff_disjoint.symm)
      (fun x hx => hole k kp x (mem_sdiff.mp hx).1)
    rw [union_sdiff_of_subset (sub k kp)] at f
    exact f
  have part : (P:Set V).PairwiseDisjoint B := fun a ha c hc ne => dis a ha c hc ne
  have massTotal := M.mass_sum part
  rw [cover,M.totalmass hn rate] at massTotal
  have excess : ∑ k ∈ P, (y k-z k) = M.ρ := by
    calc
      _ = ∑ k ∈ P, (M.mass (B k)-1) := sum_congr rfl fun k kp => by linarith only [yb k kp]
      _ = _ := by rw [sum_sub_distrib,← massTotal,sum_const,nsmul_eq_mul,piv.size]; ring
  have yTotal : ∑ k ∈ P, y k ≤ 1 := by
    rw [sum_sub_distrib] at excess
    change ∑ k ∈ P, z k ≤ 1-M.ρ at total
    linarith only [excess,total]
  have yi : y i ≤ 1 := (single_le_sum (fun k _ => M.mass_nn (X k)) ip).trans yTotal
  have other (k) (kp : k ∈ P.erase i) :
      (1-M.ρ)*(y k-z k) ≤ (b.v+b.B/2)*y k := by
    have kn := (mem_erase.mp kp).1
    have kk := mem_of_mem_erase kp
    have f := nf_floor M rate low (B k)
    rw [yb k kk] at f
    have c := cap k kk
    simp only [A,ite_eq_right kn] at c
    have h := mul_nonneg (sub_nonneg.mpr c) (M.mass_nn (X k))
    have u := upper k kk
    simp only [w,ite_eq_right kn] at u
    nlinarith only [f,h,u]
  have out := sum_le_sum other
  rw [← mul_sum,← mul_sum] at out
  have er1 := sum_erase_add P (fun k => y k-z k) ip
  have er2 := sum_erase_add P y ip
  rw [excess] at er1
  have er3 : ∑ k ∈ P.erase i, y k ≤ 1-y i := by linarith only [er2,yTotal]
  have f1 : ∑ k ∈ P.erase i, (y k-z k)=M.ρ+z i-y i := by linarith only [er1]
  rw [f1] at out
  have outside := out.trans (mul_le_mul_of_nonneg_left er3 (show 0 ≤ b.v+b.B/2 by linarith only [b.vp,b.Bp]))
  have occ := occupancy b M.pos re bl (M.mass_nn (X i)) yi outside
  have marked (k) (kp : k ∈ P) (x) (hx : x ∈ L k) :
      M.ρ*((holes M.G (C k) x).card:ℝ) ≤ (1-z k+W k)/2 := by
    have hj : 2*J k ≤ (C k).card+threshold W k-1 := by dsimp [J];omega
    have hh : 2*J k+1 ≤ (C k).card+threshold W k := by dsimp [J,threshold] at *;omega
    have hr' : (2:ℝ)*(J k:ℝ)+1 ≤ ((C k).card:ℝ)+(threshold W k:ℝ) := by exact_mod_cast hh
    have t := mul_le_mul_of_nonneg_left (show (2:ℝ)*(J k:ℝ) ≤
      ((C k).card:ℝ)+(threshold W k:ℝ)-1 by linarith only [hr']) M.pos.le
    have h := mul_le_mul_of_nonneg_left (show ((holes M.G (C k) x).card:ℝ) ≤ J k by exact_mod_cast marks k kp x hx) M.pos.le
    have eq : M.ρ*((C k).card:ℝ)=1-z k := by dsimp [z,CaseA.Model.mass];ring
    linarith only [t,h,eq,(fl W k (nnW k).le).1]
  have localPay (k) (kp : k ∈ P) :
      (1-M.ρ)*(y k-z k)+Q k*M.mass (L k) ≤ nf M (B k) := by
    have room : 0 ≤ 1-2*e-W k-2*Q k+z k-2*y k := by
      have cc := cap k kp
      by_cases ki : k=i
      · subst k
        simp only [A,W,Q,ite_eq_left rfl] at cc ⊢
        linarith only [b.room0,bl,cc]
      simp only [A,W,Q,ite_eq_right ki] at cc ⊢
      linarith only [b.room1,nn k kp,cc]
    have strict : z k < Q k*(1-2*e-W k-2*Q k+z k)+(1-e-w k-2*Q k)*y k-(y k)^2/2 := by
      have cc := cap k kp
      by_cases ki : k=i
      · subst k
        simp only [A,W,Q,w,ite_eq_left rfl] at cc ⊢
        exact row_conflict b.q0p b.q0lt bu b.xnn occ cc b.der0 b.heavyFinal
      simp only [A,W,Q,w,ite_eq_right ki] at cc ⊢
      exact row_conflict b.q1p b.q1lt (light k kp ki) (le_refl 0) (M.mass_nn (X k)) cc b.der1
        (by simpa only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero,sub_zero] using b.lightFinal)
    apply truncation M.pos re (nnQ k) (nn k kp) (M.mass_nn (X k)) room (upper k kp) strict
    intro t ht tr
    obtain ⟨S,ss,sz⟩ := exists_subset_card_eq ht
    have sm : M.mass S=M.ρ*(t:ℝ) := by unfold CaseA.Model.mass; rw [sz]
    have pay := pay_small_marks M rate low (sub k kp) ((apart k kp).mono_right ss) (yb k kp) rfl
      (fun x hx => marked k kp x (ss hx)) (by rw [sm]; exact tr)
    rw [sm] at pay
    exact pay
  let charge := fun x : V => ∑ k ∈ P, if x ∈ L k then Q k else 0
  have chargeNN (x) : 0 ≤ charge x := sum_nonneg fun k _ => by split; exact (nnQ k).le; exact le_rfl
  have own (k) (kp : k ∈ P) (x) (hx : x ∈ B k) :
      M.ρ*((holes M.G (B k) x).card:ℝ) ≤ w k+A k := by
    linarith only [holes_filled M (sub k kp) x,hole k kp x hx,cap k kp]
  have fee (k) (kp : k ∈ P) (x) (hx : x ∈ B k ∩ P.biUnion L) :
      M.ρ*((holes M.G (B k) x).card:ℝ) ≤ charge x := by
    obtain ⟨bx,mx⟩ := mem_inter.mp hx
    obtain ⟨j,jp,jx⟩ := mem_biUnion.mp mx
    have ne : k≠j := fun h => (disjoint_left.mp (apart j jp) (h ▸ bx) jx)
    have bill : w k+A k ≤ Q j := by
      by_cases ji : j=i
      · subst j
        simp only [w,A,Q,ite_eq_right ne,ite_eq_left rfl]
        exact b.lightCost0.le
      simp only [Q,ite_eq_right ji]
      by_cases ki : k=i
      · simp only [w,A,ite_eq_left ki]; exact b.heavyCost1.le
      simp only [w,A,ite_eq_right ki]; exact b.lightCost1.le
    have one := single_le_sum (s:=P) (f:=fun a => if x∈L a then Q a else 0)
      (fun a _ => by split; exact (nnQ a).le; exact le_rfl) jp
    simp only [jx,ite_eq_left] at one
    exact (own k kp x bx).trans (bill.trans one)
  have upperAll := sum_le_sum (s:=P) (fun k kp => marked_charge M charge chargeNN (fee k kp) (hit k kp))
  rw [← mul_sum,← sum_biUnion part,cover] at upperAll
  have sumCharge : ∑ x : V, charge x = ∑ k ∈ P, Q k*((L k).card:ℝ) := by
    unfold charge
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← sum_filter]
    simp [mul_comm]
  rw [sumCharge] at upperAll
  have lowerAll := sum_le_sum localPay
  rw [sum_add_distrib,← mul_sum,excess] at lowerAll
  have bill : ∑ k ∈ P, Q k*M.mass (L k) = M.ρ*∑ k ∈ P, Q k*((L k).card:ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by unfold CaseA.Model.mass; ring
  rw [bill] at lowerAll
  have rp : 0 < 1-M.ρ := sub_pos.mpr (re.trans_lt (by norm_num [e]))
  linarith only [upperAll,lowerAll,mul_pos rp M.pos]

#print axioms deficit_weighted
end Credit2288

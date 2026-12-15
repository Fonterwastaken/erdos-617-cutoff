"""Local-only transformations of the pinned upstream proof.
Generate separate row-dependent assignment lemmas and exact weighted moments.
No upstream source is copied into this repository.
"""
from pathlib import Path
import sys
root=Path(sys.argv[1])/"New617"
def section(s,start,end):
    a=s.index(start)
    b=s.index(end,a)
    return s[a:b].rstrip()+"\n"
def insert(path,code,marker):
    s=path.read_text()
    assert s.count(marker)==1
    path.write_text(s.replace(marker,code+"\n"+marker))
# Generalize cross rectangle thresholds while retaining the original proof.
p=root/"DeficitGap.lean";s=p.read_text()
x=section(s,"theorem cross_product ","\nend Row617.Exchange")
x=x.replace("theorem cross_product ","theorem cross_product_rows ",1)
x=x.replace("{r p : ℕ}","{r : ℕ} {p : V → ℕ}")
x=x.replace("< p*p","< p i*p j").replace("p ≤ A.card → p ≤ B.card","p i ≤ A.card → p j ≤ B.card")
insert(p,x,"end Row617.Exchange")
p=root/"DeficitAssign.lean";s=p.read_text()
x=section(s,"theorem recover ","\nvariable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V} {r p H : ℕ}")
x=x.replace("theorem recover ","theorem recover_rows ",1)
x=x.replace("{r p : ℕ}","{r : ℕ} {p : V → ℕ}")
x=x.replace("(pos : 0 < p)","(pos : ∀ i ∈ F, 0 < p i)").replace("∀ i ∈ F, p ≤","∀ i ∈ F, p i ≤")
x=x.replace("p ≤ A.card → p ≤ B.card","p i ≤ A.card → p j ≤ B.card")
x=x.replace("(pos.trans_le (lists i (tf hi)))","((pos i (tf hi)).trans_le (lists i (tf hi)))")
# Existing 'turn' and 'shared' are used by the local derived assignment proof.
y=section(s,"private lemma select ","/-- In a row of size at most r")
y=y.replace("private lemma select ","private lemma select_rows {p : V → ℕ} ",1)
y=y.replace("< p*p","< p i*p j").replace("(pos : 0 < p)","(pos : ∀ i ∈ P, 0 < p i)")
y=y.replace(".card < p",".card < p i").replace("using pos","using pos i hi")
y=y.replace("refine recover ","refine recover_rows ").replace("cross_product q low","cross_product_rows q low")
z=section(s,"theorem assign ","\nend Row617.Exchange")
z=z.replace("theorem assign {J : V → ℕ}","theorem assign_rows {J p pm : V → ℕ}",1)
z=z.replace("< p*p)","< p i*p j)\n    (markTest : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →\n      r+(r-(singles G P i).card)*(r-(singles G P j).card) < pm i*pm j)")
z=z.replace("(pos : 0 < p)","(pos : ∀ i ∈ P, 0 < p i) (markPos : ∀ i ∈ P, 0 < pm i)")
z=z.replace(".card + p ≤",".card + pm i ≤").replace(".card ≤ p)",".card < p i)")
z=z.replace("select q low test pos","select_rows q low test pos").replace("exact (bound x).le","exact bound x")
z=z.replace("refine recover q (erase_subset i P) ind big pos ?_","refine recover_rows q (erase_subset i P) ind big (fun j hj => markPos j (mem_of_mem_erase hj)) ?_")
z=z.replace("cross_product q low (erase_subset i P)","cross_product_rows q low (erase_subset i P)").replace("test j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)","markTest j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)")
# Move to a fresh section to avoid shadowing implicit p.
y="section\nvariable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V} {r : ℕ}\n"+y+"\n"+z+"\nend\n"
insert(p,x+"\n"+y,"end Row617.Exchange")
# Re-use the original induction structure for the full corrected expectation.
p=root/"Weighted.lean";s=p.read_text()
x=section(s,"theorem weighted ","\nend CaseA.Model")
x=x.replace("theorem weighted ","theorem weighted_exact ",1)
x=x.replace("(lo : 1 ≤ k)","(b : ℝ) (choice : b = 0 ∨ b = 1)\n    (lo : 1 ≤ k)",1)
old="M.ρ*(((k:ℝ)+∑ i ∈ L, q i)^2-k) := by"
new="""M.ρ*(((k:ℝ)+∑ i ∈ L, q i)^2-k)
      - (∑ i ∈ L, (q i)^2*((1-M.mass (C i))^2+M.ρ))
      - 2*b*((d-∑ i ∈ L, q i*(1-M.mass (C i)))*(1-M.ρ*((k:ℝ)+∑ i ∈ L, q i))
        + M.ρ*(∑ i ∈ L, q i*(1-q i)*(1-M.mass (C i)))) := by"""
assert old in x
x=x.replace(old,new)
old="    have u := (base.int Y k lo (by simpa using hi) d ord).1\n    simp only [interaction,rect,sum_empty]\n    linarith only [u]"
new="""    have u := base.int Y k lo (by simpa using hi) d ord
    rcases choice with rfl|rfl
    · simp only [interaction,rect,sum_empty,add_zero,sub_zero,zero_mul,mul_zero]
      linarith only [u.1]
    · simp only [interaction,rect,sum_empty,add_zero,sub_zero,mul_one,mul_zero]
      linarith only [u.2]"""
assert old in x
x=x.replace(old,new)
x=x.replace("ih Y k d ord lo","ih Y k d ord lo").replace("    have m := mix", "    have m := mix")
start=x.index("    have m := mix")
x=x[:start]+"""    rw [M.interaction_step Y C L h di]
    have zz := mul_le_mul_of_nonneg_left z (sub_nonneg.mpr (qt i ii).2)
    have uu := mul_le_mul_of_nonneg_left u (qt i ii).1
    simp only [sum_insert h]
    dsimp only [a] at uu
    -- The two convex-combination right-hand sides give the exact new bound.
    linarith only [zz, uu, show
      (1-q i)*(M.phi Y-(k:ℝ)+(d-∑ j ∈ L, q j*(1-M.mass (C j)))^2+
        M.ρ*(((k:ℝ)+∑ j ∈ L, q j)^2-k) -
        (∑ j ∈ L, (q j)^2*((1-M.mass (C j))^2+M.ρ)) -
        2*b*((d-∑ j ∈ L, q j*(1-M.mass (C j)))*(1-M.ρ*((k:ℝ)+∑ j ∈ L, q j))+
        M.ρ*(∑ j ∈ L, q j*(1-q j)*(1-M.mass (C j)))))+
      q i*(M.phi Y+(1-(1-M.mass (C i))^2)-2*M.cross Y (C i)-((k:ℝ)+1)+
        (d-(1-M.mass (C i))-∑ j ∈ L, q j*(1-M.mass (C j)))^2+
        M.ρ*(((k:ℝ)+1+∑ j ∈ L, q j)^2-((k:ℝ)+1))-
        (∑ j ∈ L, (q j)^2*((1-M.mass (C j))^2+M.ρ))-
        2*b*((d-(1-M.mass (C i))-∑ j ∈ L, q j*(1-M.mass (C j)))*
          (1-M.ρ*((k:ℝ)+1+∑ j ∈ L, q j))+
          M.ρ*(∑ j ∈ L, q j*(1-q j)*(1-M.mass (C j))))) =
      M.phi Y-(k:ℝ)+(d-(q i*(1-M.mass (C i))+∑ j ∈ L, q j*(1-M.mass (C j))))^2+
        M.ρ*(((k:ℝ)+(q i+∑ j ∈ L,q j))^2-k)-
        ((q i)^2*((1-M.mass (C i))^2+M.ρ)+∑ j ∈ L,(q j)^2*((1-M.mass (C j))^2+M.ρ))-
        2*b*((d-(q i*(1-M.mass (C i))+∑ j ∈ L,q j*(1-M.mass (C j))))*
          (1-M.ρ*((k:ℝ)+(q i+∑ j ∈ L,q j)))+
          M.ρ*(q i*(1-q i)*(1-M.mass (C i))+∑ j ∈ L,q j*(1-q j)*(1-M.mass (C j))))-
        2*q i*M.cross Y (C i) by ring, M.cross_sym Y (C i)]
"""
# cross orientation from union_phi is handled explicitly before linarith.
x=x.replace("    dsimp only [a] at uu","    dsimp only [a] at uu\n    rw [M.cross_sym (C i) Y] at *")
# Use exact polynomial identity in a more compact general helper below.
insert(p,x,"end CaseA.Model")
print("Generated row-dependent cross/assignment and corrected weighted lemma; kernel replay required.")

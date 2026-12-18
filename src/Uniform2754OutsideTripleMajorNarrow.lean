import Uniform2754OutsideTripleMajorAssign
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
open Finset Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 17000

private theorem zone {b : Fin 17} {c : Fin 4} {z : ℤ}
    (h : FrameOf.covers (stage c) (position b c) 10 z) :
    (b.val=0 ∧ z<48 ∧ (c=3 → 16≤z) ∧ (c≠3 → z<32)) ∨
    (b.val=16 ∧ 976≤z ∧ (c=3 → z<1008) ∧ (c≠3 → 992≤z)) ∨
    (1≤b.val ∧ b.val≤15 ∧ 64*(b.val:ℤ)-32≤z ∧ z<64*b.val+32 ∧
      (c≠0 → 64*(b.val:ℤ)-16≤z ∧ z<64*b.val+16)) := by
  have hc (d : Fin 4) : d=3 ↔ d.val=3 := by fin_cases d <;> decide
  have hz (d : Fin 4) : d=0 ↔ d.val=0 := by fin_cases d <;> decide
  simp only [Ne,hc,hz]
  fin_cases c <;> norm_num [FrameOf.covers,stage,position,offset,size] at h ⊢ <;>
    (try split_ifs at h) <;> omega

private def left (b : Fin 17) (c : Fin 17 → Fin 4) : ℤ :=
  if b.val=1 ∧ c 0=3 then 0 else 64*(b.val:ℤ)-32

private def right (b : Fin 17) (c : Fin 17 → Fin 4) : ℤ :=
  if b.val=15 ∧ c 16=3 then 1008 else 64*(b.val:ℤ)+16

private theorem miss {b : Fin 17} {c : Fin 17 → Fin 4} {z : ℤ}
    (lo : 1 ≤ b.val) (hi : b.val ≤ 15) (bad : c b ≠ 0)
    (hit : left b c ≤ z ∧ z < left b c+16 ∨ right b c ≤ z ∧ z < right b c+16)
    (a : Fin 17) (e : FrameOf.covers (stage (c a)) (position a (c a)) 10 z) : False := by
  rcases zone e with ⟨h,l,u,v⟩|⟨h,l,u,v⟩|⟨m,n,l,u,v⟩
  · rw [show a=0 from Fin.ext h] at u v
    unfold left right at hit
    split_ifs at hit <;> omega
  · rw [show a=16 from Fin.ext h] at u v
    unfold left right at hit
    split_ifs at hit <;> omega
  have eq : a=b := by
    apply Fin.ext
    unfold left right at hit
    split_ifs at hit <;> omega
  subst a
  have := v bad
  unfold left right at hit
  split_ifs at hit <;> omega

variable {j : ℕ} {k : Fin 3} {a : Bucket 18} {r : Ticket}

private theorem widePrice (hj : j ≤ 2) :
    Wave.window 18 (cap 18) (46-(j+1+10)) 96 < 32 := by
  interval_cases j <;> decide +kernel

private theorem forced (d : deepAt j k 18 a r) (hj : j ≤ 2) (c : Fin 17 → Fin 4)
    (all : ∀ z, (firstFrame k r j).blocked (Event.tapes k a) (j+1) 10 z →
      ∃ b, FrameOf.covers (stage (c b)) (position b (c b)) 10 z)
    (b : Fin 17) (lo : 1 ≤ b.val) (hi : b.val ≤ 15) : c b=0 := by
  by_contra bad
  let l := left b c
  let u := right b c
  have bounds : 0 ≤ l ∧ l+16 ≤ u ∧ u+16 ≤ 1024 ∧ u+16 ≤ l+96 := by
    unfold l u left right
    split_ifs <;> omega
  let A := Ico l (l+16) ∪ Ico u (u+16)
  have dis : Disjoint (Ico l (l+16)) (Ico u (u+16)) := by
    rw [disjoint_left]
    intro t h1 h2
    exact ((mem_Ico.mp h1).2.trans_le bounds.2.1).not_ge (mem_Ico.mp h2).1
  have card : A.card=32 := by
    rw [show A=Ico l (l+16) ∪ Ico u (u+16) by rfl,card_union_of_disjoint dis]
    simp
  apply (widePrice hj).not_ge
  rw [←card]
  apply Wave.vacancies (p:=Event.tapes k a) (f:=firstFrame k r j) (l:=l) (h:=10) (t:=j+1)
      (Fintype.card_fin 18).le (forecast 18 (by decide) (by decide)).limits
      (by omega) (by omega) (by decide)
  · intro z hz
    simp only [A,mem_union,mem_Ico] at hz
    exact mem_Ico.mpr (by omega)
  intro z hz
  simp only [A,mem_union,mem_Ico] at hz
  rw [show 46-(j+1)=45-j by omega]
  apply (firstCone k a r d 10 (by omega) z (by omega) (by change z < 1024; omega)).resolve_left
  intro blocked
  obtain ⟨a',e⟩ := all z blocked
  exact miss lo hi bad hz a' e

theorem narrowAll (d : deepAt j k 18 a r) (eq : k.val+j=2) :
    ∃ v : Fin 17 ↪ Fin 18, ∀ b, ∃ c : Fin 4,
      (firstFrame k r j).marker (Event.tapes k a) (j+1) (stage c) (position b c) (v b) ∧
      (1 ≤ b.val → b.val ≤ 15 → c=0) := by
  obtain ⟨v,h⟩ := assignment d eq
  choose c hc using h
  obtain ⟨w,ew⟩ := extra (level:=9) d (by decide) (by omega) le_rfl (Or.inl (by omega))
  have sub : univ.image v ⊆ univ.erase w := by
    intro i h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro e
    rw [←e] at ew
    exact ew _ (stage_bounds _).2 _ (hc b)
  have full := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem (mem_univ _),card_image_of_injective _ v.injective,card_univ,card_univ]
    decide)
  refine ⟨v,fun b => ⟨c b,hc b,forced d (by omega) c ?_ b⟩⟩
  rintro z ⟨i,ih,x,u,m,cv⟩
  have ne : u ≠ w := by rintro rfl; exact ew _ (by omega) _ m
  have h := mem_erase.mpr ⟨ne, mem_univ u⟩
  rw [←full] at h
  obtain ⟨b',_,rfl⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := FrameOf.oneMark (hc b') m (stage_bounds _).2 (by omega)
  exact ⟨b',cv⟩

theorem narrow (d : deepAt j k 18 a r) (eq : k.val+j=2) :
    ∃ v : Fin 17 ↪ Fin 18, ∀ b, ∃ c : Fin 4,
      (firstFrame k r j).marker (Event.tapes k a) (j+1) (stage c) (position b c) (v b) ∧
      (2 ≤ b.val → b.val ≤ 14 → c=0) := by
  obtain ⟨v,h⟩ := narrowAll d eq
  refine ⟨v,fun b => ?_⟩
  obtain ⟨c,m,f⟩ := h b
  exact ⟨c,m,fun l u => f (by omega) (by omega)⟩

#print axioms narrow
#print axioms narrowAll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major

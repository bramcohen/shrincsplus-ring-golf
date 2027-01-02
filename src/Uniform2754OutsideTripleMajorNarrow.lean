import Uniform2754OutsideTripleMajorMenu
import Uniform2754OutsideTripleMajorOther
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
open Finset Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 17000
section
private theorem exhaustive (v : Fin 17 → Fin 18) (inj : Function.Injective v)
    (w : Fin 18) (away : ∀ b, v b ≠ w) (u : Fin 18) (ne : u ≠ w) : ∃ b, v b = u := by
  have sub : univ.image v ⊆ univ.erase w := by
    intro i h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨away b,mem_univ _⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem (mem_univ _),card_image_of_injective _ inj,card_univ,card_univ]
    decide)
  have e := mem_erase.mpr ⟨ne, mem_univ u⟩
  rw [←eq] at e
  exact (mem_image.mp e).imp (fun _ h => h.2)

variable {j : ℕ} {k : Fin 3} {a : Bucket 18} {r : Ticket}

private theorem price (hj : j ≤ 2) :
    Wave.window 18 (cap 18) (46-(j+1+10)) 32 ≤ 20 := by
  interval_cases j <;> decide +kernel

private theorem paid (d : deepAt j k 18 a r) (hj : j ≤ 2) (l L R : ℤ)
    (lo : 0 ≤ l) (hi : l+32 ≤ 1024)
    (single : ∀ z, l ≤ z → z < l+32 →
      (firstFrame k r j).blocked (Event.tapes k a) (j+1) 10 z → L ≤ z ∧ z < R) :
    max l L + 12 ≤ min (l+32) R := by
  let D := Ico l (l+32)
  let B := Ico (max l L) (min (l+32) R)
  have sub : B ⊆ D := by
    intro z hz
    obtain ⟨s,t⟩ := mem_Ico.mp hz
    exact mem_Ico.mpr ⟨(max_le_iff.mp s).1,(lt_min_iff.mp t).1⟩
  have h : (D \ B).card ≤ 20 := by
    apply le_trans _ (price hj)
    apply Wave.vacancies (p:=Event.tapes k a) (f:=firstFrame k r j) (l:=l) (h:=10) (t:=j+1)
      (Fintype.card_fin 18).le (forecast 18 (by decide) (by decide)).limits
      (by omega) (by omega) (by decide)
    · exact sdiff_subset
    intro z hz
    obtain ⟨hz,nz⟩ := mem_sdiff.mp hz
    obtain ⟨s,t⟩ := mem_Ico.mp hz
    rw [show 46-(j+1)=45-j by omega]
    apply (firstCone k a r d 10 (by omega) z (lo.trans s) (t.trans_le hi)).resolve_left
    intro hit
    exact nz (mem_Ico.mpr ⟨max_le s (single z s t hit).1,lt_min t (single z s t hit).2⟩)
  have all := card_sdiff_add_card_eq_card sub
  change (D \ B).card + B.card = D.card at all
  have db : 12 ≤ B.card := by
    rw [show D.card=32 by simp [D]] at all
    omega
  unfold B at db; rw [Int.card_Ico] at db
  omega

theorem assignment (d : deepAt j k 18 a r) (eq : k.val+j = 2) :
    ∃ v : Fin 17 ↪ Fin 18, ∀ b, ∃ c : Fin 4,
      (firstFrame k r j).marker (Event.tapes k a) (j+1) (stage c) (position b c) (v b) := by
  have p : Wave.window 18 (cap 18) (46-(j+1+10)) 32 < 32 :=
    (price (j:=j) (by omega)).trans_lt (by decide)
  have marks (b : Fin 17) :
      ∃ (v : Fin 18) (i : ℕ) (x : ℤ), 4 ≤ i ∧ i < 10 ∧
        (firstFrame k r j).marker (Event.tapes k a) (j+1) i x v ∧
        touches 10 32 (grid16.start b) i x := by
    obtain ⟨v,i,x,z,ih,hz,hu,mk,cv⟩ := windowHit d (by decide) (h:=10)
      (by omega) p (by decide) _ (grid16.range b).1 (grid16.range b).2
    have e := originAge mk
    exact ⟨v,i,x,by omega,ih,mk,cv.1.trans_lt hu,hz.trans_lt cv.2⟩
  choose v i x L U A T using marks
  obtain ⟨w,ew⟩ := extra (level:=9) d (by decide) (by omega) le_rfl (Or.inl (by omega))
  have away (b) : v b ≠ w := by
    intro e
    rw [←e] at ew
    exact ew _ (Nat.le_of_succ_le_succ (U b)) _ (A b)
  have inj : Function.Injective v := by
    intro b c e
    have q := A b
    rw [e] at q
    obtain ⟨eq,r⟩ := FrameOf.oneMark q (A c)
      (Nat.le_of_succ_le_succ (U b)) (Nat.le_of_succ_le_succ (U c))
    have t := T b
    rw [eq,r] at t
    exact grid16.disjoint _ _ (L c) (U c) b c t (T c)
  refine ⟨⟨v,inj⟩,?_⟩
  intro b
  have single (z : ℤ) (lo : grid16.start b ≤ z) (hi : z < grid16.start b + 32)
      (blocked : (firstFrame k r j).blocked (Event.tapes k a) (j+1) 10 z) :
      FrameOf.covers (i b) (x b) 10 z := by
    obtain ⟨s,hs,y,u,mk,cv⟩ := blocked
    obtain ⟨b',rfl⟩ := exhaustive v inj w away u (by
      rintro rfl
      exact ew s (by omega) y mk)
    obtain ⟨rfl,rfl⟩ := FrameOf.oneMark (A b') mk
      (Nat.le_of_succ_le_succ (U b')) (by omega)
    have e := grid16.disjoint _ _ (L b') (U b') b' b (T b')
      ⟨cv.1.trans_lt hi, lo.trans_lt cv.2⟩
    rw [←e]
    exact cv
  obtain ⟨c,hc,xc⟩ := menu b _ _ (L b) (U b)
    (paid d (by omega) _ _ _ (grid16.range b).1 (grid16.range b).2 single)
  refine ⟨c,?_⟩
  rw [←hc,←xc]
  exact A b

#print axioms assignment
end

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

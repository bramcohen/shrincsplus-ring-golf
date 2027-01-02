import Uniform2754OutsideTripleMajorMenu
import Uniform2754OutsideTripleMajorOther
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
open Finset Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 19000
section
def middle (b : Fin 17) := 1 ≤ b.val ∧ b.val ≤ 15
def start (b : Fin 17) : ℤ := if b.val=1 then 0 else 64*(b.val:ℤ)-32
def width (b : Fin 17) : ℕ := if b.val=1 ∨ b.val=15 then 96 else 64
def edgeSlot (b : Fin 17) : Fin 17 :=
  if b.val=1 then 0 else if b.val=15 then 16 else b

theorem limits {b : Fin 17} (m : middle b) :
    0 ≤ start b ∧ start b + width b ≤ 1024 := by
  unfold middle at m
  unfold start width
  split_ifs <;> omega

/-- A marker reaches at most two adjacent zones. -/
theorem adjacent {i : ℕ} {x : ℤ} {b c : Fin 17} (lo : 4 ≤ i) (hi : i<10)
    (mb : middle b) (mc : middle c) (par : b.val%2=c.val%2)
    (hb : touches 10 (width b) (start b) i x) (hc : touches 10 (width c) (start c) i x) :
    b=c := by
  have h := size_mono (show 10-i-1 ≤ 5 by omega)
  change size _ ≤ 32 at h
  have w : (2*x+1)*size (10-i-1) = (2*x-1)*size (10-i-1)+2*size (10-i-1) := by ring
  unfold touches at hb hc
  rw [w] at hb hc
  unfold middle at mb mc
  unfold width start at hb hc
  apply Fin.ext
  split_ifs at hb hc <;> omega

theorem internal {i : ℕ} {x z : ℤ} {c b : Fin 17} (mb : middle b)
    (h : touches 10 32 (grid16.start c) i x) (lo : 4 ≤ i) (hi : i < 10)
    (l : start b ≤ z) (u : z < start b + width b)
    (e : FrameOf.covers i x 10 z) : c=b ∨ c=edgeSlot b := by
  rw [start16] at h
  unfold middle at mb
  unfold start at l u; unfold width at u
  unfold edgeSlot
  have separate : (c.val=0 ∧ z<48) ∨ (c.val=16 ∧ 976≤z) ∨
      (64*(c.val:ℤ)-32 ≤ z ∧ z < 64*c.val+32) := by
    interval_cases i <;> norm_num [FrameOf.covers,touches,size] at e h <;>
      split_ifs at h <;> omega
  split_ifs at l u ⊢ <;> omega

def spanSet (i : ℕ) (x : ℤ) := Ico (max 0 ((2*x-1)*size (10-i-1)))
    (min 1024 ((2*x+1)*size (10-i-1)))

theorem span_mem {i : ℕ} {x z : ℤ} (l : 0 ≤ z) (u : z < 1024)
    (e : FrameOf.covers i x 10 z) : z ∈ spanSet i x :=
  mem_Ico.mpr ⟨max_le l e.1, lt_min u e.2⟩

theorem span_cost {i : ℕ} {x : ℤ} {b : Fin 17} (lo : 4 ≤ i) (hi : i < 10)
    (h : touches 10 32 (grid16.start b) i x) (bad : ¬(i=4 ∧ x=b.val)) :
    (spanSet i x).card ≤ 32 := by
  unfold spanSet
  rw [Int.card_Ico]
  rw [start16] at h
  interval_cases i <;> norm_num [size,touches] at h ⊢ <;> split_ifs at h <;> omega

theorem edge_cost {i : ℕ} {x : ℤ} {b : Fin 17} (lo : 4 ≤ i) (hi : i < 10)
    (h : touches 10 32 (grid16.start b) i x) (edge : b.val=0 ∨ b.val=16) :
    (spanSet i x).card ≤ 32 := by
  by_cases e : i=4 ∧ x=b.val
  · rcases e with ⟨rfl,rfl⟩
    unfold spanSet
    rw [Int.card_Ico]
    norm_num [size]
    omega
  exact span_cost lo hi h e

#print axioms internal
#print axioms adjacent
end

variable {n j : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}
private theorem check : ∀ n : Fin 22, ∀ j : Fin 3,
    Wave.window n.val (cap n.val) (46-(j.val+1+10)) 32 < 32 ∧
    Wave.window n.val (cap n.val) (46-(j.val+1+10)) 64 < 32 ∧
    Wave.window n.val (cap n.val) (46-(j.val+1+10)) 96 < 32 := by decide +kernel

private theorem needed (d : deepAt j k n a r) (eq : k.val+j=2) (hi : n ≤ 21)
    (b : Fin 17) (mb : middle b) (B : Finset ℤ)
    (covers : ∀ z, start b ≤ z → z < start b + width b →
      (firstFrame k r j).blocked (Event.tapes k a) (j+1) 10 z → z ∈ B) :
    width b < 32+B.card := by
  let D := Ico (start b) (start b + width b)
  have cp := check ⟨n,by omega⟩ ⟨j,by omega⟩
  have W : width b = 64 ∨ width b = 96 := by unfold width; split <;> simp
  have bound : Wave.window n (cap n) (46-(j+1+10)) (width b) < 32 := by
    rcases W with w|w <;> rw [w]
    · exact cp.2.1
    exact cp.2.2
  have h : (D \ B).card < 32 := by
    apply lt_of_le_of_lt _ bound
    apply Wave.vacancies (p:=Event.tapes k a) (f:=firstFrame k r j) (l:=start b)
      (h:=10) (t:=j+1) (Fintype.card_fin n).le (forecast n (needTriple k a r d) (by omega)).limits
      (by omega) (by omega) (by omega)
    · exact sdiff_subset
    intro z hz
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hz
    obtain ⟨s,t⟩ := mem_Ico.mp hd
    rw [show 46-(j+1)=45-j by omega]
    exact (firstCone k a r d 10 (by omega) z ((limits mb).1.trans s)
      (t.trans_le (limits mb).2)).resolve_left (fun e => hn (covers z s t e))
  have e := card_sdiff_add_card_inter D B
  have w : (D ∩ B).card ≤ B.card := card_le_card inter_subset_right
  have dc : D.card = width b := by simp [D]
  omega

private def used (j : ℕ) (k : Fin 3) (a : Bucket n) (r : Ticket) (b : Fin 17) (u : Fin n) :=
  ∃ i x, 4 ≤ i ∧ i < 10 ∧ (firstFrame k r j).marker (Event.tapes k a) (j+1) i x u ∧
    touches 10 (width b) (start b) i x

private theorem excess (F : Finset (Fin n)) (w : Fin n) :
    (univ.filter (fun b => middle b ∧ ∃ u ∈ F, used j k a r b u)).card ≤ 2*F.card := by
  let S := univ.filter (fun b => middle b ∧ ∃ u ∈ F, used j k a r b u)
  have label (b) (h : b ∈ S) : ∃ u ∈ F, used j k a r b u := (mem_filter.mp h).2.2
  let : Nonempty (Fin n) := ⟨w⟩
  choose! u mem pay using label
  let code (b : Fin 17) : Fin 2 × Fin n := (⟨b.val%2,by omega⟩, u b)
  rw [show 2*F.card = (univ ×ˢ F : Finset (Fin 2 × Fin n)).card by simp]
  apply card_le_card_of_injOn code (fun b h => mem_product.mpr ⟨mem_univ _,mem b h⟩)
  intro b hb c hc e
  obtain ⟨i,x,l,h,m,t⟩ := pay b hb
  obtain ⟨i',x',_,h',m',t'⟩ := pay c hc
  have uv : u b = u c := congrArg Prod.snd e
  rw [uv] at m
  obtain ⟨rfl,rfl⟩ := FrameOf.oneMark m m' (by omega) (by omega)
  exact adjacent l h (mem_filter.mp hb).2.1 (mem_filter.mp hc).2.1
    (congrArg (fun z : Fin 2 × Fin n => z.1.val) e) t t'

private theorem near {i : ℕ} {x : ℤ} {b c : Fin 17} (lo : 4 ≤ i) (hi : i<10)
    (mb : middle b) (mc : middle c)
    (hb : touches 10 (width b) (start b) i x) (hc : touches 10 (width c) (start c) i x) :
    b.val ≤ c.val+1 := by
  have h := size_mono (show 10-i-1 ≤ 5 by omega)
  change size _ ≤ 32 at h
  have w : (2*x+1)*size (10-i-1) = (2*x-1)*size (10-i-1)+2*size (10-i-1) := by ring
  unfold touches at hb hc
  rw [w] at hb hc
  unfold middle at mb mc
  unfold width start at hb hc
  split_ifs at hb hc <;> omega


private theorem pair (F : Finset (Fin n)) (cf : F.card = 1) :
    ∃ l : Fin 14, ∀ b ∈ univ.filter (fun b => middle b ∧ ∃ u ∈ F, used j k a r b u),
      l.val+1 ≤ b.val ∧ b.val ≤ l.val+2 := by
  let S := univ.filter (fun b => middle b ∧ ∃ u ∈ F, used j k a r b u)
  by_cases h : S.Nonempty
  · let t := S.min' h
    have ht : t ∈ S := min'_mem S h
    obtain ⟨mt,w,hw,i',x',_,h',m',t'⟩ := (mem_filter.mp ht).2
    refine ⟨⟨min (t.val-1) 13,by omega⟩,?_⟩
    intro b hb
    obtain ⟨mb,u,hu,i,x,l,g,m,e⟩ := (mem_filter.mp hb).2
    have uv : u=w := by
      obtain ⟨a,e⟩ := card_eq_one.mp cf
      rw [e,mem_singleton] at hu hw
      exact hu.trans hw.symm
    rw [uv] at m
    obtain ⟨rfl,rfl⟩ := FrameOf.oneMark m m' (by omega) (by omega)
    have z := near l g mb mt e t'
    have tb : t.val ≤ b.val := min'_le S b hb
    unfold middle at mt mb
    change min (t.val-1) 13 + 1 ≤ b.val ∧ b.val ≤ min (t.val-1) 13 + 2
    omega
  exact ⟨0,fun b hb => (h ⟨b,hb⟩).elim⟩

theorem spreadPair (d : deepAt j k n a r) (eq : k.val+j=2) (hi : n ≤ 21) :
    ∃ (v : Fin 17 ↪ Fin n) (s : Finset (Fin 17)), s.card ≤ 2*(n-18) ∧
      (n=19 → ∃ l : Fin 14, ∀ b ∈ s, l.val+1 ≤ b.val ∧ b.val ≤ l.val+2) ∧
      ∀ b, ∃ i x, (firstFrame k r j).marker (Event.tapes k a) (j+1) i x (v b) ∧
        4 ≤ i ∧ i < 10 ∧ touches 10 32 (grid16.start b) i x ∧
        (b ∉ s → 1 ≤ b.val → b.val ≤ 15 → i=4 ∧ x=b.val) := by
  have p : Wave.window n (cap n) (46-(j+1+10)) 32 < 32 :=
    (check ⟨n,by omega⟩ ⟨j,by omega⟩).1
  have marks (b : Fin 17) :
      ∃ (v : Fin n) (i : ℕ) (x : ℤ), 4 ≤ i ∧ i < 10 ∧
        (firstFrame k r j).marker (Event.tapes k a) (j+1) i x v ∧
        touches 10 32 (grid16.start b) i x := by
    obtain ⟨v,i,x,z,ih,hz,hu,mk,cv⟩ := windowHit d (by omega) (h:=10)
      (by omega) p (by decide) _ (grid16.range b).1 (grid16.range b).2
    have e := originAge mk
    exact ⟨v,i,x,by omega,ih,mk,cv.1.trans_lt hu,hz.trans_lt cv.2⟩
  choose v i x L U A T using marks
  obtain ⟨w,ew⟩ := extra (level:=9) d (by omega) (by omega) le_rfl (Or.inl (by omega))
  have inj : Function.Injective v := by
    intro b c e
    have q := A b
    rw [e] at q
    obtain ⟨ei,ex⟩ := FrameOf.oneMark q (A c)
      (Nat.le_of_succ_le_succ (U b)) (Nat.le_of_succ_le_succ (U c))
    have t := T b
    rw [ei,ex] at t
    exact grid16.disjoint _ _ (L c) (U c) b c t (T c)
  have sub : univ.image v ⊆ univ.erase w := by
    intro u h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro e
    rw [←e] at ew
    exact ew _ (Nat.le_of_succ_le_succ (U b)) _ (A b)
  let F := univ.erase w \ univ.image v
  have cf : F.card = n-18 := by
    unfold F
    rw [card_sdiff_of_subset sub,card_erase_of_mem (mem_univ _),card_image_of_injective _ inj,
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  let S := univ.filter (fun b => middle b ∧ ∃ u ∈ F, used j k a r b u)
  refine ⟨⟨v,inj⟩,S,by rw [←cf]; exact excess F w,fun h => pair F (by omega),fun b => ⟨i b,x b,A b,L b,U b,T b,?_⟩⟩
  intro away lo upper
  have mb : middle b := ⟨lo,upper⟩
  by_contra bad
  let Z (c : Fin 17) := spanSet (i c) (x c)
  have h := needed d eq hi b mb (Z b ∪ Z (edgeSlot b)) (by
    rintro z l u ⟨t,ht,y,key,mk,cv⟩
    have lk : 4 ≤ t := by have := originAge mk; omega
    have mem : key ∈ univ.image v := by
      by_contra no
      have ne : key ≠ w := by rintro rfl; exact ew _ (by omega) _ mk
      have hf : key ∈ F := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,no⟩
      exact away (mem_filter.mpr ⟨mem_univ _,mb,key,hf,t,y,lk,ht,mk,
        cv.1.trans_lt u,l.trans_lt cv.2⟩)
    obtain ⟨b',_,rfl⟩ := mem_image.mp mem
    obtain ⟨rfl,rfl⟩ := FrameOf.oneMark (A b') mk (Nat.le_of_succ_le_succ (U b')) (by omega)
    have member : z ∈ Z b' := span_mem ((limits mb).1.trans l) (u.trans_le (limits mb).2) cv
    rcases internal mb (T b') (L b') (U b') l u cv with e|e
    · exact mem_union_left _ (e ▸ member)
    exact mem_union_right _ (e ▸ member))
  have c : (Z b).card ≤ 32 := span_cost (L b) (U b) (T b) bad
  by_cases side : b.val=1 ∨ b.val=15
  · have edge : (edgeSlot b).val=0 ∨ (edgeSlot b).val=16 := by
      unfold edgeSlot
      split_ifs <;> first | decide | omega
    have e : (Z (edgeSlot b)).card ≤ 32 := edge_cost (L _) (U _) (T _) edge
    have o := card_union_le (Z b) (Z (edgeSlot b))
    rw [width,if_pos side] at h
    omega
  have same : edgeSlot b = b := by unfold edgeSlot; split_ifs <;> first | rfl | omega
  rw [width,if_neg side,same,union_idempotent] at h
  omega

theorem spread (d : deepAt j k n a r) (eq : k.val+j=2) (hi : n ≤ 21) :
    ∃ (v : Fin 17 ↪ Fin n) (s : Finset (Fin 17)), s.card ≤ 2*(n-18) ∧
      ∀ b, ∃ i x, (firstFrame k r j).marker (Event.tapes k a) (j+1) i x (v b) ∧
        4 ≤ i ∧ i < 10 ∧ touches 10 32 (grid16.start b) i x ∧
        (b ∉ s → 1 ≤ b.val → b.val ≤ 15 → i=4 ∧ x=b.val) := by
  obtain ⟨v,s,hs,_,h⟩ := spreadPair d eq hi
  exact ⟨v,s,hs,h⟩

#print axioms spreadPair
#print axioms spread
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major

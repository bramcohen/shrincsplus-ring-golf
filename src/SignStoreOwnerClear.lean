import SignStoreOwner

/-! Carry the state base, height and retry data across the existing
menu clear. Equal-length ordinary traces from the same state have a
unique endpoint, so the frame and the cleared flags hold together. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000

variable {s t u : MachineState} {i n : Nat} {h : Height}

private theorem unique_end {k a b : Nat} (r : Steps image s k a t) (q : Steps image s k b u) :
    t = u := by
  induction r generalizing u b with
  | refl => cases q; rfl
  | @step s v t op k c f g _ ih =>
    cases q with
    | step fetch step tail =>
      rw [f] at fetch
      cases fetch
      rw [g] at step
      cases step
      exact ih tail

def OutsideMenu (a : Word) := a.toNat < 0x80000 ∨ 0x100000 ≤ a.toNat

private theorem frame_loop (left : Nat) (lim : n ≤ 8192) (sum : i+left = n)
    (pc : s.pc = if i < n then 0x6d98 else 0x6da4)
    (cur : (s.getReg .x6).toNat = 0x80000 + 64*i)
    (bound : (s.getReg .x7).toNat = 0x80000 + 64*n) :
    ∃ t, Steps image s (3*left) (3*left) t ∧ t.pc = 0x6da4 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ a, OutsideMenu a → t.getMem a = s.getMem a := by
  induction left generalizing s i with
  | zero =>
    exact ⟨_,.refl _,pc.trans (if_neg (by omega)),rfl,fun _ _ => rfl⟩
  | succ left ih =>
    have code : CodeAt image 0x6d98 Menu.loopCode :=
      CodeAt.of_take (by decide) (by decide) (by decide) rfl
    have flag : (s.getReg .x6 + 56).toNat = 0x80000 + 64*i + 56 := by
      rw [BitVec.toNat_add,cur,show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt (by omega)]
    have ok : Menu.turn.res.obligs s := by
      change accessValid (s.getReg .x6 + 56) 8 = true
      apply accessValid_of_nat
      · rw [flag]; unfold MEMORY_BYTES; omega
      · rw [flag]; omega
    have r := symRun_sound Menu.turn code s (pc.trans (if_pos (by omega))) ok
    have next : (s.getReg .x6 + 64).toNat = 0x80000 + 64*(i+1) := by
      rw [BitVec.toNat_add,cur,show (64 : Word).toNat = 64 from rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    have e : (Menu.turn.res.toState s).pc = if i+1 < n then 0x6d98 else 0x6da4 := by
      change (if (s.getReg .x6 + 64).ult (s.getReg .x7) then 0x6d98 else 0x6da4) = _
      simp only [BitVec.ult,decide_eq_true_eq,next,bound]
      split_ifs <;> first | rfl | omega
    obtain ⟨t,q,g,k,m⟩ := ih (i := i+1) (by omega) e next bound
    refine ⟨_,(r.trans q).of_eq ?_ ?_,g,k,?_⟩
    · change 3 + 3*left = _; omega
    · change 3 + 3*left = _; omega
    intro a ha
    rw [m a ha]
    change (if a = s.getReg .x6 + 56 then 0 else s.getMem a) = _
    apply if_neg
    rintro rfl
    unfold OutsideMenu at ha
    omega

theorem clear (pc : s.pc = 0x6d8c) (pos : 0 < n) (lim : n ≤ 64)
    (count : (s.getReg .x26).toNat = n) :
    ∃ t, Steps image s (4+384*n) (4+384*n) t ∧ t.pc = 0x7164 ∧
      t.getReg .x2 = s.getReg .x2 ∧ (∀ a, OutsideMenu a → t.getMem a = s.getMem a) ∧
      ∀ j, j < 128*n → t.getMem (Menu.flag j) = 0 := by
  obtain ⟨t,path,last,_,flags⟩ := Menu.run pc pos lim count
  have first : CodeAt image 0x6d8c Menu.setupCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have endAt : CodeAt image 0x6da4 Menu.endCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have r := symRun_sound Menu.setup first s pc True.intro
  have bound : ((Menu.setup.res.toState s).getReg .x7).toNat = 0x80000 + 64*(128*n) := by
    change ((s.getReg .x26 <<< (13 : Nat)) + 0x80000).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,count,
      show (0x80000 : Word).toNat = 0x80000 from rfl]
    omega
  obtain ⟨u,q,p,b,m⟩ := frame_loop (s := Menu.setup.res.toState s) (i := 0) (n := 128*n)
    (128*n) (by omega) (by omega) (if_pos (by omega)).symm rfl bound
  have f := symRun_sound Menu.finish endAt u p True.intro
  have seq : Steps image s (3+3*(128*n)+1) (3+3*(128*n)+1) _ := (r.trans q).trans f
  have eq := unique_end path (seq.of_eq (by omega) rfl)
  refine ⟨t,path,last,?_,?_,flags⟩
  · rw [eq]; exact b
  · rw [eq]; exact m

def Height.count (h : Height) := 2^h.value.toNat

/-- From the end of the row copy to the initial seek. The height fixes
both the count of cleared owner menus and the selected tree. -/
theorem clear_to_seek (pc : s.pc = 0x6d8c) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value) (count : s.getReg .x26 = atByte h.count) :
    ∃ t, Steps image s (4+384*h.count+h.total) (4+384*h.count+h.total) t ∧
      Seeking h t ∧ t.getReg .x2 = 0x18d0 ∧ t.getMem 0x100000 = h.link ∧
      t.getMem 0x100008 = s.getMem 4320 ∧
      (∀ j, j < 128*h.count → t.getMem (Menu.flag j) = 0) ∧
      (∀ a, RetryWord a → t.getMem a = s.getMem a) ∧
      (∀ a, Bitmap.Region a → t.getMem a = s.getMem a) ∧
      ∀ a : Word, 0x18d0 ≤ a.toNat → a.toNat ≤ 0x1920 → a ≠ 0x18f8 → t.getMem a = s.getMem a := by
  have pos : 0 < h.count := by cases h <;> decide
  have lim : h.count ≤ 64 := by cases h <;> decide
  have num : (s.getReg .x26).toNat = h.count := by rw [count]; cases h <;> rfl
  obtain ⟨u,r,e,x,m,f⟩ := clear pc pos lim num
  obtain ⟨t,q,k,b,a,c,_,_,g⟩ := to_seek e (x.trans base)
    ((m _ (by unfold OutsideMenu; decide)).trans height)
  refine ⟨t,r.trans q,k,b,a,c.trans (m _ (by unfold OutsideMenu; decide)),?_,?_,?_,?_⟩
  · intro j hj
    exact (g.menu j (by omega)).trans (f j hj)
  · intro p hp
    refine (g.retry p hp).trans (m p ?_)
    rcases hp with small|high
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at small
      rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold OutsideMenu <;> decide
    · exact .inr (by omega)
  · intro p hp
    refine (g.history p hp).trans (m p (.inl ?_))
    unfold Bitmap.Region at hp
    omega
  · intro p _ hi ne
    refine (g p ne ⟨?_,.inl (by omega),.inl (by omega)⟩).trans (m p (.inl (by omega)))
    rintro rfl; exact absurd hi (by decide)

end Alias29.U2752.Signer.Scan.Stores.Owner

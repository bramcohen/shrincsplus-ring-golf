import SignUpperScreenCode

/-! From the second half's return to the offer caller, including
the exact digit count, pair mask, refusal counter, and instruction costs. -/
namespace Alias29.U2752.Signer.UpperScreen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT0Screen
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1500000

variable {s t u entry : MachineState} {i : Nat} {l : Layer}

def sample (l : Layer) (d : Nat → Nat) (i : Nat) :=
  (adjusted l (word (d i)) (word (size l-i))).toNat

def countBelow (l : Layer) (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => countBelow l d n + if sample l d n < top l then 1 else 0

theorem count_le (l : Layer) (d : Nat → Nat) (n : Nat) : countBelow l d n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [countBelow]; split <;> omega

theorem size_le (l : Layer) : size l ≤ 22 := by cases l <;> decide

def startCost (l : Layer) := 5 + turnCost l * size l + 2

private structure Cur (l : Layer) (entry : MachineState) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = if i < size l then countPC l else checkPC l
  ptr : s.getReg .x13 = word (0x42000+8*i)
  acc : s.getReg .x14 = word (countBelow l (digits entry) i)
  bound : s.getReg .x15 = word (top l)
  left : s.getReg .x16 = word (size l-i)
  saved : Restored entry s

private theorem step (cur : Cur l entry i s) (hi : i < size l) :
    ∃ t, Steps image s (turnCost l) (turnCost l) t ∧ Cur l entry (i+1) t := by
  have len := size_le l
  have dec : word (size l-i) + 18446744073709551615 = word (size l-(i+1)) := by
    rw [show size l-i = size l-(i+1)+1 by omega,add_word,BitVec.add_assoc]
    exact BitVec.add_zero _
  have eq : word (size l-(i+1)) = 0 ↔ size l ≤ i+1 := by
    rw [BitVec.toNat_eq,nat_word (by omega),show (0 : Word).toNat = 0 from rfl]
    omega
  have ok : accessValid (s.getReg .x13) 8 = true := by
    rw [cur.ptr]
    apply accessValid_of_nat
    · rw [nat_word (by omega),MEMORY_BYTES]
      omega
    · rw [nat_word (by omega)]
      omega
  obtain ⟨t,r,out⟩ := turn l (cur.pc.trans (if_pos hi)) ok
  refine ⟨_,r,⟨?_,?_,?_,out.top.trans cur.bound,?_,
    ⟨out.link.trans cur.saved.link,out.base.trans cur.saved.base,
      fun a => (out.mem a).trans (cur.saved.mem a)⟩⟩⟩
  · rw [out.pc,cur.left,dec]
    simp only [bne_iff_ne,ne_eq,eq,not_le]
  · rw [out.ptr,cur.ptr,show (8 : Word) = word 8 from rfl,← add_word,
      Nat.mul_succ,Nat.add_assoc]
  · rw [out.acc,cur.acc,cur.ptr,cur.left,cur.bound,cur.saved.mem,countBelow,
      add_word (countBelow l (digits entry) i)]
    have bound : top l < 2^64 := by cases l <;> decide
    have digitWord : word (digits entry i) = entry.getMem (word (0x42000+8*i)) :=
      by simp [word,digits,digit]
    simp only [sample,digitWord,BitVec.ult,decide_eq_true_eq,nat_word bound]
    split <;> rfl
  · rw [out.left,cur.left,dec]

private theorem walk (l : Layer) (pc : entry.pc = entryPC l) (n : Nat) (hn : n ≤ size l) :
    ∃ t, Steps image entry (5+turnCost l*n) (5+turnCost l*n) t ∧ Cur l entry n t := by
  induction n with
  | zero =>
    obtain ⟨t,r,here,save,ptr,acc,bound,left⟩ := beginCount l pc
    exact ⟨_,r,⟨here.trans (if_pos (by cases l <;> decide)).symm,ptr,acc,bound,left,save⟩⟩
  | succ n ih =>
    obtain ⟨s,r,cur⟩ := ih (by omega)
    obtain ⟨t,q,next⟩ := step cur hn
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ⟨_,r.trans q,next⟩

theorem starts (l : Layer) (pc : entry.pc = entryPC l) :
    ∃ t, Steps image entry (startCost l) (startCost l) t ∧ Restored entry t ∧
      t.getReg .x13 = word (0x420a8+8*extra l) ∧
      t.pc = if countBelow l (digits entry) (size l) < size l - 2 then refusePC l else resetPC l := by
  obtain ⟨s,r,cur⟩ := walk l pc (size l) le_rfl
  obtain ⟨t,q,keep,here⟩ := checkCount l (cur.pc.trans (if_neg (Nat.lt_irrefl _)))
  refine ⟨_,r.trans q,⟨keep.link.trans cur.saved.link,keep.base.trans cur.saved.base,
    fun a => (keep.mem a).trans (cur.saved.mem a)⟩,?_,?_⟩
  · rw [keep.ptr,cur.ptr,show 0x42000+8*size l = 0x420a8+8*extra l by unfold size; omega]
  · have := count_le l (digits entry) (size l)
    have len := size_le l
    rw [here,cur.acc,nat_word (by omega)]

def pairMask (l : Layer) (d : Nat → Nat) :=
  mask (fun i => d (i+extra l)) 0 0 (table l)

def pairsCost (l : Layer) (d : Nat → Nat) :=
  price (fun i => d (i+extra l)) 0 (table l)

theorem pairs (l : Layer) (pc : s.pc = rowsPC l)
    (ptr : s.getReg .x13 = word (0x420a8+8*extra l)) (init : s.getReg .x14 = 0) :
    ∃ t, Steps image s (pairsCost l (digits s)) (pairsCost l (digits s)) t ∧
      t.pc = maskPC l ∧ Keeps s t ∧ t.getReg .x14 = pairMask l (digits s) := by
  obtain ⟨t,r,here,keep,value⟩ := table_run_at (extra := extra l) (by cases l <;> decide)
    pc ptr (UpperScreen.rows_at l) (by cases l <;> decide) (by cases l <;> decide)
  rw [init] at value
  exact ⟨_,r,here.trans (by cases l <;> rfl),keep,value⟩

def passed (l : Layer) (d : Nat → Nat) : Prop :=
  size l - 2 ≤ countBelow l d (size l) ∧ pairMask l d = full l

instance (l : Layer) (d : Nat → Nat) : Decidable (passed l d) := by unfold passed; infer_instance

def screeningCost (l : Layer) (d : Nat → Nat) :=
  if countBelow l d (size l) < size l - 2 then startCost l else startCost l + 3 + pairsCost l d

def cost (l : Layer) (d : Nat → Nat) := screeningCost l d + if passed l d then 2 else 7

def answer (l : Layer) (d : Nat → Nat) (pad : Word) : Word :=
  if passed l d then 1 else if (pad+1).toNat < 14 then 0 else 4

def budget : Layer → Nat | .one => 386 | .two => 353 | .three => 452

theorem cost_le (l : Layer) (d : Nat → Nat) : cost l d ≤ budget l := by
  have total : startCost l + 3 + (tableCode 0 (table l)).length + 7 = budget l := by
    cases l <;> decide
  have bound : pairsCost l d ≤ (tableCode 0 (table l)).length := price_le _ _ _
  unfold cost screeningCost
  split_ifs <;> omega

theorem screen (l : Layer) (atPC : entry.pc = entryPC l) :
    ∃ t, Steps image entry (screeningCost l (digits entry)) (screeningCost l (digits entry)) t ∧
      Restored entry t ∧ t.pc = if passed l (digits entry) then maskPC l + 8 else refusePC l := by
  obtain ⟨s,a,keep,ptr,last⟩ := UpperScreen.starts l atPC
  unfold screeningCost
  by_cases few : countBelow l (digits entry) (size l) < size l - 2
  · rw [if_pos few] at last
    have bad : ¬passed l (digits entry) := fun h => (not_lt.mpr h.1) few
    rw [if_pos few,if_neg bad]
    exact ⟨_,a,keep,last⟩
  rw [if_neg few] at last
  rw [if_neg few]
  have b := clear l last
  let v := (s.setReg .x14 0).setPC (rowsPC l)
  have ds : digits v = digits entry := keep.digits_eq
  obtain ⟨t,r,atEnd,out,m⟩ := UpperScreen.pairs (s := v) l rfl ptr rfl
  rw [ds] at r m
  obtain ⟨u,q,final,eq⟩ := compareMask l atEnd
  have frame := out.trans final
  refine ⟨_,(((a.trans b).trans r).trans q).of_eq (by omega) (by omega),
    ⟨frame.link.trans keep.link,frame.base.trans keep.base,fun x => (frame.mem x).trans (keep.mem x)⟩,?_⟩
  have good : passed l (digits entry) ↔ pairMask l (digits entry) = full l :=
    and_iff_right (not_lt.mp few)
  simp only [eq,m,bne_iff_ne,ne_eq,ite_not,good]

structure Done (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = s.getReg .x31
  link : t.getReg .x1 = s.getReg .x31
  base : t.getReg .x2 = s.getReg .x2
  result : t.getReg .x10 = answer l (digits s) (s.getMem 0x18f8)
  mem : ∀ a, t.getMem a =
    if a = 0x18f8 ∧ ¬passed l (digits s) then s.getMem 0x18f8 + 1 else s.getMem a

theorem run (l : Layer) (atPC : entry.pc = entryPC l) (base : entry.getReg .x2 = 0x18d0)
    (even : (entry.getReg .x31).toNat % 2 = 0) :
    ∃ t, Steps image entry (cost l (digits entry)) (cost l (digits entry)) t ∧ Done l entry t := by
  obtain ⟨s,r,out,last⟩ := UpperScreen.screen l atPC
  have h : (s.getReg .x1).toNat % 2 = 0 := by rw [out.link,even]
  unfold cost
  by_cases yes : passed l (digits entry)
  · rw [if_pos yes] at last ⊢
    refine ⟨_,r.trans (finish last h (.inr (.inl rfl)) (yes_at l)),
      ⟨out.link,out.link,out.base,?_,?_⟩⟩
    · rw [answer,if_pos yes]; rfl
    · intro a
      simp only [yes,not_true_eq_false,and_false,if_false]
      exact out.mem a
  rw [if_neg yes] at last ⊢
  obtain ⟨u,q,exit,link,b,mem⟩ := refused l last (out.base.trans base)
  have link' := link.trans out.link
  have e : (u.getReg .x1).toNat % 2 = 0 := by rw [link,h]
  rw [out.mem] at exit
  have f (a : Word) : u.getMem a =
      if a = 0x18f8 ∧ ¬passed l (digits entry) then entry.getMem 0x18f8 + 1 else entry.getMem a := by
    simp only [yes,not_false_eq_true,and_true,mem,out.mem]
  by_cases more : (entry.getMem 0x18f8 + 1).toNat < 14
  · rw [if_pos more] at exit
    refine ⟨_,r.trans (q.trans (finish exit e (.inl rfl) (no_at l))),
      ⟨link',link',b.trans out.base,?_,f⟩⟩
    rw [answer,if_neg yes,if_pos more]; rfl
  · rw [if_neg more] at exit
    refine ⟨_,r.trans (q.trans (finish exit e (.inr (.inr rfl)) (stop_at l))),
      ⟨link',link',b.trans out.base,?_,f⟩⟩
    rw [answer,if_neg yes,if_neg more]; rfl

end Alias29.U2752.Signer.UpperScreen

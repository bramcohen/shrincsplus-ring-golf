import SignHT0Callback
import SignLogOwnerShort2752

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.Signer.HT0Screen.Capped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

private def setupCode : List (BitVec 32) :=
  [0x000f8093,0x000426b7,0x00000713,0x03500793,0x01500813]
private def countCode : List (BitVec 32) :=
  [0x0006b303,0x00f33333,0x00670733,0x00868693,0xfff80813,0xfe0816e3]
private def checkCode : List (BitVec 32) := [0x01373393,0x36039063]

private theorem setup_at : CodeAt SignerLog.image 0x229c setupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem count_at : CodeAt SignerLog.image 0x22b0 countCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem check_at : CodeAt SignerLog.image 0x22c8 checkCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s t entry : MachineState} {i : Nat}

private structure Cur (entry : MachineState) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = if i < 21 then 0x22b0 else 0x22c8
  ptr : s.getReg .x13 = word (0x42000+8*i)
  acc : s.getReg .x14 = word (below (digits entry) i)
  top : s.getReg .x15 = 53
  left : s.getReg .x16 = word (21-i)
  restored : Restored entry s

private theorem step (cur : Cur entry i s) (h : i < 21) :
    ∃ t, Steps SignerLog.image s 6 6 t ∧ Cur entry (i+1) t := by
  have dec : word (21-i) + 18446744073709551615 = word (21-(i+1)) := by
    rw [show 21-i = 21-(i+1)+1 by omega, add_word, BitVec.add_assoc]
    exact BitVec.add_zero _
  have eq : word (21-(i+1)) = 0 ↔ 21 ≤ i+1 := by
    rw [BitVec.toNat_eq, nat_word (by omega), show (0 : Word).toNat = 0 from rfl]
    omega
  have valid : accessValid (s.getReg .x13) 8 = true := by
    rw [cur.ptr]
    apply accessValid_of_nat
    · rw [nat_word (by omega), MEMORY_BYTES]
      omega
    · rw [nat_word (by omega)]
      omega
  refine ⟨_,symRun_sound count count_at s (cur.pc.trans (if_pos h)) ?_,
    ⟨?_,?_,?_,cur.top,?_,⟨cur.restored.link,cur.restored.base,cur.restored.mem⟩⟩⟩
  · simpa only [Result.obligs, count.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero] using valid
  · simp only [Result.toState_pc, count.res, E.eval, CmpOp.eval, BinOp.eval, cur.left]
    change (if word (21-i) + 18446744073709551615 != 0 then (0x22b0 : Word) else 0x22c8) = _
    rw [dec]
    simp only [bne_iff_ne, ne_eq, eq, not_le]
  · change s.getReg .x13 + word 8 = _
    rw [cur.ptr, ← add_word, Nat.mul_succ, Nat.add_assoc]
  · change s.getReg .x14 +
      (if (s.getMem (s.getReg .x13)).ult (s.getReg .x15) then 1 else 0) = _
    rw [cur.acc, cur.ptr, cur.top, cur.restored.mem, below,
      add_word (below (digits entry) i)]
    simp only [BitVec.ult, decide_eq_true_eq]
    change _ + (if digits entry i < 53 then (1 : Word) else 0) = _
    split <;> rfl
  · change s.getReg .x16 + 18446744073709551615 = _
    rw [cur.left,dec]

private theorem walk (pc : entry.pc = 0x229c) (i : Nat) (hi : i ≤ 21) :
    ∃ t, Steps SignerLog.image entry (5+6*i) (5+6*i) t ∧ Cur entry i t := by
  induction i with
  | zero =>
    exact ⟨_,symRun_sound setup setup_at entry pc True.intro,
      ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩⟩⟩
  | succ i ih =>
    obtain ⟨s,r,cur⟩ := ih (by omega)
    obtain ⟨t,q,next⟩ := step cur hi
    exact ⟨t,(r.trans q).of_eq (by omega) (by omega),next⟩

theorem starts (pc : entry.pc = 0x229c) :
    ∃ t, Steps SignerLog.image entry 133 133 t ∧ Restored entry t ∧ t.getReg .x13 = 0x420a8 ∧
      t.pc = if below (digits entry) 21 < 19 then 0x262c else 0x22d0 := by
  obtain ⟨s,r,cur⟩ := walk pc 21 le_rfl
  have q := symRun_sound check check_at s (cur.pc.trans (if_neg (by decide))) True.intro
  refine ⟨_,r.trans q,⟨cur.restored.link,cur.restored.base,cur.restored.mem⟩,cur.ptr,?_⟩
  have h := below_le (digits entry) 21
  simp only [Result.toState_pc,check.res,E.eval,CmpOp.eval,BinOp.eval,cur.acc,BitVec.ult,
    decide_eq_true_eq, nat_word (show below (digits entry) 21 < 2^64 by omega)]
  change (if (if below (digits entry) 21 < 19 then (1 : Word) else 0) != 0 then _ else _) = _
  by_cases h : below (digits entry) 21 < 19 <;> simp only [h, ↓reduceIte] <;> rfl

variable {s t u entry : MachineState} {pc : Word}

private def resetCode : List (BitVec 32) := [0x00000713]
private def maskCode : List (BitVec 32) := [0x1ff00393,0x00771663]
private def refuseCode : List (BitVec 32) :=
  [0x02813383,0x00138393,0x02713423,0x00e3b393,0xbc039ce3]

private theorem reset_at : CodeAt SignerLog.image 0x22d0 resetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem mask_at : CodeAt SignerLog.image 0x261c maskCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem refuse_at : CodeAt SignerLog.image 0x262c refuseCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem rows_at : CodeAt SignerLog.image 0x22d4 (tableCode 0 rows) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pairs (atPC : s.pc = 0x22d4) (ptr : s.getReg .x13 = 0x420a8)
    (init : s.getReg .x14 = 0) :
    ∃ t, Steps SignerLog.image s (price (digits s) 0 rows) (price (digits s) 0 rows) t ∧
      t.pc = 0x261c ∧ Keeps s t ∧ t.getReg .x14 = mask (digits s) 0 0 rows := by
  rw [← init]
  exact table_run_in (extra := 0) (by decide) atPC ptr rows_at (by decide) (by decide)

theorem screen (atPC : entry.pc = 0x229c) :
    ∃ t, Steps SignerLog.image entry (screeningCost (digits entry)) (screeningCost (digits entry)) t ∧
      Restored entry t ∧ t.pc = if passed (digits entry) then 0x2624 else 0x262c := by
  obtain ⟨s,a,keep,ptr,last⟩ := starts atPC
  unfold screeningCost
  by_cases few : below (digits entry) 21 < 19
  · rw [if_pos few] at last
    have bad : ¬passed (digits entry) := fun h => (not_lt.mpr h.1) few
    rw [if_pos few,if_neg bad]
    exact ⟨_,a,keep,last⟩
  rw [if_neg few] at last
  rw [if_neg few]
  have b : Steps SignerLog.image s 1 1 (reset.res.toState s) := symRun_sound reset reset_at s last True.intro
  let v := reset.res.toState s
  have ds : digits v = digits entry := keep.digits_eq
  obtain ⟨t,r,atEnd,out,m⟩ := pairs (s := v) rfl ptr rfl
  rw [ds] at r m
  have q : Steps SignerLog.image t 2 2 (maskCheck.res.toState t) :=
    symRun_sound maskCheck mask_at t atEnd True.intro
  refine ⟨_,(((a.trans b).trans r).trans q).of_eq (by omega) (by omega),
    ⟨out.link.trans keep.link,out.base.trans keep.base,fun x => (out.mem x).trans (keep.mem x)⟩,?_⟩
  have eq : passed (digits entry) ↔ mask (digits entry) 0 0 rows = 511 :=
    and_iff_right (not_lt.mp few)
  simp only [Result.toState_pc,maskCheck.res,E.eval,CmpOp.eval,m,bne_iff_ne,eq]
  change (if mask (digits entry) 0 0 rows ≠ 511 then (0x262c : Word) else 0x2624) = _
  rw [ite_not]

private theorem refused (atPC : s.pc = 0x262c) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps SignerLog.image s 5 5 t ∧
      t.pc = (if (s.getMem 0x18f8 + 1).toNat < 14 then 0x2214 else 0x2640) ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = if a = 0x18f8 then s.getMem 0x18f8 + 1 else s.getMem a := by
  refine ⟨_,symRun_sound refuse refuse_at s atPC ?_,?_,rfl,rfl,?_⟩
  · simp only [Result.obligs,refuse.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
    decide
  · simp only [Result.toState_pc,refuse.res,E.eval,CmpOp.eval,BinOp.eval,base,
      BitVec.ult,decide_eq_true_eq]
    change (if (if (s.getMem 0x18f8 + 1).toNat < 14 then (1 : Word) else 0) != 0
      then (0x2214 : Word) else 0x2640) = _
    by_cases h : (s.getMem 0x18f8 + 1).toNat < 14 <;> simp only [h, ↓reduceIte] <;> rfl
  · intro a
    simp only [Result.toState_getMem,refuse.res,memEval,Addr.eval,E.eval,BinOp.eval,base]
    rfl

private theorem aligned (w : Word) (even : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases e : i = 0
  · subst i
    have low : w.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]
      simp [even]
    rw [BitVec.getLsbD_and,low,Bool.false_and]
  · simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
    simp [e]

theorem finish (atPC : s.pc = pc) (even : (s.getReg .x1).toNat % 2 = 0)
    {r : Nat} (range : r = 0 ∨ r = 1 ∨ r = 4) (code : CodeAt SignerLog.image pc (endCode r)) :
    Steps SignerLog.image s 2 2 ((s.setReg .x10 (word r)).setPC (s.getReg .x1)) := by
  have op : fetch SignerLog.image s = some (.base (.ADDI .x10 .x0 (imm r))) := by
    rcases range with rfl|rfl|rfl <;> exact (code.fetch s atPC).trans rfl
  let v := (s.setReg .x10 (word r)).setPC (pc+4)
  have load : ordinaryStep s (.base (.ADDI .x10 .x0 (imm r))) = some v := by
    unfold v
    rw [← atPC]
    rcases range with rfl|rfl|rfl <;> rfl
  have ret := Steps.of_ret code 1 rfl v rfl
  change Steps SignerLog.image v 1 1 (v.setPC (s.getReg .x1 &&& ~~~1#64)) at ret
  rw [aligned _ even] at ret
  exact .step op load ret

private theorem stop_at : CodeAt SignerLog.image 0x2640 (endCode 4) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem no_at : CodeAt SignerLog.image 0x2214 (endCode 0) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem yes_at : CodeAt SignerLog.image 0x2624 (endCode 1) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem run (atPC : entry.pc = 0x229c) (base : entry.getReg .x2 = 0x18d0)
    (even : (entry.getReg .x31).toNat % 2 = 0) :
    ∃ t, Steps SignerLog.image entry (cost (digits entry)) (cost (digits entry)) t ∧ Done entry t := by
  obtain ⟨s,r,out,last⟩ := screen atPC
  have h : (s.getReg .x1).toNat % 2 = 0 := by rw [out.link,even]
  unfold cost
  by_cases yes : passed (digits entry)
  · rw [if_pos yes] at last ⊢
    refine ⟨_,r.trans (finish last h (.inr (.inl rfl)) yes_at),
      ⟨out.link,out.link,out.base,?_,?_⟩⟩
    · rw [answer,if_pos yes]; rfl
    · intro a
      simp only [yes,not_true_eq_false,and_false,if_false]
      exact out.mem a
  rw [if_neg yes] at last ⊢
  obtain ⟨u,q,exit,link,b,mem⟩ := refused last (out.base.trans base)
  have l := link.trans out.link
  have e : (u.getReg .x1).toNat % 2 = 0 := by rw [link,h]
  rw [out.mem] at exit
  have f (a : Word) : u.getMem a =
      if a = 0x18f8 ∧ ¬passed (digits entry) then entry.getMem 0x18f8 + 1 else entry.getMem a := by
    simp only [yes,not_false_eq_true,and_true,mem,out.mem]
  by_cases more : (entry.getMem 0x18f8 + 1).toNat < 14
  · rw [if_pos more] at exit
    refine ⟨_,r.trans (q.trans (finish exit e (.inl rfl) no_at)),
      ⟨l,l,b.trans out.base,?_,f⟩⟩
    rw [answer,if_neg yes,if_pos more]; rfl
  · rw [if_neg more] at exit
    refine ⟨_,r.trans (q.trans (finish exit e (.inr (.inr rfl)) stop_at)),
      ⟨l,l,b.trans out.base,?_,f⟩⟩
    rw [answer,if_neg yes,if_neg more]; rfl

#print axioms starts
#print axioms rows_at
#print axioms pairs
#print axioms screen
#print axioms finish
#print axioms run
end Alias29.U2752.Signer.HT0Screen.Capped

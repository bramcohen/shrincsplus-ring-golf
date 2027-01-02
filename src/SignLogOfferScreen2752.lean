import SignLogOfferHalf2752
import SignUpperCallback
import StepsVerificationPaths

namespace Alias29.U2752.SignerLog.Scan.OfferPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer

open TargetStages (stop)
open PathWindow (Quiet slice slice_at slice_run)
open Alias29.U2752.Signer.OfferZero (program region at_region)
set_option autoImplicit false

variable {s t u : MachineState} (z : Signer.Scan.Attached.Layer)


open HT0Screen UpperScreen
variable {entry : MachineState} {i : Nat} {l : UpperScreen.Layer}

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem Travel.of_eq {z : Signer.Scan.Attached.Layer} {k n c d : Nat}
    (a : Travel z s n c t) (hn : n = k) (hc : c = d) : Travel z s k d t := by
  subst k d
  exact a

theorem initCount {n c : Nat} (pc : s.pc = entryPC l)
    (run : Steps program s n c t) (le : n ≤ 5) : Travel z s n c t := by
  refine moved z (count := 5) (p := entryPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem nextDigit {n c : Nat} (pc : s.pc = countPC l)
    (run : Steps program s n c t) (le : n ≤ (turnCost l)) : Travel z s n c t := by
  refine moved z (count := (turnCost l)) (p := countPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem lastCount {n c : Nat} (pc : s.pc = checkPC l)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := checkPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

private structure Cur (l : Layer) (entry : MachineState) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = if i < UpperScreen.size l then countPC l else checkPC l
  ptr : s.getReg .x13 = word (0x42000+8*i)
  acc : s.getReg .x14 = word (countBelow l (digits entry) i)
  bound : s.getReg .x15 = word (top l)
  left : s.getReg .x16 = word (UpperScreen.size l-i)
  saved : Restored entry s

private theorem step (cur : Cur l entry i s) (hi : i < UpperScreen.size l) :
    ∃ t, Travel z s (turnCost l) (turnCost l) t ∧ Cur l entry (i+1) t := by
  have len := size_le l
  have dec : word (UpperScreen.size l-i) + 18446744073709551615 = word (UpperScreen.size l-(i+1)) := by
    rw [show UpperScreen.size l-i = UpperScreen.size l-(i+1)+1 by omega,add_word,BitVec.add_assoc]
    exact BitVec.add_zero _
  have eq : word (UpperScreen.size l-(i+1)) = 0 ↔ UpperScreen.size l ≤ i+1 := by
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
  have r := nextDigit z (cur.pc.trans (if_pos hi)) r le_rfl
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

private theorem walk (l : Layer) (pc : entry.pc = entryPC l) (n : Nat) (hn : n ≤ UpperScreen.size l) :
    ∃ t, Travel z entry (5+turnCost l*n) (5+turnCost l*n) t ∧ Cur l entry n t := by
  induction n with
  | zero =>
    obtain ⟨t,r,here,save,ptr,acc,bound,left⟩ := beginCount l pc
    exact ⟨_,initCount z pc r le_rfl,⟨here.trans (if_pos (by cases l <;> decide)).symm,ptr,acc,bound,left,save⟩⟩
  | succ n ih =>
    obtain ⟨s,r,cur⟩ := ih (by omega)
    obtain ⟨t,q,next⟩ := step z cur hn
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ⟨_,r.trans q,next⟩

theorem countScreen (l : Layer) (pc : entry.pc = entryPC l) :
    ∃ t, Travel z entry (startCost l) (startCost l) t ∧ Restored entry t ∧
      t.getReg .x13 = word (0x420a8+8*extra l) ∧
      t.pc = if countBelow l (digits entry) (UpperScreen.size l) < UpperScreen.size l - 2 then refusePC l else resetPC l := by
  obtain ⟨s,r,cur⟩ := walk z l pc (UpperScreen.size l) le_rfl
  obtain ⟨t,q,keep,here⟩ := checkCount l (cur.pc.trans (if_neg (Nat.lt_irrefl _)))
  have q := lastCount z (cur.pc.trans (if_neg (Nat.lt_irrefl _))) q le_rfl
  refine ⟨_,r.trans q,⟨keep.link.trans cur.saved.link,keep.base.trans cur.saved.base,
    fun a => (keep.mem a).trans (cur.saved.mem a)⟩,?_,?_⟩
  · rw [keep.ptr,cur.ptr,show 0x42000+8*UpperScreen.size l = 0x420a8+8*extra l by unfold UpperScreen.size; omega]
  · have := count_le l (digits entry) (UpperScreen.size l)
    have len := size_le l
    rw [here,cur.acc,nat_word (by omega)]

theorem resetMask {n c : Nat} (pc : s.pc = resetPC l)
    (run : Steps program s n c t) (le : n ≤ 1) : Travel z s n c t := by
  refine moved z (count := 1) (p := resetPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem testMask {n c : Nat} (pc : s.pc = maskPC l)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := maskPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem pairScreen (l : Layer) (pc : s.pc = rowsPC l)
    (ptr : s.getReg .x13 = word (0x420a8+8*extra l)) (init : s.getReg .x14 = 0) :
    ∃ t, Travel z s (pairsCost l (digits s)) (pairsCost l (digits s)) t ∧
      t.pc = maskPC l ∧ Keeps s t ∧ t.getReg .x14 = pairMask l (digits s) := by
  let rows := tableCode 0 (table l)
  have old : CodeAt (slice (rowsPC l) rows) (rowsPC l) rows :=
    slice_at (by cases l <;> decide) (by cases l <;> decide)
      (by unfold rows; cases l <;> decide)
  have placed : CodeAt SignerLog.image (rowsPC l) rows := by
    unfold rows
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have clear : ∀ w : MachineState, (rowsPC l).toNat ≤ w.pc.toNat →
      w.pc.toNat < (rowsPC l).toNat + 4 * rows.length → ¬ stop z w := by
    intro w lo hi
    have band := And.intro lo hi
    unfold rows at band
    rintro (e|e|e) <;> rw [e] at band <;> cases z <;> cases l <;> exact absurd band (by decide)
  obtain ⟨t,r,here,keep,value⟩ := table_run_in (n := 0) (rs := table l) (extra := extra l) (by cases l <;> decide)
    pc ptr old (by cases l <;> decide) (by cases l <;> decide)
  rw [init] at value
  obtain ⟨steps,q⟩ := slice_run placed clear r
  exact ⟨_,⟨le_rfl,steps,q⟩,here.trans (by cases l <;> rfl),keep,value⟩

theorem screened (l : Layer) (atPC : entry.pc = entryPC l) :
    ∃ t, Travel z entry (UpperScreen.screeningCost l (digits entry)) (UpperScreen.screeningCost l (digits entry)) t ∧
      Restored entry t ∧ t.pc = if passed l (digits entry) then maskPC l + 8 else refusePC l := by
  obtain ⟨s,a,keep,ptr,last⟩ := countScreen z l atPC
  unfold UpperScreen.screeningCost
  by_cases few : countBelow l (digits entry) (UpperScreen.size l) < UpperScreen.size l - 2
  · rw [if_pos few] at last
    have bad : ¬passed l (digits entry) := fun h => (not_lt.mpr h.1) few
    rw [if_pos few,if_neg bad]
    exact ⟨_,a,keep,last⟩
  rw [if_neg few] at last
  rw [if_neg few]
  have b := resetMask z last (UpperScreen.clear l last) le_rfl
  let v := (s.setReg .x14 0).setPC (rowsPC l)
  have ds : digits v = digits entry := keep.digits_eq
  obtain ⟨t,r,atEnd,out,m⟩ := pairScreen (s := v) z l rfl ptr rfl
  rw [ds] at r m
  obtain ⟨u,q,final,eq⟩ := compareMask l atEnd
  have q := testMask z atEnd q le_rfl
  have frame := out.trans final
  refine ⟨_,(((a.trans b).trans r).trans q).of_eq (by omega) (by omega),
    ⟨frame.link.trans keep.link,frame.base.trans keep.base,fun x => (frame.mem x).trans (keep.mem x)⟩,?_⟩
  have good : passed l (digits entry) ↔ pairMask l (digits entry) = full l :=
    and_iff_right (not_lt.mp few)
  simp only [eq,m,bne_iff_ne,ne_eq,ite_not,good]

theorem rejectAt {n c : Nat} (pc : s.pc = refusePC l)
    (run : Steps program s n c t) (le : n ≤ 5) : Travel z s n c t := by
  refine moved z (count := 5) (p := refusePC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem returnYes {n c : Nat} (pc : s.pc = maskPC l + 8)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := maskPC l + 8) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem returnNo {n c : Nat} (pc : s.pc = noPC l)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := noPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem returnStop {n c : Nat} (pc : s.pc = refusePC l + 20)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := refusePC l + 20) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem finishScreen (l : Layer) (atPC : entry.pc = entryPC l) (base : entry.getReg .x2 = 0x18d0)
    (even : (entry.getReg .x31).toNat % 2 = 0) :
    ∃ t, Travel z entry (UpperScreen.cost l (digits entry)) (UpperScreen.cost l (digits entry)) t ∧ Done l entry t := by
  obtain ⟨s,r,out,last⟩ := screened z l atPC
  have h : (s.getReg .x1).toNat % 2 = 0 := by rw [out.link,even]
  unfold UpperScreen.cost
  by_cases yes : passed l (digits entry)
  · rw [if_pos yes] at last ⊢
    refine ⟨_,r.trans (returnYes z last (finish last h (.inr (.inl rfl)) (yes_at l)) le_rfl),
      ⟨out.link,out.link,out.base,?_,?_⟩⟩
    · rw [UpperScreen.answer,if_pos yes]; rfl
    · intro a
      simp only [yes,not_true_eq_false,and_false,if_false]
      exact out.mem a
  rw [if_neg yes] at last ⊢
  obtain ⟨u,q,exit,link,b,mem⟩ := refused l last (out.base.trans base)
  have q := rejectAt z last q le_rfl
  have link' := link.trans out.link
  have e : (u.getReg .x1).toNat % 2 = 0 := by rw [link,h]
  rw [out.mem] at exit
  have f (a : Word) : u.getMem a =
      if a = 0x18f8 ∧ ¬passed l (digits entry) then entry.getMem 0x18f8 + 1 else entry.getMem a := by
    simp only [yes,not_false_eq_true,and_true,mem,out.mem]
  by_cases more : (entry.getMem 0x18f8 + 1).toNat < 14
  · rw [if_pos more] at exit
    refine ⟨_,r.trans (q.trans (returnNo z exit (finish exit e (.inl rfl) (no_at l)) le_rfl)),
      ⟨link',link',b.trans out.base,?_,f⟩⟩
    rw [UpperScreen.answer,if_neg yes,if_pos more]; rfl
  · rw [if_neg more] at exit
    refine ⟨_,r.trans (q.trans (returnStop z exit (finish exit e (.inr (.inr rfl)) (stop_at l)) le_rfl)),
      ⟨link',link',b.trans out.base,?_,f⟩⟩
    rw [UpperScreen.answer,if_neg yes,if_neg more]; rfl

end Alias29.U2752.SignerLog.Scan.OfferPath

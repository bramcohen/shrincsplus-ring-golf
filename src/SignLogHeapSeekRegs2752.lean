import SignLogHeapStepFrame2752
import SignLogHeapRuleSeek2752

/-!
The seek dispatch of `SignLogHeapRuleSeek2752` with the registers a row starts from: at seek word
24 after the join, x9 is the drawn child (`Heap.supplier`), x8 the partner child (`Heap.other`),
x13 STEP, x14 its low bit and x16 CUR (`RowRegs`). `seek_rule_regs` is `seek_rule` with that
extra conclusion in the `row` case. No hypotheses beyond `AtSeek`.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
open SignerLog.Scan.PathWindow (slice slice_at)
open SignerLog.Scan.PathWindow (slice_run Quiet)
open TopSeek (Span Kept Children loc word_eq_getWord32)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {s t u : MachineState} {j k m : ℕ}

/-- The partner child of the active join: the child the low bit of STEP does not pick. -/
def Heap.other (H : Heap) : ℕ := 2 * H.active + (1 - H.top.step % 2)

/-- The registers a row starts from. -/
structure RowRegs (H : Heap) (t : MachineState) : Prop where
  drawn : t.getReg .x9 = addr H.supplier
  partner : t.getReg .x8 = addr H.other
  step : t.getReg .x13 = (BitVec.ofNat 32 H.top.step).zeroExtend 64
  side : t.getReg .x14 = TopSeek.side ((BitVec.ofNat 32 H.top.step).zeroExtend 64)
  cursor : t.getReg .x16 = H.top.cur.zeroExtend 64

private theorem left_nat (a : ℕ) (ha : a < 1984) :
    ((w a <<< (7 : Nat)) + 0x92000 : Word).toNat = 598016 + 128 * a := by
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,w,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show a < 2^64 by omega)]
  change (a * 2^7 % 2^64 + 0x92000) % 2^64 = _
  omega

private theorem offset_nat (st : ℕ) :
    (TopSeek.offset ((BitVec.ofNat 32 st).zeroExtend 64)).toNat = 64 * (st % 2) := by
  have e : TopSeek.side ((BitVec.ofNat 32 st).zeroExtend 64) = BitVec.ofNat 64 (st % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [TopSeek.side,BitVec.toNat_and,BitVec.toNat_ofNat,show (1 : Word).toNat = 1 from rfl,
      Nat.and_one_is_mod]
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  rw [TopSeek.offset,e,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

theorem side_nat (st : ℕ) :
    TopSeek.side ((BitVec.ofNat 32 st).zeroExtend 64) = BitVec.ofNat 64 (st % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [TopSeek.side,BitVec.toNat_and,BitVec.toNat_ofNat,show (1 : Word).toNat = 1 from rfl,
    Nat.and_one_is_mod]
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem Here.other (a : Here l I H s) (inner : H.active < count l / 2) :
    TopSeek.other s = addr H.other := by
  have := LowerFrames.count_le l
  have hs : H.other < count l := by unfold Heap.other; omega
  have off : TopSeek.offset ((BitVec.ofNat 32 H.top.step).zeroExtend 64) =
      BitVec.ofNat 64 (64 * (H.top.step % 2)) := by
    apply BitVec.eq_of_toNat_eq; rw [offset_nat,BitVec.toNat_ofNat]; omega
  have x : (BitVec.ofNat 64 (64 * (H.top.step % 2)) ^^^ 64 : Word) =
      BitVec.ofNat 64 (64 * (1 - H.top.step % 2)) := by
    rcases Nat.mod_two_eq_zero_or_one H.top.step with e | e <;> rw [e] <;> decide
  rw [TopSeek.other,a.field16,if_pos inner,a.field24,off,x]
  apply BitVec.eq_of_toNat_eq
  rw [addr_lt hs,BitVec.toNat_add,left_nat _ (by omega),BitVec.toNat_ofNat]
  unfold Heap.other
  have : 1 - H.top.step % 2 ≤ 1 := by omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Join entry: either the saved row (word 24) or the descent to the supplier. -/
private theorem join_regs_head (a : Here l I H s) (pc : s.pc = loc (seekPC l) 6)
    (inner : H.active < count l / 2) :
    ∃ t, Plain l s t (if H.top.cur ≠ 0 then 9 else 12) ∧ t.mem = s.mem ∧
      (if H.top.cur ≠ 0 then SeekEnd l I H t .row ∧ RowRegs H t else SeekEnd l I H t .descend) := by
  obtain ⟨t,run,next,ch⟩ := (LogHeap.Seek.shared l).join pc a.span
  have pl := seek_plain run
  have kt := a.kept ch.toKept
  have bt := a.batch
  by_cases cur : H.top.cur ≠ 0
  · have lv : TopSeek.live s = true := a.live.2 cur
    simp only [TopSeek.joinCost,TopSeek.joinPC,lv,if_true] at pl next
    have fr : t.getReg .x4 = s.getReg .x4 := by
      rw [ch.frame,if_pos (by simp [lv])]
    simp only [if_pos cur]
    refine ⟨t,pl,ch.mem,⟨(kt fr).real,next,fr.trans a.frame⟩,ch.drawn.trans (a.draw inner),
      ch.partner.trans (a.other inner),ch.step.trans a.field24,by rw [ch.bit,a.field24],
      ch.cursor.trans a.field28⟩
  · have lv : TopSeek.live s = false := by
      cases e : TopSeek.live s
      · rfl
      · exact absurd (a.live.1 e) cur
    simp only [TopSeek.joinCost,TopSeek.joinPC,lv,bt,Bool.false_eq_true,if_false]
      at pl next
    have fr : t.getReg .x4 = TopSeek.draw s := by
      rw [ch.frame,if_neg (by simp [lv,bt])]
    simp only [if_neg cur]
    have hs : H.supplier < count l := by unfold Heap.supplier; omega
    refine ⟨t,pl,ch.mem,⟨?_,?_,?_,?_⟩⟩
    · exact (a.real.congr ch.mem (keeps_kept ch.toKept)).descend
    · rw [next,loc,Nat.mul_zero,BitVec.add_zero]
    · have := a.active.1
      simp only [Heap.descend,Heap.supplier] at hs ⊢
      omega
    · rw [fr,a.draw inner]; rfl

private theorem join_regs (a : Here l I H s) (pc : s.pc = loc (seekPC l) 6)
    (inner : H.active < count l / 2) :
    ∃ t, Plain l s t (if H.top.cur ≠ 0 then 9 else 12) ∧
      (if H.top.cur ≠ 0 then SeekEnd l I H t .row ∧ RowRegs H t else SeekEnd l I H t .descend) := by
  obtain ⟨t,pl,_,out⟩ := join_regs_head a pc inner
  exact ⟨t,pl,out⟩

#print axioms join_regs

/-- Phase rule 1 with the row registers. -/
theorem seek_rule_regs_frame (at0 : AtSeek l I H s) :
    ∃ t, Plain l s t (seekSteps l H) ∧ Traverse.SearchKeep s t ∧ SeekEnd l I H t (seekCase l H) ∧
      (seekCase l H = .row → RowRegs H t) := by
  have a := at0.here
  have c4 := count_ge l
  obtain ⟨t,run,next,x4,kp⟩ := LogHeap.Seek.visit l at0.pc a.span
  have pl := seek_plain run
  have at1 := a.kept kp x4
  by_cases r : H.active = 1
  · have rt : TopSeek.root s = true := a.root.2 r
    have inner : H.active < count l / 2 := by omega
    simp only [TopSeek.seekCost,LowerSeek.seekPC,rt,if_true] at pl next
    obtain ⟨u,pu,mem,eu⟩ := join_regs_head at1 next inner
    have e1 : seekCase l H = if H.top.cur ≠ 0 then .row else .descend := by
      rw [seekCase,if_pos r]
    unfold seekSteps
    rw [e1]
    by_cases cur : H.top.cur ≠ 0
    · simp only [if_pos cur,if_pos r] at pu eu ⊢
      exact ⟨u,pl.trans pu,Traverse.SearchKeep.of_mem (mem.trans kp.mem),eu.1,fun _ => eu.2⟩
    · simp only [if_neg cur,if_pos r] at pu eu ⊢
      exact ⟨u,pl.trans pu,Traverse.SearchKeep.of_mem (mem.trans kp.mem),eu,fun h => absurd h (by decide)⟩
  have rt : TopSeek.root s = false := by
    cases e : TopSeek.root s
    · rfl
    · exact absurd (a.root.1 e) r
  have two : 2 ≤ H.active := by have := a.active.1; omega
  by_cases f : capacity l H.active ≤ H.top.recs.length
  · have ft : TopSeek.full s = true := (a.full two).2 f
    simp only [TopSeek.seekCost,LowerSeek.seekPC,rt,ft,Bool.false_eq_true,if_true,if_false]
      at pl next
    rw [full_site] at next
    have e1 : seekCase l H = .full := by rw [seekCase,if_neg r,if_pos f]
    unfold seekSteps
    rw [e1]
    refine ⟨_,pl.trans (full_plain next),Traverse.SearchKeep.of_mem kp.mem,⟨?_,rfl⟩,fun h => absurd h (by decide)⟩
    exact at1.real.congr rfl (keeps_pc _ _)
  have ft : TopSeek.full s = false := by
    cases e : TopSeek.full s
    · rfl
    · exact absurd ((a.full two).1 e) f
  by_cases tp : count l / 2 ≤ H.active
  · have tt : TopSeek.tip s = true := a.tip.2 tp
    simp only [TopSeek.seekCost,LowerSeek.seekPC,rt,ft,tt,Bool.false_eq_true,if_true,if_false]
      at pl next
    have e1 : seekCase l H = .tip := by rw [seekCase,if_neg r,if_neg f,if_pos tp]
    unfold seekSteps
    rw [e1]
    exact ⟨t,pl,Traverse.SearchKeep.of_mem kp.mem,⟨at1.real,next,at1.frame⟩,fun h => absurd h (by decide)⟩
  have tt : TopSeek.tip s = false := by
    cases e : TopSeek.tip s
    · rfl
    · exact absurd (a.tip.1 e) tp
  have inner : H.active < count l / 2 := by omega
  simp only [TopSeek.seekCost,LowerSeek.seekPC,rt,ft,tt,Bool.false_eq_true,if_false] at pl next
  obtain ⟨u,pu,mem,eu⟩ := join_regs_head at1 next inner
  have e1 : seekCase l H = if H.top.cur ≠ 0 then .row else .descend := by
    rw [seekCase,if_neg r,if_neg f,if_neg tp]
  unfold seekSteps
  rw [e1]
  by_cases cur : H.top.cur ≠ 0
  · simp only [if_pos cur,if_neg r] at pu eu ⊢
    exact ⟨u,pl.trans pu,Traverse.SearchKeep.of_mem (mem.trans kp.mem),eu.1,fun _ => eu.2⟩
  · simp only [if_neg cur,if_neg r] at pu eu ⊢
    exact ⟨u,pl.trans pu,Traverse.SearchKeep.of_mem (mem.trans kp.mem),eu,fun h => absurd h (by decide)⟩

theorem seek_rule_regs_head (at0 : AtSeek l I H s) :
    ∃ t, Plain l s t (seekSteps l H) ∧ HeadFrame s t ∧ SeekEnd l I H t (seekCase l H) ∧
      (seekCase l H = .row → RowRegs H t) := by
  obtain ⟨t,pl,mem,out⟩ := seek_rule_regs_frame at0
  exact ⟨t,pl,mem.1,out⟩

#print axioms seek_rule_regs_frame

theorem seek_rule_regs (at0 : AtSeek l I H s) :
    ∃ t, Plain l s t (seekSteps l H) ∧ SeekEnd l I H t (seekCase l H) ∧
      (seekCase l H = .row → RowRegs H t) := by
  obtain ⟨t,pl,_,out⟩ := seek_rule_regs_head at0
  exact ⟨t,pl,out⟩

#print axioms join_regs_head
#print axioms seek_rule_regs_head
#print axioms seek_rule_regs

end Alias29.U2752.LogHeap.Logical

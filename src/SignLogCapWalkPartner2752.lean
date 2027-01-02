import SignLogCapPairCompare2752

namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (loc)
open TopSeek
variable {l : Tree} {s t u : MachineState} {n : Nat}

private theorem paidChecked39 (l : Tree) : OwnerWalk.test (partnerBlocks l) 4 (loc l.seek 39) := by
  cases l <;> decide +kernel

theorem paidCompare (pc : s.pc = loc l.seek 39)
    (more : (s.getReg .x16).ult (s.getReg .x22) = true) (valid : Span (s.getReg .x16) 32) :
    ∃ t, Steps image s 4 4 t ∧
      t.pc = loc l.seek (if s.getReg .x21 != label s (s.getReg .x16) then 39 else 43) ∧
      Cursor s t ∧ t.getReg .x16 = s.getReg .x16 + 32 := by
  obtain ⟨t,run,next,out⟩ := (seekSite l).shared.compare pc more valid
  have check : OwnerWalk.test (partnerBlocks l) 4 s.pc := by rw [pc]; exact paidChecked39 l
  exact ⟨t,(OwnerWalk.transfer (partnerOld l) (partnerNew l) check run le_rfl).1,next,out⟩

theorem paidExhaust (pc : s.pc = loc l.seek 39) (stop : past s = true) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = loc l.seek 51 ∧ Cursor s t := by
  obtain ⟨t,run,out⟩ := (seekSite l).shared.exhaust pc stop
  have check : OwnerWalk.test (partnerBlocks l) 4 s.pc := by rw [pc]; exact paidChecked39 l
  exact ⟨t,(OwnerWalk.transfer (partnerOld l) (partnerNew l) check run (by decide)).1,out⟩

theorem paidAdvance (pc : s.pc = loc l.seek 51) (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = l.seek ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  obtain ⟨t,run,out⟩ := (seekSite l).shared.advance pc valid
  have check : OwnerWalk.test (partnerBlocks l) 4 s.pc := by rw [pc]; cases l <;> decide +kernel
  exact ⟨t,(OwnerWalk.transfer (partnerOld l) (partnerNew l) check run le_rfl).1,out⟩

theorem paidChoosePair (pc : s.pc = loc l.seek 43) (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = loc l.seek 90 ∧ Write s t (savedWord s) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then s.getReg .x16 - 32 else s.getReg .x20) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else s.getReg .x16 - 32) := by
  obtain ⟨t,run,out⟩ := (seekSite l).matched pc valid
  have check : OwnerWalk.test (partnerBlocks l) 5 s.pc := by rw [pc]; cases l <;> decide +kernel
  exact ⟨t,(OwnerWalk.transfer (partnerOld l) (partnerNew l) check run le_rfl).1,out⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (loc)
open TopSeek
variable {l : Tree} {s t u : MachineState} {n : Nat}

private theorem paidCursorWrite {w : Word} (a : Cursor s t) (b : Write t u w) :
    Write s u w := by
  have addr : stateAddr t = stateAddr s := congrArg (· + 24) a.frame
  refine ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h), b.frame.trans a.frame,
    addr ▸ b.stored, ?_⟩
  intro p h
  rw [b.keep _ (by rw [addr]; exact h), MachineState.getMem, a.mem]
  rfl

theorem paidSkip (pc : s.pc = loc l.seek 39) {n : Nat} (no : Skipped s n) :
    ∃ t, Steps image s (4*n) (4*n) t ∧ t.pc = loc l.seek 39 ∧ Cursor s t ∧
      t.getReg .x16 = slot s n := by
  induction n with
  | zero =>
    refine ⟨s, .refl _, pc, ⟨⟨.refl _ _, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [slot, Nat.mul_zero, BitVec.add_zero]
  | succ n ih =>
    obtain ⟨u, st, here, a, pos⟩ := ih (fun i hi => no i (by omega))
    obtain ⟨⟨more, valid⟩, diff⟩ := no n (by omega)
    obtain ⟨t, run, next, b, inc⟩ := paidCompare here (by rw [pos, a.limit]; exact more)
      (by rw [pos]; exact valid)
    have miss : u.getReg .x21 ≠ label u (u.getReg .x16) := by
      rw [pos, a.key, label, word, MachineState.getMem, a.mem]
      exact diff
    rw [if_pos (bne_iff_ne.mpr miss)] at next
    rw [Nat.mul_succ]
    refine ⟨t, Steps.trans st run, next, a.trans b, ?_⟩
    rw [inc, pos, slot, slot, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

theorem paidFound (pc : s.pc = loc l.seek 39)
    (valid : Span (s.getReg .x4) 64) {n : Nat} (no : Skipped s n)
    (present : Present s n) (eq : s.getReg .x21 = label s (slot s n)) :
    ∃ t, Steps image s (4*n+9) (4*n+9) t ∧ t.pc = loc l.seek 90 ∧
      Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s n + 32).truncate 32)) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then slot s n else s.getReg .x20) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s n) := by
  obtain ⟨u, run, here, a, pos⟩ := paidSkip pc no
  obtain ⟨v, test, next, b, inc⟩ := paidCompare here (by rw [pos, a.limit]; exact present.1)
    (by rw [pos]; exact present.2)
  have hit : u.getReg .x21 = label u (u.getReg .x16) := by
    rw [pos, a.key, label, word, MachineState.getMem, a.mem]
    exact eq
  rw [if_neg (by rw [hit]; simp)] at next
  have both := a.trans b
  obtain ⟨t, choose, destPC, write, left, right⟩ := paidChoosePair next (by rw [both.frame]; exact valid)
  rw [pos] at inc
  rw [both.side, both.draw, inc, BitVec.add_sub_cancel] at left right
  have stored := paidCursorWrite both write
  rw [savedWord, stateAddr, both.frame, inc, MachineState.getMem, both.mem] at stored
  exact ⟨t, Steps.trans run (Steps.trans test choose), destPC, stored, left, right⟩

theorem paidExhausted_range (pc : s.pc = loc l.seek 39)
    (valid : Span (s.getReg .x4) 64) {n : Nat} (no : Skipped s n)
    (endOfRow : (slot s n).ult (s.getReg .x22) = false) :
    ∃ t, Steps image s (4*n+5) (4*n+5) t ∧ t.pc = l.seek ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  obtain ⟨u, run, here, a, pos⟩ := paidSkip pc no
  obtain ⟨v, test, next, b⟩ := paidExhaust here (by rw [past, pos, a.limit, endOfRow]; rfl)
  have both := a.trans b
  obtain ⟨t, step, destPC, write, inc⟩ := paidAdvance next (by rw [both.frame]; exact valid)
  have stored := paidCursorWrite both write
  rw [incWord, stateAddr, both.frame, both.step, MachineState.getMem, both.mem] at stored
  rw [both.step] at inc
  exact ⟨t, Steps.trans run (Steps.trans test step), destPC, stored, inc⟩
end

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair

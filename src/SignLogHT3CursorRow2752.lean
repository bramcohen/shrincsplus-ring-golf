import SignLogHT3Saved2752
import SignLogHT3CursorStart2752
import SignLogHT3CursorBill2752

/-! See docs/reduction/SignLogHT3CursorRow2752.md. Adapted from HT3ResumeRow2752 and
HT3PendingScan2752. -/

namespace Alias29.U2752.HT3.PendingRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (AtTwo Counts)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

open CursorCost (credit Begins)
variable {s t u : MachineState} {im : Image} {b ra : Word}
variable {z : Counts} {n i : Nat}

theorem priced_row {old : Nat} (code : Matched.Blocks im b) (pc : s.pc = TopSeek.loc (loc b 141) 24)
    (v : AtTwo s ra z n) (a : Ready s) (r : Row s)
    (bill : Begins 0x92100 (step s) s old) :
    ∃ t k, Steps im s k k t ∧ k + credit 0x92100 (step t) (cur t) t ≤ 6015 + old ∧ SavedWords s t ∧ Change b ra z n (step s) t := by
  obtain ⟨u,x,here,e⟩ := TopSeek.range code.scan pc r.other.span r.draw.span
  have bound : TopSeek.rowCost s ≤ 14 := by unfold TopSeek.rowCost; split_ifs <;> decide
  have mode : TopSeek.batch s = true := by rw [TopSeek.batch,v.mode]; decide
  have f := v.move e.toKept e.frame
  have d := a.move e.toKept
  have ne : step u = step s := read_congr e.mem _
  have idx := e.step.trans (r.index.trans (congrArg w ne.symm))
  have lt : step u < 2984 := ne.symm ▸ r.bound
  rw [TopSeek.rowPC,mode,Bool.true_and] at here
  by_cases big : TopSeek.long s = true
  · rw [if_pos big] at here
    obtain ⟨t,y,pc',out,_⟩ := TopSeek.advance code.scan here
      (by rw [f.frame]; unfold TopSeek.Span; decide)
    have zero : cur t = 0 := by
      have val := congrArg (fun w => (extractWord32 w 1).toNat) out.stored
      rw [TopSeek.incWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
        TopSeek.stateAddr,f.frame] at val
      exact val
    have no : credit 0x92100 (step t) (cur t) t = 0 := by rw [zero]; rfl
    exact ⟨_,_,x.trans y,by rw [no]; (omega),
      (SavedWords.of_mem e.mem).trans (fun w hw => out.keep w (by
        have ok : ∀ q ∈ ([16,24,0x58200] : List Word), q ≠ TopSeek.stateAddr u := by
          intro q0 h0
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
          rw [TopSeek.stateAddr,f.frame]
          rcases h0 with rfl|rfl|rfl <;> decide
        exact ok w hw)),
      ne ▸ advanced f d idx lt pc' out⟩
  rw [if_neg big] at here
  obtain ⟨draw,stop⟩ := r.safe a mode (Bool.eq_false_iff.mpr big)
  obtain ⟨q,y,atScan,kp,fr,ix,_,ptr,dr,_,endEq⟩ := TopSeek.scan code.scan here
    (by rw [e.drawPtr]; exact ⟨draw.align,draw.hi⟩)
  have eq : step q = step s := read_congr (kp.mem.trans e.mem) _
  have span : TopHash.Span (q.getReg .x20) 16 := by
    rw [dr,e.drawPtr]
    have := draw.hi
    exact ⟨draw.lo,by omega,draw.align⟩
  have next := f.move kp fr
  have index := ix.trans (e.step.trans (r.index.trans (congrArg w eq.symm)))
  have short : step q < 2984 := eq.symm ▸ r.bound
  have pt : Address (q.getReg .x16).toNat := by rw [ptr,e.cursor]; exact r.ptr
  have fin : Address (q.getReg .x22).toNat := by rw [endEq,e.stop]; exact stop
  obtain ⟨t,k,st,result⟩ := CursorCost.scan code atScan (by rw [next.frame]; unfold TopSeek.Span; decide)
    (by unfold Address at pt; omega) (.inr ⟨fin.2.2,fin.2.1.trans pt.2.1.symm⟩)
  have stop' : (q.getReg .x22).toNat ≤ CursorCost.start 0x92100 (step q) q + 32*1492 := by
    rw [endEq,e.stop,eq,CursorCost.moved (kp.mem.trans e.mem),← bill.1]
    exact CursorCost.clip r.index r.bound r.side
  have price := result.bill (j := step t) (p := cur t)
    (by rw [TopSeek.stateAddr,next.frame]; rfl)
    (by rw [TopSeek.stateAddr,next.frame]; rfl)
    (by rw [TopSeek.stateAddr,next.frame]; rfl)
    (by intro m; rw [TopSeek.stateAddr,next.frame]; unfold CursorCost.addr; split <;> decide) stop'
  rw [ptr,e.cursor,eq,CursorCost.moved (kp.mem.trans e.mem),← bill.1] at price
  have budget := bill.2
  have ok : ∀ w ∈ ([16,24,0x58200] : List Word), w ≠ TopSeek.stateAddr q := by
    intro q0 h0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
    rw [TopSeek.stateAddr,next.frame]
    rcases h0 with rfl|rfl|rfl <;> decide
  have safe : SavedWords q t := by
    intro w hw
    cases result with
    | exhausted _ out _ => exact out.keep w (ok w hw)
    | found _ out _ _ _ _ => exact out.keep w (ok w hw)
  refine ⟨t,_,(x.trans y).trans st,by omega,(SavedWords.of_mem (kp.mem.trans e.mem)).trans safe,?_⟩
  rw [← eq]
  cases result with
  | exhausted here out _ => exact advanced next (d.move kp) index short here out
  | found here out left right _ fit =>
    exact matched next (d.move kp) short span pt fit here out left right

#print axioms priced_row
end Alias29.U2752.HT3.PendingRead

namespace Alias29.U2752.HT3.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
open PendingRead (Run)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1400000

open CursorCost (credit Begins)
variable {s t u : MachineState} {im : Image} {b ra : Word}
variable {l : Level} {n i : Nat}

theorem priced_row {old : Nat} (code : Matched.Blocks im b) (pc : s.pc = TopSeek.loc (loc b 141) 24)
    (v : Active l s ra n) (r : Row l s)
    (bill : Begins l.kid (step l s) s old) :
    ∃ t k, Steps im s k k t ∧ k + credit l.kid (step l t) (cur l t) t ≤ 6015 + old ∧ SavedWords s t ∧ Change b l ra n s t := by
  obtain ⟨u,x,here,e⟩ := TopSeek.range code.scan pc r.other.span r.draw.span
  have bound : TopSeek.rowCost s ≤ 14 := by unfold TopSeek.rowCost; split_ifs <;> decide
  have mode : TopSeek.batch s = true := by rw [TopSeek.batch,v.mode]; decide
  have f := v.move e.toKept e.frame
  have ne : step l u = step l s := read_congr e.mem _
  have idx := e.step.trans (r.index.trans (congrArg w ne.symm))
  have lt : step l u < 2984 := ne.symm ▸ r.bound
  rw [TopSeek.rowPC,mode,Bool.true_and] at here
  by_cases big : TopSeek.long s = true
  · rw [if_pos big] at here
    obtain ⟨t,y,pc',out,_⟩ := TopSeek.advance code.scan here f.span
    have zero : cur l t = 0 := by
      have val := congrArg (fun w => (extractWord32 w 1).toNat) out.stored
      rw [TopSeek.incWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
        TopSeek.stateAddr,f.frame] at val
      cases l <;> exact val
    have no : credit l.kid (step l t) (cur l t) t = 0 := by rw [zero]; rfl
    exact ⟨_,_,x.trans y,by rw [no]; (omega),
      (SavedWords.of_mem e.mem).trans (fun w hw => out.keep w (by
        have ok : ∀ q ∈ ([16,24,0x58200] : List Word), q ≠ TopSeek.stateAddr u := by
          intro q0 h0
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
          rw [TopSeek.stateAddr,f.frame]
          rcases h0 with rfl|rfl|rfl <;> cases l <;> decide
        exact ok w hw)),
      (advanced f idx lt pc' out).pre e.toKept e.frame⟩
  rw [if_neg big] at here
  obtain ⟨draw,stop⟩ := r.safe v.data.toArrays mode (Bool.eq_false_iff.mpr big)
  obtain ⟨q,y,atScan,kp,fr,ix,_,ptr,dr,_,endEq⟩ := TopSeek.scan code.scan here
    (by rw [e.drawPtr]; exact ⟨draw.align,draw.hi⟩)
  have eq : step l q = step l s := read_congr (kp.mem.trans e.mem) _
  have span : TopHash.Span (q.getReg .x20) 16 := by
    rw [dr,e.drawPtr]
    have := draw.hi
    exact ⟨draw.lo,by omega,draw.align⟩
  have next := f.move kp fr
  have index := ix.trans (e.step.trans (r.index.trans (congrArg w eq.symm)))
  have short : step l q < 2984 := eq.symm ▸ r.bound
  have pt : Address (q.getReg .x16).toNat := by rw [ptr,e.cursor]; exact r.ptr
  have fin : Edge (q.getReg .x22).toNat := by rw [endEq,e.stop]; exact stop
  obtain ⟨t,k,st,result⟩ := CursorCost.scan code atScan next.span
    (by unfold Address at pt; omega) (.inl fin.2.2)
  have stop' : (q.getReg .x22).toNat ≤ CursorCost.start l.kid (step l q) q + 32*1492 := by
    rw [endEq,e.stop,eq,CursorCost.moved (kp.mem.trans e.mem),← bill.1]
    exact CursorCost.clip r.index r.bound r.side
  have price := result.bill (j := step l t) (p := cur l t)
    (by rw [TopSeek.stateAddr,next.frame]; cases l <;> rfl)
    (by rw [TopSeek.stateAddr,next.frame]; cases l <;> rfl)
    (by rw [TopSeek.stateAddr,next.frame]; cases l <;> rfl)
    (by intro m; rw [TopSeek.stateAddr,next.frame]; unfold CursorCost.addr; split <;> cases l <;> decide) stop'
  rw [ptr,e.cursor,eq,CursorCost.moved (kp.mem.trans e.mem),← bill.1] at price
  have budget := bill.2
  have ok : ∀ w ∈ ([16,24,0x58200] : List Word), w ≠ TopSeek.stateAddr q := by
    intro q0 h0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
    rw [TopSeek.stateAddr,next.frame]
    rcases h0 with rfl|rfl|rfl <;> cases l <;> decide
  have safe : SavedWords q t := by
    intro w hw
    cases result with
    | exhausted _ out _ => exact out.keep w (ok w hw)
    | found _ out _ _ _ _ => exact out.keep w (ok w hw)
  refine ⟨t,_,(x.trans y).trans st,by omega,(SavedWords.of_mem (kp.mem.trans e.mem)).trans safe,?_⟩
  refine Change.pre (s := s) (t := q) ?_ (e.toKept.trans kp) (fr.trans e.frame)
  cases result with
  | exhausted here out _ => exact advanced next index short here out
  | found here out left right _ fit => exact matched next short span pt fit here out left right

#print axioms priced_row
end Alias29.U2752.HT3.Resume

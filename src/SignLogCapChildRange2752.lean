import SignLogCapChildDispatch2752
import SignLogCapPairCompare2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.PathWindow.OwnerPair (seekSite)
open TopSeek (loc Span ownerCode current limit)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Tree} {s : MachineState}

def rangeBlocks (l : Tree) : SignerLog.Scan.Walk.Blocks :=
  [(loc l.seek 24,(ownerCode.drop 24).take 9)]

structure ToPartners (s t : MachineState) : Prop where
  mem : t.mem = s.mem
  regs : RegsPreserved (.x1 :: TopSeek.scratch) s t
  frame : t.getReg .x4 = s.getReg .x4
  step : t.getReg .x13 = s.getReg .x13
  side : t.getReg .x14 = s.getReg .x14
  cursor : t.getReg .x16 = s.getReg .x16
  draw : t.getReg .x20 = current s
  tag : t.getReg .x21 = TopSeek.label s (current s)
  stop : t.getReg .x22 = limit s

theorem toPartners (h : Hash) (pc : s.pc = loc l.seek 24)
    (mode : s.getReg .x7 = 0) (deep : s.getReg .x4 ≠ s.getReg .x6)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) (valid : Span (current s) 32) :
    ∃ t, Prefix image h ownerStop s t 13 ∧ t.pc = loc l.seek 39 ∧ ToPartners s t := by
  obtain ⟨v,run,next,out⟩ := (seekSite l).shared.range pc p d
  have stop := out.stop
  simp only [TopSeek.rowCost,TopSeek.rowPC,TopSeek.batch,TopSeek.clipped,mode,bne_self_eq_false,
    Bool.false_and,Bool.false_eq_true,if_false] at run next stop
  have old : SignerLog.Scan.Walk.Placed Signer.image (rangeBlocks l) := by
    cases l <;> refine ⟨?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have new : SignerLog.Scan.Walk.Placed image (rangeBlocks l) := by
    cases l <;> refine ⟨?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have check : SignerLog.Scan.OwnerWalk.test (rangeBlocks l) 9 s.pc := by
    rw [pc]; cases l <;> decide +kernel
  have path := ((SignerLog.Scan.OwnerWalk.transfer old new check run le_rfl).2.sound h).1
  obtain ⟨t,last,pos,mem,regs,tag⟩ := partnerDispatch h next (by rw [out.drawPtr]; exact valid)
    (by rw [out.frame,out.regs .x6 (by decide)]; exact deep)
  refine ⟨t,path.trans last,pos,mem.trans out.mem,?_,(regs _ (by decide)).trans out.frame,
    (regs _ (by decide)).trans out.step,(regs _ (by decide)).trans out.side,
    (regs _ (by decide)).trans out.cursor,(regs _ (by decide)).trans out.drawPtr,?_,
    (regs _ (by decide)).trans stop⟩
  · exact out.regs.trans regs (by decide) (by decide)
  · rw [tag,out.drawPtr,TopSeek.label,TopSeek.word,MachineState.getMem,out.mem]
    rfl

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

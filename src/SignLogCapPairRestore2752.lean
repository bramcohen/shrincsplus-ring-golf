import SignLogCapPairScan2752
import SignLogMatchedWalk2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
open LogHeads (Agree)
variable {l : Tree} {s t u : MachineState} {n m : Nat} {h : Hash}

open Matched (restore restore_agree outcome_agree)

theorem scanned_restore {v v' t : MachineState} (A : Agree v v')
    (d : OwnerMatched.Scanned (l.seek) 90 v' t n) :
    OwnerMatched.Scanned (l.seek) 90 v (restore v t) n := by
  have e4 := A.regs .x4 (by decide) (by decide)
  have e7 := A.regs .x7 (by decide) (by decide)
  have e8 := A.regs .x8 (by decide) (by decide)
  have g (r : Reg) (h1 : r ≠ .x1) (h9 : r ≠ .x9) : (restore v t).getReg r = t.getReg r :=
    ((restore_agree v t).regs r h1 h9).symm
  obtain ⟨y,out,flag,mem⟩ := d.scan
  refine ⟨?_,?_,?_,?_,?_,⟨y,outcome_agree A out,?_,?_⟩⟩
  · rw [show (restore v t).pc = t.pc from rfl,d.pc,e7]
  · intro r hr
    by_cases h1 : r = .x1
    · subst r; unfold restore
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide),MachineState.getReg_setReg_eq (by decide)]
    by_cases h9 : r = .x9
    · subst r; unfold restore
      rw [MachineState.getReg_setReg_eq (by decide)]
    rw [g r h1 h9,d.regs r hr,A.regs r h1 h9]
  · rw [g _ (by decide) (by decide),d.cursor,e7,e8]
  · rw [show (restore v t).getMem = t.getMem from rfl,← e4,d.start,A.getMem]
  · rw [show (restore v t).getMem = t.getMem from rfl,← e4,d.newEnd,e8]
  · rw [g _ (by decide) (by decide),flag]
  · intro z hz
    exact mem z (by rw [e4]; exact hz)

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair

import SignLogCapIssueKey2752
import SignLogIndexedBootRecord2752
import SignLogCapBootSpan2752
import Top2752Narrow
import Top2752Retained

/-! Recover exactly the scan state for the tree in the boot frame.
See SignLogCapIssue2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.LogCap
open SignerLog.Scan (logInv_nil)
open SignerLog.Scan.TargetStages (startup)
open Signer.TopTokens (mark)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

theorem ready_of_frame {sk : SecretKey} {m : Message} {h : Hash}
    {p : Node × Node} {tree : MachineState}
    (pair : evalWithAnswerFn h (Top.root Top.scanFull sk) = some p)
    (d : BootFrame (tailEntry sk m) tree h p (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ CYCLE_LIMIT)
    (span : BootSpan (tailEntry sk m) (evalWithAnswerFn h (bothRun sk m)).1)
    : Ready (tailEntry sk m) tree h (mark p) 0 0 (atScan (tailEntry sk m) h) := by
  have state := startup_eq_first d.pc room d.state d.counter d.paid
  rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at state
  change atScan (tailEntry sk m) h = _ at state
  obtain ⟨l,r⟩ := Top.root_small h sk pair
  rw [state]
  exact boot_ready d.state d.counter d.paid ⟨d.bitmap,logInv_nil d.log⟩
    ⟨d.saved,d.table,d.tokens.tokens,d.path,d.high,d.seed,d.counts,
      ⟨p,rfl,d.tokens,Top.quotient_lt l,Top.quotient_lt r⟩,span.pads⟩

theorem atPair_of_frame {sk : SecretKey} {m : Message} {h : Hash}
    {p : Node × Node} {tree : MachineState}
    (pair : evalWithAnswerFn h (Top.root Top.scanFull sk) = some p)
    (d : BootFrame (tailEntry sk m) tree h p (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ 4416150000)
    (span : BootSpan (tailEntry sk m) (evalWithAnswerFn h (bothRun sk m)).1)
    (visit : Visits (tailEntry sk m) h m (packetKey h p)
      (fun t a => t = tree ∧ a = mark p)) :
    AtPair (tailEntry sk m) h m p := by
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  exact ⟨tree,ready_of_frame pair d limit span,visit⟩

#print axioms ready_of_frame
#print axioms atPair_of_frame
end Alias29.U2752.SignerLog.CapIssue

import SignCallFloor2752
import SignLogIndexedBootPaths2752

/-! Shared top outcomes suffice for F. See SignLogCapFloor2752.md. -/
namespace Alias29.U2752.SignFloor
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.LogCap
open Alias29.U2752.Signer.Scan
open SignerLog.Scan (logInv_nil)
open Signer.TopTokens (mark)
open SignerLog.Scan.TargetStages (startup)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

theorem bootOfTop
    (found : ∀ (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node),
      evalWithAnswerFn h (Top.root Top.scanFull sk) = some p →
      ∃ tree, LogCap.BootProof.Returned sk m h p tree)
    (noneFound : ∀ (sk : SecretKey) (m : Message) (h : Hash),
      evalWithAnswerFn h (Top.root Top.scanFull sk) = none →
      ∃ t, SignerLog.CapIssue.Arrived (LogCap.tailEntry sk m) h t ∧
        t.pc = 0x1010 ∧ t.getReg .x10 = 0) :
    BootGoal := by
  intro sk m h
  cases pair : evalWithAnswerFn h (Top.root Top.scanFull sk) with
  | none => exact .inl (noneFound sk m h pair)
  | some p =>
    obtain ⟨tree,ret⟩ := found sk m h p pair
    obtain ⟨d,room,_,span⟩ := ret.boot
    have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
    obtain ⟨same,_⟩ := boot_before_scan d.pc (by omega)
    have frame : BootFrame (tailEntry sk m) tree h p (bootRun sk m h).1 := by rw [same]; exact d
    obtain ⟨l,r⟩ := Top.root_small h sk pair
    have pads : PadZero (bootRun sk m h).1 := by rw [same]; exact span.pads
    have inv : Carry (tailEntry sk m) tree h (mark p) (bootRun sk m h).1 :=
      ⟨frame.saved,frame.table,frame.tokens.tokens,frame.path,frame.high,frame.seed,frame.counts,
        ⟨p,⟨rfl,frame.identity⟩,frame.tokens,Top.quotient_lt l,Top.quotient_lt r⟩,pads⟩
    have first := (boot_front d.pc limit frame.state frame.counter frame.paid
      ⟨frame.bitmap,logInv_nil frame.log⟩ inv).1
    rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at first
    exact .inr ⟨tree,mark p,trivial,first⟩

#print axioms bootOfTop
end Alias29.U2752.SignFloor

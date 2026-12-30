import SignRouteTipSlot
import SignLogCode2752
import VerificationFixedHash

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {i n m : Nat} {s t u : MachineState}

open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC)

theorem prefix_at (l : Layer) :
    CodeAt SignerLog.image (loc (seekPC l) (matched l)) ((code (matched l)).take 42) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem exit_at (l : Layer) :
    CodeAt SignerLog.image (loc (seekPC l) (matched l+54))
      (((code (matched l)).drop 54).take 3) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem twins (l : Layer) :
    TopTwins.ScanAt SignerLog.image (loc (seekPC l) (matched l+43)) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

#print axioms prefix_at
#print axioms exit_at
#print axioms twins
end Alias29.U2752.OwnerMatched.Meter

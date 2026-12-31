import SignLogCapLowerPlaced2752
import SignLogHeadCalls2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched codeBase)
open LowerFrames (seekPC)
open LogHeads (appendPC)
open TopHash (Space stored)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

def writes := (TopHash.code.drop 59).take 17

def pendingResult : Result :=
  (symRun {noAlias := true} writes 4096 17).get (by rfl)

theorem writes_run : symRun {noAlias := true} writes 4096 17 = some pendingResult := by rfl

def pending (l : Layer) (s : MachineState) :=
  pendingResult.st.toState s (appendPC l)

variable {l : Layer} {s : MachineState}

theorem write (pc : s.pc = codeBase l + 236) (space : Space s) :
    Steps SignerLog.image s 17 32 (pending l s) := by
  have blk : CodeAt SignerLog.image (codeBase l + 236) writes := by
    have sub := CodeAt.sub (prefix_at l) 25 17 (by rw [List.length_take,code_length]; decide)
    rw [← at_entry,BitVec.add_assoc] at sub
    exact sub
  have valid : pendingResult.obligs s := space.valid.2.2.2.2.2
  have run := symRun_reloc writes_run rfl blk s pc valid
  rw [bv_reloc_off (codeBase l) 236 (E.eval s pendingResult.pc) 304 (by rw [show pendingResult.pc = E.c 4164 from rfl,E.eval]; decide)] at run
  rw [show codeBase l + 304 = appendPC l by cases l <;> rfl] at run
  exact run

#print axioms write
end Alias29.U2752.OwnerMatched.Meter

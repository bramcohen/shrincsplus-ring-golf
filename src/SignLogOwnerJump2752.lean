import SignLogOwnerFront2752
import SignLogPackPrefix2752

/-! Statement and proofs; built by the lead before landing.

The normalized owner's first jump, split out of SignLogOwnerRing2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem owner_jump (s : MachineState) (h : Hash) (pc : s.pc = 0x20ac) :
    Prefix image h ownerStop s (s.setPC 0x69cc) 1 := by
  have code : CodeAt image 0x20ac [0x1210406f] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have op : fetch image s = some (.base (.JAL .x0 0x4920)) :=
    (CodeAt.fetch code s pc).trans rfl
  apply Prefix.ordinary (by unfold ownerStop; rw [pc]; decide) op
  change some (s.setPC (s.pc + signExtend21 0x4920)) = _
  rw [pc]
  rfl

#print axioms owner_jump
end Alias29.U2752.SignerLog.Scan.TargetStages

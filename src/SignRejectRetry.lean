import SignReject
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
def retryCode : List (BitVec 32) := [0x00813303, 0x01a00393, 0xf0737ae3, 0xd71ff06f]
def resumeCode : List (BitVec 32) :=
 [0x01013403, 0x01813483, 0x00013c83, 0x02000d37, 0x00ff61b7, 0x00001237,
  0x49120213, 0x01d00d93, 0x00668fb7, 0x000012b7, 0x00300313, 0x0062b023,
  0x03003303, 0x0062bc23, 0x03803303, 0x0262b023, 0x04003303, 0x0262b423,
  0x04803303, 0x0262b823, 0x0202bc23]
shrincs_block slots := symRun {} retryCode 0x1450 2
shrincs_block resume := symRun {} resumeCode 0x11cc 21
variable {s entry : MachineState} {j n k : Nat} {h : Hash}
 {mark : Mark} {inv : Invariant} {st : St}
end Alias29.U2752.Signer.Scan

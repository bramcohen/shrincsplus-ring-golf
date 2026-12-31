import SignGatePaid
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
set_option maxHeartbeats 800000
attribute [local irreducible] SaltWire.index
def restoreCode : List (BitVec 32) :=
 [0x00a49e37, 0x800e0e13, 0x0d4ceeb7, 0x200e8e93, 0x0ae9cf37, 0x1340006f]
variable {s t entry : MachineState} {i n k : Nat} {h : Hash}
 {mark : Mark} {inv : Invariant} {st : St}
shrincs_block restore := symRun {} restoreCode 0x1220 6
end Alias29.U2752.Signer.Scan

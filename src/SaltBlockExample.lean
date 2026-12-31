import SaltBlockSteps
import Alias29RvTactic
import InputLayout2752
namespace Alias29.Contest.SaltWire.Machine.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
def seedCode : List (BitVec 32) :=
 [0x00001537, 0x04000593, 0x04050613, 0x00200293, 0x00553023,
  0x00003283, 0x00553423, 0x00803283, 0x00553823,
  0x03003283, 0x00553c23, 0x03803283, 0x02553023,
  0x04003283, 0x02553423, 0x04803283, 0x02553823,
  0x02053c23, 0x00000293, 0x00000073]
def setupCode : List (BitVec 32) :=
 [0x00001537, 0x04053403, 0x04853483, 0x02449493,
  0x0244d493, 0x00300293, 0x00553023, 0x00000913]
def scanCode : List (BitVec 32) :=
 [0x00001537, 0x04000593, 0x04050613, 0x012402b3, 0x00553423, 0x0082b2b3,
  0x005482b3, 0x02429293, 0x0242d293, 0x00553823, 0x00000293, 0x00000073]
shrincs_block seedBlock := symRun {} seedCode 0x1000 20
shrincs_block setupBlock := symRun {} setupCode 0x1050 8
shrincs_block scanBlock := symRun {} scanCode 0x1070 12
variable {im : Image} {entry s : MachineState} {h : Hash} {i : Nat}
end Alias29.Contest.SaltWire.Machine.Example

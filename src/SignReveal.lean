import SignGateTarget
import Alias29CheckBridge
import SignHistoryBitmapUpdate
import Alias29Load
import SignRejectRetry
namespace Alias29.U2752.Signer.Scan.Reveal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14500
set_option maxHeartbeats 1500000
def setup1Code : List (BitVec 32) :=
 [0x000421b7, 0x00070237, 0x67820213, 0x008102b7, 0x01600313, 0x01800393]
def loop1Code : List (BitVec 32) :=
 [0x02a00413, 0x0001b483, 0x40940433, 0x02740433, 0x00540433, 0x00043483,
  0x00923023, 0x00843483, 0x00923423, 0x01043483, 0x00923823, 0x00818193,
  0x01820213, 0x40828293, 0xfff30313, 0xfc0312e3]
def setup2Code : List (BitVec 32) :=
 [0x000421b7, 0x00071237, 0x88820213, 0x008202b7, 0x01500313, 0x01800393]
def loop2Code : List (BitVec 32) :=
 [0x03500413, 0x0001b483, 0x40940433, 0x02740433, 0x00540433, 0x00043483,
  0x00923023, 0x00843483, 0x00923423, 0x01043483, 0x00923823, 0x00818193,
  0x01820213, 0x51028293, 0xfff30313, 0xfc0312e3]
shrincs_block setup1 := symRun {} setup1Code 0x2054#64 6
shrincs_block loop1 := symRun { noAlias := true } loop1Code 0x206c#64 16
shrincs_block setup2 := symRun {} setup2Code 0x1f0c#64 6
shrincs_block loop2 := symRun { noAlias := true } loop2Code 0x1f24#64 16
variable {s t u entry : MachineState} {i n lo mid hi : Nat}
inductive Lower
 | one
 | two
namespace Lower
variable {l : Lower}
end Lower
end Alias29.U2752.Signer.Scan.Reveal

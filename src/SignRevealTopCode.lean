import SignReveal
namespace Alias29.U2752.Signer.Scan.Reveal.Top
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14500
set_option maxHeartbeats 1500000
def setupCode : List (BitVec 32) :=
 [0x000421b7, 0x00071237, 0xa8020213, 0x008302b7, 0x01600313, 0x83013383,
  0x3b100413, 0x028383b3, 0x00439413, 0x008282b3, 0x00e405b7, 0x00239393, 0x007585b3]
def indexCode : List (BitVec 32) :=
 [0x02a00413, 0xfea30493, 0x0014b493, 0x40940433, 0x00140613, 0x0001b483,
  0x40940433, 0x00241493, 0x00b484b3]
def copyCode : List (BitVec 32) :=
 [0x00923823, 0x00441413, 0x00540433, 0x00043483, 0x00923023, 0x00843483,
  0x00923423, 0x00818193, 0x01820213, 0x00461413, 0x008282b3, 0x00261413,
  0x008585b3, 0xfff30313, 0xfa0310e3]
shrincs_block setup := symRun {} setupCode 0x1d68#64 13
shrincs_block index := symRun {} indexCode 0x1d9c#64 9
shrincs_block copy := symRun { noAlias := true } copyCode 0x1dc4#64 15
variable {entry s t : MachineState} {i leaf : Nat}
end Alias29.U2752.Signer.Scan.Reveal.Top

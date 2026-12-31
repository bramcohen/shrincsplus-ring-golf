import SignGateCode
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire Alias29.Contest.SaltWire.Machine
open Alias29.Contest.SaltWire.Machine.Example (scanCode)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
shrincs_block prepare := symRun {} scanCode 0x123c 12
def Outside (p : Word) :=
 p ≠ 4104 ∧ p ≠ 4112 ∧ (p.toNat < 4160 ∨ 4192 ≤ p.toNat)
variable {s t entry : MachineState} {i : Nat} {h : Hash}
#print axioms prepare
end Alias29.U2752.Signer.Scan

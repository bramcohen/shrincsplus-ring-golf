import SignImage2752
import SaltBlockExample
import Alias29DigestGateDispatch

/-! Section 3.3. Instructions of the deployed scan from x25 at 0x1238
through the rejection ECALL. Check the literals against Signer.image. -/

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire.Machine.Example (scanCode)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

def targetCode : List (BitVec 32) :=
  [0x03b7f6b3, 0x03c686b3, 0x0243f733, 0x00271713, 0x00370733, 0x00076703,
   0x00e686b3, 0x01235713, 0x07f77793, 0x00f686b3, 0x00775713, 0x00f77713,
   0x000017b7, 0x38078793, 0x02f70733, 0x00e686b3, 0x41d68733, 0x01f73733,
   0x01e6b7b3, 0x00f76733, 0x00371713, 0x00270733, 0xab073c03]

def exitCode : List (BitVec 32) :=
  [0x0180006f, 0x001c8c93, 0xedace8e3, 0x00100293, 0x00100513, 0x00000073]

private def body :=
  0x000c8913 :: (scanCode ++ DigestGate.block ++ targetCode ++ DigestGate.test ++ exitCode)

private theorem body_at : CodeAt image 0x1238 body := by
  exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem copy_at : CodeAt image 0x1238 [0x000c8913] :=
  CodeAt.sub body_at 0 1 (by decide)

theorem salt_at : CodeAt image 0x123c scanCode :=
  CodeAt.sub body_at 1 12 (by decide)

theorem gate_at : CodeAt image 0x126c DigestGate.block :=
  CodeAt.sub body_at 13 36 (by decide)

theorem target_at : CodeAt image 0x12fc targetCode :=
  CodeAt.sub body_at 49 23 (by decide)

theorem test_at : CodeAt image 0x1358 DigestGate.test :=
  CodeAt.sub body_at 72 2 (by decide)

theorem exit_at : CodeAt image 0x1360 exitCode :=
  CodeAt.sub body_at 74 6 (by decide)

#print axioms copy_at
#print axioms salt_at
#print axioms gate_at
#print axioms target_at
#print axioms test_at
#print axioms exit_at
end Alias29.U2752.Signer.Scan

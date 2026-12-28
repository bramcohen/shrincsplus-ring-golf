import TopTwins
import TopHashStore

/-! Statement and proofs; built by the lead before landing.

After the twin scan loop exits, the slot of the table is the saved slot plus 32, as a natural number. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {t v : MachineState} {n : Nat} {base : Word}

theorem Exit.slot_toNat (out : Exit t v n base) :
    (TopHash.slot v).toNat = (t.getReg .x8).toNat + 32 := by
  have e := out.regs .x4 (by decide)
  unfold TopHash.slot
  rw [e,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
  exact out.newEnd

#print axioms Exit.slot_toNat
end Alias29.U2752.TopTwins

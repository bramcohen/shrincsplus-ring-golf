import SignLogHT3WalkBudget2752
import SignLogHT3WalkEntry2752
import SignLogHT3WalkOut2752
import SignLogMatchedBlocks
import SignLogTopCallCode

/-! See docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Frame-5 handoff and the closing budget".

The walk from the launch entry `First sk h r`, in the signer-log image, in fixed numbers.

* `First.outsAt` : the installer's output words and footprint, in the walk's `Outs` form.
* `First.walk` : from `First sk h r`, a `FixedSegment` of the signer-log image to
  `WalkEnd 0x5a3c r Frames.modulus 0x1010` within 99,730 blocks and 975,912,094 ordinary cycles.
-/
namespace Alias29.U2752.HT3.Launch.First
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog.HT3Walk
set_option autoImplicit false

variable {sk : SecretKey} {h : Hash} {r : MachineState}

theorem outsAt (a : First sk h r) : Outs r where
  out j lo hi := by rw [frame_nat (by omega)]; exact (a.outs lo hi).1
  used j lo hi := by rw [frame_nat (by omega)]; exact (a.outs lo hi).2.1
  stop j lo hi := by rw [frame_nat (by omega)]; exact (a.outs lo hi).2.2
  apart _ _ lo lt hi := a.listApart lo lt hi
  top _ lo hi := a.listTop lo hi

theorem walk (a : First sk h r) :
    FixedSegment SignerLog.image h (WalkEnd 0x5a3c r Frames.modulus 0x1010) r 99730 975912094 := by
  obtain ⟨pc, x4, x6, x7, ports, _, _⟩ := a.registers
  obtain ⟨x28, x3, link⟩ := a.control
  exact walk_from SignerLog.top_seek_code SignerLog.top_hash_code SignerLog.top_twins_code
    SignerLog.top_batch_code SignerLog.matched_blocks (by decide) SignerLog.top_call_code
    (by decide) (by decide) h a.shape (fun _ => rfl) (fun _ => rfl) a.heap pc x4 x6 x7 ports
    x28 x3 link a.saved a.outsAt (fun _ lo hi => a.listLow lo hi)

#print axioms outsAt
#print axioms walk
end Alias29.U2752.HT3.Launch.First

import SignLogHT3SlotResume2752
import SignLogMatchedBlocks
import SignLogTopCallCode

/-! See docs/reduction/SignLogHT3SlotSigner2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open HT3
open SignerLog (image matched_blocks top_call_code)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def ordinary (z : FrameFive.Sizes) :=
  2946792027 + FixedBatch.Slot.fill 7183 z.k + FixedBatch.Slot.fill 7183 z.r

def Returned (s t : MachineState) :=
  t.pc = 0x1010 ∧ FixedBatch.Slot.Hit 0x1010 t ∧ SavedWords s t

variable {s : MachineState} {z : FrameFive.Sizes}

theorem allowance (z : FrameFive.Sizes) :
    Resume.blocks z ≤ 33208 ∧
    Resume.fivePrice z.k z.r z.old4 + 17 * Resume.blocks z ≤ ordinary z ∧
    ordinary z ≤ 3308642835 := by
  have two := FixedBatch.Slot.fill_total 7183 z.k
  have three := FixedBatch.Slot.fill_total 7183 z.r
  have four := FixedBatch.Slot.fill_le (cap := 1492) (by decide) z.old4
  unfold ordinary Resume.blocks Resume.fivePrice Resume.pendingPrice Resume.fourPrice
    Resume.threePrice Resume.twoPrice FixedBatch.Slot.drain
  simp only [Resume.Level.cap]
  omega

theorem priced (pc : s.pc = 0x5cb8)
    (p : Grandchild.Installed s 0x1010) (hdr : FrameFive.Header s)
    (v : FrameFive.Input s z) (a : Resume.Ready .four s) (d : Resume.Ready .three s) :
    FixedBatch.Slot.Run image s 0x1010 (Resume.fivePrice z.k z.r z.old4) (Resume.blocks z) :=
  Resume.slot_reach matched_blocks top_call_code pc p hdr v a d

theorem segment (pc : s.pc = 0x5cb8)
    (p : Grandchild.Installed s 0x1010) (hdr : FrameFive.Header s)
    (v : FrameFive.Input s z) (a : Resume.Ready .four s) (d : Resume.Ready .three s)
    (h : Hash) : FixedSegment image h (Returned s) s (Resume.blocks z) (ordinary z) := by
  obtain ⟨t,x,c,r,hit,saved,le,path⟩ := priced pc p hdr v a d h
  have post : Returned s t := ⟨r.pc,hit,saved⟩
  have hi := r.blocks
  have price := (allowance z).2.1
  exact (path.bind (b' := 0) (o' := 0) (fun _ eq => .next (eq ▸ post))).weaken hi (by omega)

#print axioms allowance
#print axioms priced
#print axioms segment
end Alias29.U2752.SignerLog.HT3Return

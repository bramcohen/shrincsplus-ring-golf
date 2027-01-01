import SignLogCapMeterWalk2752
import SignLogCapMeterTransfer2752
import SignLogHT3SliceCode2752
import SignLogMatchedBlocks
import SignLogTopCallCode

/-! See docs/reduction/LogCapMeter2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Top.Mem.SignerHeap (Start walk_metered walk_cycles)
open SignerLog (image matched_blocks top_call_code code_length)
open SignerLog.Scan.PathWindow (slice_fetch)
open SignerLog.HT3Return (window suffix suffix_at window_code segment_of_stopped)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem walk_price {L z : MachineState} {T : Top.Mem.Leaves}
    (h : Hash) (start : Start 0x5808 L T z) :
    FixedSegment image h (fun u => u.pc = 0x1010) z 176650 6660718945 := by
  have code : CodeAt image 0x5808 (suffix image 0x5808) :=
    suffix_at (by decide) (by decide) (by rw [code_length]; decide)
  let topWindow := window image 0x5808
  have call : TopCall.Code topWindow 0x5808 :=
    ⟨window_code (by decide) top_call_code.enter,window_code (by decide) top_call_code.exit⟩
  have site : HT3.Matched.Blocks topWindow 0x5808 := by
    refine ⟨window_code ?_ matched_blocks.hash,window_code ?_ matched_blocks.twins,
      window_code ?_ matched_blocks.scan,window_code ?_ matched_blocks.batch.batch,?_⟩
    · decide
    · decide
    · decide
    · decide
    · unfold TopCombine.Code
      exact window_code (by decide) matched_blocks.batch.combine
  have run := walk_metered site call start
  refine segment_of_stopped h (im := topWindow)
    (fun _ _ op => (slice_fetch code op).1) run ?_
  rintro t a c ⟨out,bill⟩ le
  refine ⟨out.pc,?_,bill.1,walk_cycles bill le⟩
  cases e : fetch topWindow t with
  | none => rfl
  | some i =>
    have lo := (slice_fetch code e).2.1
    rw [out.pc] at lo
    exact absurd lo (by decide)

#print axioms walk_price
end Alias29.U2752.LogCap.BootProof

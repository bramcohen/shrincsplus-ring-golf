import SignLogA5ReachBlocks2752

/-! The installed single-sided search starts with empty cursors and known balances. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Attached.Route (height)
open Stores.Owner (Height)
open Stores.Owner.Heap (beginAt)
open Stores.Owner.LogRows (alike caps)
open SignerLog.Scan.TargetStages.Retry.A5 (Vacant vacant)
open SignerLog.Scan.TargetStages.Retry.A5.Cache (Slot)
open SignerLog.Scan.TargetStages.Retry.A5.Live.Reserve
open OwnerPass (slots)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {p : Place} {R A : MachineState}

theorem FirstSeek.emptyHeap (a : FirstSeek p R A) : Vacant (height p) A := by
  obtain ⟨_,ready,_⟩ := a.start.installed
  exact vacant a.start (fun _ lo hi => (alike ready ready lo hi).zero)

theorem FirstSeek.balances (a : FirstSeek p R A) :
    heapBlocks (height p) A (fun _ => 0) ≤ 788936 ∧
    rank (beginAt A) (fun _ => 0) (∅ : Finset (Slot (height p))) A 1 +
      40 * slots A + 31359940 ≤ 461930429 := by
  refine ⟨initialBlocks a.start,?_⟩
  rw [a.fresh.amount.1]
  have := initialRank a.start a.emptyHeap (beginAt A)
  omega

theorem blockTotals :
    scheduledBlocks Height.four.count (caps .four) 1 = 592776 ∧
    scheduledBlocks Height.five.count (caps .five) 1 = 542472 ∧
    scheduledBlocks Height.six.count (caps .six) 1 = 788936 := by decide

#print axioms FirstSeek.emptyHeap
#print axioms FirstSeek.balances
#print axioms blockTotals
end Alias29.U2752.LogCap

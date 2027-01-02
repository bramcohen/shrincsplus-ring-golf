import SignLogHeapInitialPrice2752
import SignLogLowerReturnRoom2752

/-! Bound the initial search allowance from the existing capacity
schedule. Group the two triangular bills by their common parent. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem searchPrice (l : Layer) (H : Heap) : potential l H ≤ startPrice l := by
  have core := searchPriceCore l H
  have root := allowD_le l H
  have equal : capacity l 2 = capacity l 3 := Schedule.twin_cap l 1
  rw [← equal] at root
  unfold startPrice
  omega

#print axioms searchPrice
end Alias29.U2752.LogHeap.Logical.Traverse

import SignLogCapMomentSharedHTTapeBlocks2752
import SignLogCapMomentNativeTreeCharge2752
import SignLogCapMomentPaidA5LowerTrace2752

/-! Hard block ceilings for the native paid lower report.
See docs/reduction/SharedHTInstalledHardBudget2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.LogHeap (capacity)
open Alias29.U2752.LogHeap.Logical (Inputs Heap H₀ Realizes)
open Alias29.U2752.LogHeap.Logical.Traverse (NativeOffer NativeOfferTape frameQueryWeight tipQueryCount
  storedQueryCount storedQueryCount_empty free_zero free_total)
open Alias29.U2752.Signer.Scan (retryExtra)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route (Report)
open Alias29.U2752.LowerFrames (count)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch Entry LowerOfferSplit lowerReturnsWithOffers)
open Alias29.U2752.SignerLog.Scan.Offers (credit totalRecords blocks ceilings)
open Alias29.U2752.SignerLog (image)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem stored_query_capacity {l : Layer} {I : Inputs} {G : Heap} {s : MachineState}
    (live : Realizes l I G s) : storedQueryCount l G ≤ 2 * totalRecords l := by
  calc
    storedQueryCount l G ≤ ∑ j ∈ Finset.Ico 2 (count l), 2 * capacity l j := by
      unfold storedQueryCount
      apply Finset.sum_le_sum
      intro j found
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp found
      have weight : frameQueryWeight l j ≤ 2 := by
        unfold frameQueryWeight
        split
        · cases l <;> decide
        · decide
      exact Nat.mul_le_mul weight (live.room j lo hi)
    _ = 2 * totalRecords l := by rw [← Finset.mul_sum,← free_zero,free_total]

theorem native_lower_search_hard {l : Layer} {I : Inputs} {h : Hash} {qs : List Query}
    {offers : List (NativeOffer l I)} (tape : NativeOfferTape l I h H₀ qs offers)
    (limit : offers.length ≤ credit l) : qs.length ≤ blocks l + 1 := by
  obtain ⟨G,t,extra,real,bill,last⟩ := tape.realized_query_count
  rw [storedQueryCount_empty] at bill
  have storage := stored_query_capacity real
  have price := (ceilings l).2.1
  omega

def lowerHardBlocks : Layer → ℕ
  | .ht0 => 1870411
  | .ht1 => 2210765
  | .ht2 => 2100739

private theorem lower_hard_schedule (l : Layer) :
    LowerLeaf.All.blocks l + (blocks l + 1) ≤ lowerHardBlocks l := by
  cases l with
  | ht0 =>
    rw [show LowerLeaf.All.blocks .ht0 = 570411 from congrArg Prod.fst (LowerLeaf.All.prices .ht0)]
    decide +kernel
  | ht1 =>
    rw [show LowerLeaf.All.blocks .ht1 = 917683 from congrArg Prod.fst (LowerLeaf.All.prices .ht1)]
    decide +kernel
  | ht2 =>
    rw [show LowerLeaf.All.blocks .ht2 = 570411 from congrArg Prod.fst (LowerLeaf.All.prices .ht2)]
    decide +kernel

/-- The hard bound holds on the exact tape of either physical lower report. -/
theorem lower_offer_split_hard {x : Paid} {d w u s t : MachineState} {l : Layer} {y : ℕ}
    {h : Hash} {qs : List Query} {P : Inputs → Prop} (entry : Entry x d w l y u s)
    (split : LowerOfferSplit x l s h t qs P) : listBlocks qs ≤ lowerHardBlocks l := by
  obtain ⟨b,pre,search,I,_,offers,eq,build,_,rows,tape,_,_,limit,_,_,_⟩ := split
  rw [eq,lower_packet_blocks entry build rows]
  exact (Nat.add_le_add_left (native_lower_search_hard tape limit) _).trans (lower_hard_schedule l)

theorem a5_report_hard_timed {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u s) (h : Hash) :
    ∃ (t : MachineState) (qs : List Query), Report retryExtra x.p l s t ∧
      TimedCalls h image s t qs ∧ listBlocks qs ≤ lowerHardBlocks l := by
  obtain ⟨t,_,qs,path,reads,_,rep,_,_,_,_,split⟩ := lowerReturnsWithOffers x d w l y u s launch entry h
  exact ⟨t,qs,rep,TimedCalls.of_stopped path reads,lower_offer_split_hard entry split⟩

#print axioms native_lower_search_hard
#print axioms lower_offer_split_hard
#print axioms a5_report_hard_timed

end Alias29.U2752.LogCap.Price

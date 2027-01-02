import SignLogLowerReturnLane2752
import SignLogHeapSchedule2752
import SignLogHeapBudget2752

/-! One lower seek plus its callback. Steps spent by the logical search
come from the potential and 58 steps per round. The root jump and
callback take 175 steps plus the reserve debit. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (slots)
open SignerLog.Scan.Offers (pad reserve credit blocks ordinary)
open LowerFrames (length count)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def roundRoom (l : Layer) (H : Heap) (s : MachineState) :=
  potential l H + 233 * slots s + reserve s + 6528

variable {l : Layer} {I : Inputs} {h : Hash} {H G : Heap} {L M : Ledger}
  {s t u : MachineState} {k j : ℕ} {qs : List Query}

def SearchCost (l : Layer) (H G : Heap) (L M : Ledger) : Prop :=
  M.steps + potential l G ≤ L.steps + potential l H + 58 +
    (if G.active = 1 then 0 else 12 * 320 + 2627)

theorem SearchSpan.missRoom (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (miss : G.active ≠ 1) :
    k + 3 ≤ roundRoom l H s := by
  have := r.steps
  unfold SearchCost at paid
  rw [if_neg miss] at paid
  unfold roundRoom
  omega

theorem SearchSpan.lastRoom (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (root : G.active = 1) (last : j ≤ 175 + reserve t) :
    k + j ≤ roundRoom l H s := by
  have := r.steps
  have pos := r.caller.pos
  rw [r.transfer.slots_eq] at pos
  rw [r.reserve_eq] at last
  unfold SearchCost at paid
  rw [if_pos root] at paid
  unfold roundRoom
  omega

theorem SearchSpan.nextRoom (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (root : G.active = 1)
    (debit : slots u + 1 = slots t) (charge : j + reserve u ≤ 175 + reserve t) :
    k + j + roundRoom l G u ≤ roundRoom l H s := by
  have := r.steps
  rw [r.transfer.slots_eq] at debit
  rw [r.reserve_eq] at charge
  unfold SearchCost at paid
  rw [if_pos root] at paid
  unfold roundRoom
  omega

def startPrice (l : Layer) :=
  320 * Schedule.total l + 11 * (Schedule.squares l - capacity l 2 ^ 2) +
    2560 * capacity l 2 + 256 * 81920

theorem initialRoom (bound : potential l H₀ ≤ startPrice l)
    (init : slots s = credit l) (zero : pad s = 0) :
    10 + (403 + 74 * length l) + roundRoom l H₀ s ≤ blocks l + ordinary l := by
  have cap : 10 + (403 + 74 * length l) +
      (startPrice l + 233 * credit l + 14 * 65536 + 6528) ≤ blocks l + ordinary l := by
    cases l <;> decide +kernel
  unfold roundRoom reserve
  rw [init,zero]
  omega

#print axioms SearchSpan.missRoom
#print axioms SearchSpan.lastRoom
#print axioms SearchSpan.nextRoom
#print axioms initialRoom
end Alias29.U2752.LogHeap.Logical.Traverse

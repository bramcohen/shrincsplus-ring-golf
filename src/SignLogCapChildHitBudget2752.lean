import SignLogCapChildCapacitySum2752
import SignLogCapChildRootHit2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Local time and reserve". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)
open Finset

theorem spentLimit (wait : Waiting h lists v (fun _ => True) s c)
    (cap : ∀ j, 2 ≤ j → j < 2*h.count → c j ≤ (childLayout h).cap j) :
    spent h s c + 12332*24500 ≤ (initial h.value.toNat).phi := by
  rw [← capacityBudget]
  apply Nat.add_le_add_right
  exact sum_le_sum fun i hi => chargeLimit wait cap (mem_Ico.mp hi).1 (mem_Ico.mp hi).2

theorem spent_root_bump (lo : 2 ≤ j) (near : j < 4) :
    spent h s (bump c j) = spent h s c + 800 := by
  have min : 4 ≤ h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  refine spent_change lo (by omega) (fun i ne => by simp [bump,ne])
    (fun _ _ _ _ => rfl) ?_
  simp only [costAt,show bump c j j = c j + 1 by simp [bump],if_pos hi,if_neg (Nat.not_le.mpr near)]
  omega

theorem RootHit.limit (hit : RootHit l h g entry lists v j s c)
    (inputs : Inputs h g entry lists v) (lo : 2 ≤ j) (near : j < 4) :
    spent h s c + 800 + 12332*24500 ≤ (initial h.value.toNat).phi := by
  rw [← spent_root_bump lo near]
  apply spentLimit hit.waiting
  intro i low high
  by_cases eq : i = j
  · subst i
    have room := hit.live.trans_le (inputs.listsOK.cap j lo high)
    simpa [bump] using (show c j + 1 ≤ (childLayout h).cap j from room)
  · simp only [bump,if_neg eq,Nat.add_zero]
    exact (hit.run.frames.placed.window low high).fits

def budgetAt (h : Height) (s : MachineState) (c : Nat → Nat) (k : Nat) :=
  (initial h.value.toNat).phi - (spent h s c + 12332*k)

variable {d : Nat → Nat}

theorem RootHit.reserve (hit : RootHit l h g entry lists v j t d)
    (inputs : Inputs h g entry lists v) (lo : 2 ≤ j) (near : j < 4) (small : k < 24500)
    (cost : spent h s c + n ≤ spent h t d + 53) (budget : budgetAt h s c k ≤ m) :
    n + 12374 + ((initial h.value.toNat).phi - (spent h t d + 800 + 12332*(k+1))) ≤ m := by
  have lim := hit.limit inputs lo near
  unfold budgetAt at budget
  omega

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

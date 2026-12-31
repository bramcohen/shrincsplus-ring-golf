import SignLogCapChildRowModel2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Which lists are being executed". -/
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
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep TreeModel RootModel lowBits)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (tipValue)
variable {Q : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel} {z : Q → Ans}
noncomputable section

theorem RowModel.descend (a : RowModel h g entry pos tree z)
    (left : ∃ xs, (tree 2).evalPhys z = some xs)
    (right : ∃ xs, (tree 3).evalPhys z = some xs)
    (lo : 2 ≤ j) (hi : j < 2*h.count) :
    (tree j).evalPhys z = some (physicalLists tree z j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases base : j < 4
    · have ok : ∃ xs, (tree j).evalPhys z = some xs := by
        rcases show j = 2 ∨ j = 3 by omega with rfl|rfl <;> assumption
      obtain ⟨xs,eq⟩ := ok
      rw [physicalLists,eq]
      rfl
    have pl : 2 ≤ j/2 := by omega
    have ph : j/2 < h.count := by omega
    have parent := ih (j/2) (by omega) pl (by omega)
    obtain ⟨l,r,_⟩ := (a.inner _ pl ph).invert parent
    rcases show 2*(j/2) = j ∨ 2*(j/2)+1 = j by omega with even|odd
    · rw [even] at l
      exact l
    · rw [odd] at r
      exact r

theorem RowModel.successful (a : RowModel h g entry pos tree z)
    (left : ∃ xs, (tree 2).evalPhys z = some xs)
    (right : ∃ xs, (tree 3).evalPhys z = some xs) :
    Successful h g entry pos (physicalLists tree z) (labelsOf (physicalLists tree z)) := by
  have ok := fun i lo hi => a.descend left right (j := i) lo hi
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i _ _ n x found
    rw [labelsOf,found]
    rfl
  · intro i lo hi
    exact ((tree i).phys_spec z _ (ok i lo hi)).1
  · intro i lo hi
    by_cases leaf : h.count ≤ i
    · exact ((tree i).phys_spec z _ (ok i lo hi)).2.2.trans (a.leaves i leaf hi)
    · exact ((a.inner i lo (by omega)).invert (ok i lo hi)).2.2.1
  · intro i lo hi
    exact ((a.inner i lo hi).invert (ok i lo (by omega))).2.2.2
  · intro i leaf hi
    have count : 2 ≤ h.count := by cases h <;> decide
    exact a.tip i leaf hi _ (ok i (by omega) hi)

theorem RowModel.ofRoot {V : Type} (a : RowModel h g entry pos tree z)
    (M : RootModel Q V 0) (good : (M.rootOf z).Good 0)
    (left : (tree 2).evalPhys z = (M.left.evalPhys z).map (List.map M.toLabel))
    (right : (tree 3).evalPhys z = (M.right.evalPhys z).map (List.map M.toLabel)) :
    ∃ ls rs, M.left.evalPhys z = some ls ∧ M.right.evalPhys z = some rs ∧
      physicalLists tree z 2 = ls.map M.toLabel ∧ physicalLists tree z 3 = rs.map M.toLabel ∧
      Successful h g entry pos (physicalLists tree z) (labelsOf (physicalLists tree z)) := by
  obtain ⟨ls,rs,l,r,_⟩ := M.good_descendants z good
  rw [l] at left
  rw [r] at right
  change (tree 2).evalPhys z = some (ls.map M.toLabel) at left
  change (tree 3).evalPhys z = some (rs.map M.toLabel) at right
  exact ⟨ls,rs,l,r,by rw [physicalLists,left]; rfl,by rw [physicalLists,right]; rfl,
    a.successful ⟨_,left⟩ ⟨_,right⟩⟩

end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

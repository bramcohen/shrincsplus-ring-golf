import SignLogCapChildLists2752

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

def physicalLists (tree : Nat → TreeModel Q RowLabel) (z : Q → Ans) (j : Nat) :=
  ((tree j).evalPhys z).getD []

def labelsOf (lists : Nat → List RowLabel) (j r : Nat) :=
  ((lists j)[r]?).getD (Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded 0)

/-- Local shape and physical packet agreement. No successful evaluation is assumed here. -/
def JoinAt (h : Height) (g : Hash) (pos : Word) (tree : Nat → TreeModel Q RowLabel)
    (z : Q → Ans) (j : Nat) :=
  ∃ (old : Nat) (le : old ≤ (childLayout h).cap j)
    (dis : Disjoint (tree (2*j)).region (tree (2*j+1)).region)
    (pkt : RowLabel × RowLabel ↪ Q)
    (away : Disjoint ((tree (2*j)).region ∪ (tree (2*j+1)).region) (Set.range pkt))
    (dec : Ans → RowLabel)
    (low : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b),
    tree j = TreeModel.joinNode (sameTag (rowTag h j)) old ((childLayout h).cap j) le
      (tree (2*j)) (tree (2*j+1)) dis pkt away dec low ∧
    ∀ pair, dec (z (pkt pair)) = joinValue g (joinHeader h.value.toNat j.log2 j) pos pair

structure RowModel (h : Height) (g : Hash) (entry : MachineState) (pos : Word)
    (tree : Nat → TreeModel Q RowLabel) (z : Q → Ans) : Prop where
  inner : ∀ j, 2 ≤ j → j < h.count → JoinAt h g pos tree z j
  leaves : ∀ j, h.count ≤ j → j < 2*h.count → (tree j).newCap ≤ (childLayout h).cap j
  tip : ∀ j, h.count ≤ j → j < 2*h.count → ∀ xs : List RowLabel, (tree j).evalPhys z = some xs →
    ∀ n (live : n < xs.length),
      tipValue g entry (j-h.count) (selectByte entry n 0) (selectByte entry n 1) = xs[n]

theorem JoinAt.invert (a : JoinAt h g pos tree z j) {xs : List RowLabel}
    (ok : (tree j).evalPhys z = some xs) :
    (tree (2*j)).evalPhys z = some (physicalLists tree z (2*j)) ∧
    (tree (2*j+1)).evalPhys z = some (physicalLists tree z (2*j+1)) ∧
    xs.length ≤ (childLayout h).cap j ∧
    xs = ((disc (sameTag (rowTag h j)) (physicalLists tree z (2*j)) (physicalLists tree z (2*j+1))
      (stopStep (physicalLists tree z (2*j)) (physicalLists tree z (2*j+1)))).take
        ((childLayout h).cap j)).map (joinValue g (joinHeader h.value.toNat j.log2 j) pos) := by
  obtain ⟨old,le,dis,pkt,away,dec,low,shape,packet⟩ := a
  rw [shape] at ok
  obtain ⟨ls,rs,left,right,_,_,_,_,_,_,_,eq,_,_,bound,_⟩ :=
    TreeModel.joinNode_descendant _ old _ le _ _ dis pkt away dec low z ok
  have l : physicalLists tree z (2*j) = ls := by rw [physicalLists,left]; rfl
  have r : physicalLists tree z (2*j+1) = rs := by rw [physicalLists,right]; rfl
  rw [l,r]
  exact ⟨left,right,bound,by simpa only [packet] using eq⟩

end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

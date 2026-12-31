import SignLogCapChildBumpCut2752
import SignLogCapChildBankWalk2752
import SignLogCapChildFilledArrival2752
import SignLogCapChildRebased2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat} {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel}
variable {y : RowLabel} {g : Hash} {l : OwnerOffer.Tree}
open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site (Allocated)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBank SlotBanks)
open OwnerPath (top)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site (Insertion Inserted Boundary raised LinkCell)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (PairMemory MenuSame)
def BankReturn (h : Height) (g : Hash) (entry : MachineState) (l : OwnerOffer.Tree)
    (p : Place) (veto : Fin (newCT 0)) (b : Bool) (j : Nat) (y : RowLabel)
    (s w : MachineState) : Prop :=
  ∃ t u link, PairMemory s t ∧ CacheOK g entry t ∧ Frozen entry t ∧
    t.getReg .x8 = TopHash.slot s ∧ Insertion (childLayout h).occupiedSpace l p veto b j y t ∧
    LinkCell (childLayout h).occupiedSpace link ∧ Inserted (.owner l) t u link ∧
    Boundary (.owner l) (raised ((Site.owner l).returned u)) w ∧
    Site.Fixed (raised ((Site.owner l).returned u)) w ∧ ChildReady w ∧
    MenuSame (raised ((Site.owner l).returned u)) w

theorem sideHeight (side : j = if b then 2 else 3)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h 2 - 1 + 1) :
    top (PathWire.owner (PathWire.profile p)) = remaining h j := by
  rw [height,side]
  cases b <;> cases h <;> rfl

theorem walkBanks (f : Frames h t d v) (side : j = if b then 2 else 3)
    (other : r = if !b then 2 else 3) (prog : Progress h j s t c d) (same : d j = c j)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h 2 - 1 + 1)
    (banks : SlotBanks (childLayout h) l p s b j r (c j) (c r) xs ys) :
    ∃ ps ends qs peer, SlotBank (childLayout h) l p t b j (c j) xs ps ends ∧
      SlotBank (childLayout h) l p t (!b) r (c r) ys qs peer ∧
      (∀ k q, ends k ≠ peer q) ∧
      (∀ k, ∀ x ∈ ps k, Allocated ((childLayout h).used d) t
        (top (PathWire.owner (PathWire.profile p))) x) ∧
      (∀ k, ∀ x ∈ qs k, Allocated ((childLayout h).used d) t
        (top (PathWire.owner (PathWire.profile p))) x) := by
  have peerCount := prog.prior r (by rw [side,other]; cases b <;> decide)
    (by rw [side,other]; cases b <;> decide)
  obtain ⟨ps,ends,qs,peer,left,right,apart⟩ := banks
  obtain ⟨a,ac⟩ := slotFrame left side prog.heap f same (sideHeight side height)
  obtain ⟨b',bc⟩ := slotFrame right other prog.heap f peerCount (sideHeight other height)
  rw [same] at a
  rw [peerCount] at b'
  rw [← sideHeight side height] at ac
  rw [← sideHeight other height] at bc
  exact ⟨ps,ends,qs,peer,a,b',apart,ac,bc⟩

#print axioms sideHeight
#print axioms walkBanks
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

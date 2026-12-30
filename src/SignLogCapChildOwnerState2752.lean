import SignLogCapChildReturnRunning2752
import SignLogCapChildHitBudget2752
import SignLogCapChildBankArrivalStep2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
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

open Alias29.U2752.LogHeads.Bucket (Site)
open Alias29.U2752.LogHeads.Bucket.Site (Point AtChild Pick ordinal ordinalFrames rootWindow)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (RootPair cutControl)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket (Record)
open Alias29.U2752.LogHeads.Bucket.Site (Planted head Allocated preserveChain)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBank SlotBanks BankSlots alignedTail)
open Alias29.U2752.LogHeads.Append (pointer)
open OwnerPath (top)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket (NewEntry group)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (PairMemory MenuSame)
variable {X : OwnerData} {reserve : Nat}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial rebase)

def OwnerState (h : Height) (g : Hash) (l : OwnerOffer.Tree) (p : Place)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) : OwnerData :=
  fun k s m => ∃ entry c,
    Running h g entry lists v (fun _ => True) s c ∧ Inputs h g entry lists v ∧
    c 2 = (k+1)/2 ∧ c 3 = k/2 ∧
    SlotBanks (childLayout h) l p s true 2 3 (c 2) (c 3)
      ((lists 2).take (c 2)) ((lists 3).take (c 3)) ∧ budgetAt h s c k ≤ m

theorem ownerNext (side : j = if b then 2 else 3) (other : r = if !b then 2 else 3)
    (left : c 2 = (ordinal b (c j)+1)/2) (right : c 3 = ordinal b (c j)/2)
    (prog : Progress h j s t c d) (same : d j = c j)
    (run : Running h g entry lists v (fun _ => True) u (bump d j))
    (inputs : Inputs h g entry lists v)
    (banks : SlotBanks (childLayout h) l p u b j r (c j+1) (c r)
      ((lists j).take (c j+1)) ((lists r).take (c r)))
    (budget : budgetAt h u (bump d j) (ordinal b (c j)+1) ≤ m) :
    OwnerState h g l p lists v (ordinal b (c j)+1) u m := by
  have peer := prog.prior r (by rw [side,other]; cases b <;> decide)
    (by rw [side,other]; cases b <;> decide)
  refine ⟨entry,bump d j,run,inputs,?_,?_,?_,budget⟩
  · subst j r
    cases b <;> simp [ordinal,bump] at left right same peer ⊢ <;> omega
  · subst j r
    cases b <;> simp [ordinal,bump] at left right same peer ⊢ <;> omega
  · subst j r
    cases b
    · change d 3 = c 3 at same
      change d 2 = c 2 at peer
      simpa [bump,peer,same] using banks.swap
    · change d 2 = c 2 at same
      change d 3 = c 3 at peer
      simpa [bump,peer,same] using banks

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

import SignLogCapChildBankReturn2752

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

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (afterKeep)

theorem BankReturn.keptCursor (ret : BankReturn h g entry l p veto b n y s t)
    (lo : 2 ≤ i) (hi : i < h.count) :
    t.getMem (framePtr i+24) = s.getMem (framePtr i+24) := by
  obtain ⟨z,u,link,mem,_,_,_,call,cell,ins,out,_⟩ := ret
  have max := (Heap.width h).2
  have addr := Lazy.frame_nat (j := i) (by omega)
  have off : (24 : Word).toNat = 24 := rfl
  have pos : (framePtr i+24).toNat = 0x101000+64*i+24 := by
    rw [BitVec.toNat_add_of_lt (by omega),addr,off]
  have root : ((Site.owner l).rootAddr+24).toNat = 0x101040+24 := rfl
  have child : ((Site.owner l).childFrame b).toNat = if b then 0x101080 else 0x1010c0 := by
    cases b <;> rfl
  refine (afterKeep call (childLayout h).pool cell ins out _ (by omega) (by omega) ?_ ?_).trans
    (mem.frames _ (by omega) (by omega))
  · intro eq
    rw [eq] at pos
    omega
  · intro eq
    rw [eq,child] at pos
    split at pos <;> omega

theorem BankReturn.spent_next (ret : BankReturn h g entry l p veto b n y s t)
    (side : j = if b then 2 else 3) (c : Nat → Nat) :
    spent h t (bump c j) = spent h s c + 800 := by
  have lo : 2 ≤ j := by rw [side]; cases b <;> decide
  have near : j < 4 := by rw [side]; cases b <;> decide
  have min : 4 ≤ h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  refine spent_change lo (by omega) (fun i ne => by simp [bump,ne])
    (fun _ low high _ => ret.keptCursor low high) ?_
  simp only [costAt,show bump c j j = c j + 1 by simp [bump],if_pos hi,if_neg (Nat.not_le.mpr near),
    tested_same (h := h) (ret.keptCursor lo hi)]
  omega

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

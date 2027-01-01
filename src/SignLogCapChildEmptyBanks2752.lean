import SignLogCapChildPending2752
import SignLogCapChildReadback2752
import SignLogCapChildRootDraw2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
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
open Heap (headPtr)
open Alias29.U2752.LogHeads (Cleared)
open Alias29.U2752.LogHeads.Bucket.Site (head RootBanks)

theorem Ready.firstLimit (r : Ready h s t) (lo : 2 ≤ i) (hi : i < 4) :
    headPtr t i = (childLayout h).limit i := by
  have min : 4 ≤ h.count := by cases h <;> decide
  have e := (r.addresses lo (by omega)).2
  change (headPtr t i).toNat = _ at e
  have he := congrArg (BitVec.ofNat 64) e
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at he
  exact he

theorem Ready.clearBanks (r : Ready h s t) :
    ∃ w, Cleared ((childLayout h).limit 2) ((childLayout h).limit 3) 64 w t := by
  obtain ⟨w,_,prior,zero⟩ := r.allocated
  have both (i : Nat) (lo : 2 ≤ i) (hi : i < 4) : headPtr w i = (childLayout h).limit i := by
    refine Eq.trans ?_ (r.firstLimit lo hi)
    change (extractWord32 (w.getMem (framePtr i+8)) 0).zeroExtend 64 =
      (extractWord32 (t.getMem (framePtr i+8)) 0).zeroExtend 64
    have eight : (8 : Word).toNat = 8 := rfl
    rw [prior _ (by rw [BitVec.toNat_add_of_lt (by rw [Lazy.frame_nat (by omega)]; omega),
      Lazy.frame_nat (by omega)]; omega)]
  rw [both 2 (by decide) (by decide),both 3 (by decide) (by decide)] at zero
  exact ⟨w,zero⟩

theorem headZero (lo : 2 ≤ i) (cap : (childLayout h).cap i = 12250)
    (zero : ∀ j, j < 64 → t.getMem (LogHeads.slot ((childLayout h).limit i) j) = 0)
    (k : Fin 128) : LogHeads.Append.pointer t (head ((childLayout h).limit i) k) = 0 := by
  have room := (childLayout h).limit_room lo cap
  have addr : alignToDword (head ((childLayout h).limit i) k) =
      LogHeads.slot ((childLayout h).limit i) (k.val/2) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,(childLayout h).head_nat lo cap]
    unfold LogHeads.slot Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.limit
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,cap]
    omega
  rw [LogHeads.Append.pointer,MachineState.getWord32,addr,zero _ (by omega)]
  simp [extractWord32]

theorem Ready.rootBanks (r : Ready h s t) (xs ys : List RowLabel) (l : OwnerOffer.Tree)
    (p : Place) : RootBanks (childLayout h).occupiedSpace l p xs ys 0 t := by
  obtain ⟨w,clear⟩ := r.clearBanks
  have lc := (childCaps (h := h) (j := 2) (by decide) (by decide)).1
  have rc := (childCaps (h := h) (j := 3) (by decide) (by decide)).1
  change Alias29.U2752.LogHeads.Bucket.Site.TwoBanks (childLayout h).occupiedSpace l p t true [] []
  refine (childLayout h).banks lc rc ?_ ?_ ?_ ?_
  · exact (TopSeek.word_eq_getWord32 (p := framePtr 2) (by decide) t 8).symm.trans
      (r.firstLimit (by decide) (by decide))
  · exact (TopSeek.word_eq_getWord32 (p := framePtr 3) (by decide) t 8).symm.trans
      (r.firstLimit (by decide) (by decide))
  · exact headZero (by decide) lc fun j hj => clear.zero j hj _ (.inl rfl)
  · exact headZero (by decide) rc fun j hj => clear.zero j hj _ (.inr rfl)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

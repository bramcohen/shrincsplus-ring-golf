import SignLogCapChildOwnerSteps2752
import SignLogCapChildEmptyBanks2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat} {v : Nat → Nat → RowLabel}
variable {g : Hash} {l : OwnerOffer.Tree}
variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
variable {p : Place}
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBanks BankSlots)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)

theorem Ready.initialSlots (ready : Ready h s t) (l : OwnerOffer.Tree) (p : Place) :
    SlotBanks (childLayout h) l p t true 2 3 0 0 [] [] := by
  obtain ⟨w,clear⟩ := ready.clearBanks
  have lc := (childCaps (h := h) (j := 2) (by decide) (by decide)).1
  have rc := (childCaps (h := h) (j := 3) (by decide) (by decide)).1
  refine ⟨_,_,_,_,⟨?_,BankSlots.empty _ _⟩,⟨?_,BankSlots.empty _ _⟩,
    (childLayout h).heads_apart lc rc⟩
  · exact (childLayout h).planted (by decide) lc
      (firstRootLimit ready.placed (i := 2) (by decide) (by decide))
      (headZero (by decide) lc fun j hj => clear.zero j hj _ (.inl rfl))
  · exact (childLayout h).planted (by decide) rc
      (firstRootLimit ready.placed (i := 3) (by decide) (by decide))
      (headZero (by decide) rc fun j hj => clear.zero j hj _ (.inr rfl))

theorem Ready.initialState (ready : Ready h s t)
    (run : Running h g t lists v (fun _ => True) t (fun _ => 0))
    (inputs : Inputs h g t lists v) (l : OwnerOffer.Tree) (p : Place) :
    OwnerState h g l p lists v 0 t (initial h.value.toNat).phi := by
  refine ⟨_,_,run,inputs,rfl,rfl,ready.initialSlots l p,?_⟩
  exact Nat.sub_le _ _

theorem initialRoom (h : Height) (small : n ≤ 3519) :
    n + (initial h.value.toNat).phi ≤ 700000000 := by
  have room := Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.room
  cases h
  · change n + (initial 4).phi ≤ _
    omega
  · change n + (initial 5).phi ≤ _
    omega
  · change n + (initial 6).phi ≤ _
    omega

#print axioms Ready.initialSlots
#print axioms Ready.initialState
#print axioms initialRoom
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

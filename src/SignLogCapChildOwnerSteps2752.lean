import SignLogCapReadySteps2752
import SignLogCapChildOwnerAdvance2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat} {c : Nat → Nat} {v : Nat → Nat → RowLabel}
variable {y : RowLabel} {g : Hash} {l : OwnerOffer.Tree} {m : Nat}
variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Alias29.U2752.LogHeads.Bucket.Site (ordinal)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
open OwnerPath (top)
variable {r : Nat}
open Alias29.U2752.LogHeads.Bucket (NewEntry)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site (ReadySteps)

theorem ownerSteps
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h 2 - 1 + 1) :
    ReadySteps g l p veto a sa (OwnerState h g l p lists v) (lists 2) (lists 3) := by
  constructor
  · intro n bound _ y fresh s m point state
    obtain ⟨entry,c,run,inputs,left,right,banks,budget⟩ := state
    have le : c 2 = n := by omega
    have re : c 3 = n := by omega
    have small : n < 12250 := bound
    have item : NewEntry (bankTag 0) (lists 2) (c 2) y := by rw [le]; exact fresh
    have ord : ordinal true (c 2) = 2*n := by rw [le]; simp [ordinal]
    have out := ownerAdvance run inputs (j := 2) (r := 3) (b := true) rfl rfl height
      (veto := veto) (a := a) (sa := sa) (by rw [ord]; exact point) banks
      (by rw [ord]; exact left) (by rw [ord]; exact right) item (by omega)
      (m := m) (by rw [ord]; exact budget)
    rw [ord,re] at out
    exact out
  · intro n bound _ y fresh s m point state
    obtain ⟨entry,c,run,inputs,left,right,banks,budget⟩ := state
    have le : c 2 = n+1 := by omega
    have re : c 3 = n := by omega
    have small : n < 12250 := bound
    have item : NewEntry (bankTag 0) (lists 3) (c 3) y := by rw [re]; exact fresh
    have ord : ordinal false (c 3) = 2*n+1 := by rw [re]; rfl
    have out := ownerAdvance run inputs (j := 3) (r := 2) (b := false) rfl rfl height
      (veto := veto) (a := a) (sa := sa) (by rw [ord]; exact point) banks.swap
      (by rw [ord]; exact left) (by rw [ord]; exact right) item (by omega)
      (m := m) (by rw [ord]; exact budget)
    rw [ord,le] at out
    exact out

#print axioms ownerSteps
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

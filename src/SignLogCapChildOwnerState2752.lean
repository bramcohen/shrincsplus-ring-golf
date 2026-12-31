import SignLogCapChildReturnRunning2752
import SignLogCapChildHitBudget2752
import SignLogCapChildBankArrivalStep2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat} {c : Nat → Nat} {v : Nat → Nat → RowLabel}
variable {g : Hash} {l : OwnerOffer.Tree} {m : Nat}
variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Alias29.U2752.LogHeads.Bucket.Site (ordinal)
open Uniform2752.Digest (Place)
variable {b : Bool} {p : Place} {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBanks)
variable {ends peer : Fin 128 → Word} {r : Nat}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site (OwnerData)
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

#print axioms ownerNext
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

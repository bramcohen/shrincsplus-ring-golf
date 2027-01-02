import Uniform2752NonceTrackedAppend
import SignLogA5LiveTip2752

/-! NonceTrackedTip2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open Stores.Owner.Heap (Active menu_update width)
open Uniform2752.Digest (Place)
variable {q : Hash} {p : Place} {z : MachineState}

def TrackedTipReads (q z : Hash) (p : Place) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j : ℕ) :=
  ∀ o : Fin h.count,
  (OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j)).owner.toNat = o.val →
  Sides.TrackedProbe q z p (OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j)) o L s t

theorem Book.tipTracked (a : Book A c L s t) (q : Hash) {oracle : Hash}
    (data : TrackedTipReads q oracle p A c L s t j) (answers : Sides.RootAnswers q oracle p)
    (la : OfferAt p s) (lb : OfferAt p t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j) (twins : t.getReg .x26 = s.getReg .x26) :
    ∃ u v len, ∃ (M : Finset (Slot h)), OwnerWalkFor q oracle p s t u v len ∧
      GoodAt p oracle (fun z : Slot h => z ∈ M) t v len ∧ Book A (bump c j 1) M u v ∧
      Append.BornExtendedFor q oracle p L M s t u v h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j) ∧
      L ⊆ M ∧ len + Cache.credit M ≤ 264 + 7*c j + Cache.credit L := by
  obtain ⟨l,number⟩ := left.entry a.left leaf hi
  obtain ⟨r,number'⟩ := right.entry a.right leaf hi
  let o : Fin h.count := ⟨j-h.count,by omega⟩
  have same : Alias29.U2752.Signer.OwnerMenu.args t (Stores.Owner.Heap.baseAt j) (A j) (c j) =
      Alias29.U2752.Signer.OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j) := by
    rw [Alias29.U2752.Signer.OwnerMenu.args,Alias29.U2752.Signer.OwnerMenu.args,number,number']
  have own : (Alias29.U2752.Signer.OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j)).owner.toNat = o.val := by
    have := width h
    unfold Alias29.U2752.Signer.OwnerMenu.args
    rw [number]
    exact small (by omega)
  obtain ⟨u,v,len,M,one,two,out,sub,price⟩ := Append.runTracked (o := o) q
    (data o own) answers a.cache la lb l r
    same own (a.tip leaf hi) left.active.pass right.active.pass twins
  obtain ⟨_,_,x,y,_⟩ := out.calls
  exact ⟨u,v,len,M,⟨(tipPreserves l x).1,(tipPreserves r y).1,⟨len,one,le_rfl⟩,
    len,two.forget,le_rfl⟩,two,a.appendTip leaf hi left right sub out.toExtended,out,sub,price⟩

#print axioms Book.tipTracked
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

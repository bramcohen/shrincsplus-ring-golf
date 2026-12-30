import SignLogA5ReachAppend2752

/-! Identify the two deterministic tip endpoints and keep the first charge. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open Signer (OwnerMenu OwnerTip)
open Stores.Owner.Heap (Active menu_update width)
open Uniform2752.Digest (Place)
variable {q : Hash} {p : Place} {z : MachineState}

theorem Book.paidTip (a : Book A c L s t) (q : Hash) (data : MenuData h s t)
    (la : OfferAt p s) (lb : OfferAt p t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j) (twins : t.getReg .x26 = s.getReg .x26) :
    ∃ u v len M, Meter q p s u len 49 116 ∧ Meter q p t v len 49 116 ∧ OwnerWalk q p s t u v len ∧ Book A (bump c j 1) M u v ∧
      Append.Extended q M s t u v h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j) ∧
      L ⊆ M ∧ len + Cache.credit M ≤ 264 + 7*c j + Cache.credit L := by
  obtain ⟨l,number⟩ := left.entry a.left leaf hi
  obtain ⟨r,number'⟩ := right.entry a.right leaf hi
  let o : Fin h.count := ⟨j-h.count,by omega⟩
  have same : OwnerMenu.args t (Stores.Owner.Heap.baseAt j) (A j) (c j) =
      OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j) := by
    rw [OwnerMenu.args,OwnerMenu.args,number,number']
  have own : (OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j)).owner.toNat = o.val := by
    have := width h
    unfold OwnerMenu.args
    rw [number]
    exact small (by omega)
  obtain ⟨u,v,len,M,one,two,out,sub,price⟩ := Append.payRun (o := o) q data a.cache la lb l r
    same own (a.tip leaf hi) left.active.pass right.active.pass twins
  obtain ⟨_,_,x,y,_⟩ := out.calls
  exact ⟨u,v,len,M,one,two,⟨(tipPreserves l x).1,(tipPreserves r y).1,⟨len,one.trace.1,le_rfl⟩,
    len,two.trace,le_rfl⟩,a.appendTip leaf hi left right sub out,out,sub,price⟩

#print axioms Book.paidTip
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

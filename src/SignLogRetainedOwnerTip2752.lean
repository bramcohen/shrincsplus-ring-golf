import SignLogRetainedInner2752

/-! See SignLogRetainedOwnerRead2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}
open Uniform2752.Digest (Place)
open Stores.Owner.Heap (Drawn baseAt)
open OwnerMatched (request)
variable {p : Place} {oracle : Hash} {v a z : MachineState} {m n r : ℕ}
open Stores.Owner.LogRows (rows)
open HT3.Matched (Table Record)
variable {ptr : Word}

theorem ownerMask (v : BitVec 256) :
    ((v.extractLsb' 0 64) &&& 255#64).toNat = v.toNat % 2^120 % 256 := by
  rw [BitVec.toNat_and,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,
    show (255#64).toNat = 2^8-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  omega

open Stores.Cached (Half)
open Alias29.U2752.Signer.OwnerMenu (args reply)

theorem HalfRound {x : Word} (h : Half x) : (x.truncate 32).zeroExtend 64 = x := by
  have := h.hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

def TipRead (oracle : Hash) (p : Place) (h : Height) (L : Finset (Cache.Slot h))
    (t : MachineState) (j : ℕ) (x : Word) : Prop :=
  ∃ s z v u a i, Alias29.U2752.Signer.OwnerMenu.Entry s h.tip (Stores.Owner.Heap.baseAt j) a i ∧
    read s (Stores.Owner.Heap.baseAt j+40) = j-h.count ∧ OfferAt p s ∧
    Alias29.U2752.Signer.OwnerMenu.Back oracle s z v h.tip (Stores.Owner.Heap.baseAt j) a i ∧
    Alias29.U2752.Signer.OwnerTip.Done v u h.tip (Stores.Owner.Heap.baseAt j) a i ∧ Alias29.U2752.Signer.OwnerMenu.Result oracle s z u h.tip (Stores.Owner.Heap.baseAt j) a i ∧
    Lower.children t x = (Stores.Cached.ptr (args s (Stores.Owner.Heap.baseAt j) a i) s 0,
      Stores.Cached.ptr (args s (Stores.Owner.Heap.baseAt j) a i) s 1) ∧
    packCell t x = PathMerge.parent (reply oracle s z (Stores.Owner.Heap.baseAt j) a i) ∧
    StoredTag (packCell t x) 256 (stamp t x) ∧ Cache.RootQuery L s z t (Stores.Owner.Heap.baseAt j) a i

def BoundedTipRead (oracle : Hash) (p : Place) (h : Height) (L : Finset (Cache.Slot h))
    (t : MachineState) (j : ℕ) (x : Word) : Prop :=
  ∃ s z v u a i, Alias29.U2752.Signer.OwnerMenu.Entry s h.tip (Stores.Owner.Heap.baseAt j) a i ∧
    read s (Stores.Owner.Heap.baseAt j+40) = j-h.count ∧ OfferAt p s ∧
    Alias29.U2752.Signer.OwnerMenu.Back oracle s z v h.tip (Stores.Owner.Heap.baseAt j) a i ∧
    Alias29.U2752.Signer.OwnerTip.Done v u h.tip (Stores.Owner.Heap.baseAt j) a i ∧ Alias29.U2752.Signer.OwnerMenu.Result oracle s z u h.tip (Stores.Owner.Heap.baseAt j) a i ∧
    Lower.children t x = (Stores.Cached.ptr (args s (Stores.Owner.Heap.baseAt j) a i) s 0,
      Stores.Cached.ptr (args s (Stores.Owner.Heap.baseAt j) a i) s 1) ∧
    packCell t x = PathMerge.parent (reply oracle s z (Stores.Owner.Heap.baseAt j) a i) ∧
    StoredTag (packCell t x) 256 (stamp t x) ∧
    i < tipLimit h ∧ Stores.Menu.High s t ∧ Cache.RootQuery L s z t (Stores.Owner.Heap.baseAt j) a i

variable {x : Paid} {L : Finset (Cache.Slot h)}

theorem Origins.boundedTipRead (o : Origins x h A c L t) (lay : Layout h A c t)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (atSlot : At A c j ptr) :
    BoundedTipRead x.h x.p h L t j ptr := by
  have := Stores.Owner.Heap.width h
  have lo : 1 ≤ j := by omega
  obtain ⟨i,lt,rfl⟩ := atSlot
  obtain ⟨al,_,_,max⟩ := lay.span lo hi lt
  obtain ⟨d,u,born,after⟩ := o.ledger j lo hi i lt
  obtain ⟨e,s,rfl,rfl,_,branch⟩ := born
  rcases branch with inner|⟨_,old,cut,pos,high,root⟩
  · exact False.elim (Nat.not_lt.mpr leaf inner.2.1)
  obtain ⟨z,v,back,done,result,query⟩ := root.history
  have fresh : e j < bump e j 1 j := by rw [bump,if_pos rfl]; omega
  have copy := after.copy j lo hi _ fresh
  obtain ⟨entry,num⟩ := cut.entry old leaf hi
  let g := args s (Stores.Owner.Heap.baseAt j) (A j) (e j)
  have dest : g.dest = w (A j+32*e j) := rfl
  have packed : packCell t (w (A j+32*e j)) = packCell u g.dest := copy.packed
  have bound : e j < tipLimit h := by
    have count := (old.inv.cells j lo hi).count
    have full := cut.space.tip j leaf hi
    have room := cut.room
    omega
  refine ⟨s,z,v,u,A j,e j,entry,num,pos,back,done,result,?_,?_,?_,bound,high,query⟩
  · obtain ⟨l,r⟩ := halves u al max 16 (.inl rfl)
    have left := result.left
    have right := result.right
    rw [Append.linkAt entry 0 (by decide)] at left
    rw [Append.linkAt entry 1 (by decide),show A j+32*e j+4*1+16 = A j+32*e j+20 by omega] at right
    rw [copy.children al max]
    change ((extractWord32 (u.getMem (w (A j+32*e j)+w 16)) 0).zeroExtend 64,
      (extractWord32 (u.getMem (w (A j+32*e j)+w 16)) 1).zeroExtend 64) = _
    rw [l.symm.trans left,r.symm.trans right,HalfRound (entry.valid.half (by decide : 0 < 2) s),
      HalfRound (entry.valid.half (by decide : 1 < 2) s)]
  · rw [packed]
    unfold g packCell
    rw [result.root.first,result.root.second] <;> rfl
  · rw [packed,copy.stamped al max,stampSlot u al max,result.label]
    exact cachedTag result.root (ownerMask _)

theorem Origins.tipRead (o : Origins x h A c L t) (lay : Layout h A c t)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (atSlot : At A c j ptr) :
    TipRead x.h x.p h L t j ptr := by
  obtain ⟨s,z,v,u,a,i,entry,num,pos,back,done,result,kids,packed,tag,_,_,query⟩ :=
    o.boundedTipRead lay leaf hi atSlot
  exact ⟨s,z,v,u,a,i,entry,num,pos,back,done,result,kids,packed,tag,query⟩

#print axioms Origins.boundedTipRead
#print axioms ownerMask
#print axioms HalfRound
#print axioms Origins.tipRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end

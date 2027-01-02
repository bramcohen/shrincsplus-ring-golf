import SignLogCapWalkPool2752
import SignLogCapWalkTip2752
import SignLogCapChildExtend2752
import SignLogCapWalkLeaf2752
import SignOwnerHeapMenu

namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

section
open Signer.OwnerTip (w search_found)
open Signer.OwnerMenu (Entry Result)
open LogHeads.Bucket.Site.ChildInsert (Layout Retained CacheOK Frozen)
variable {H i f : Nat} {L : Layout H} {c depth : Nat → Nat} {x p : Word}
    {entry s u t : MachineState} {q : Hash}

theorem apartFlag (lo : 2 ≤ i) (room : c i < L.cap i) (used : L.used c x)
    {a : Nat} (base : L.base i ≤ a) (last : a+32 ≤ L.base i+32*c i)
    (align : (a-L.base i)%32 = 0) : x.toNat+16 ≠ a+24 := by
  let j := (a-L.base i)/32
  have pos : L.slot i j = a := by unfold LogHeads.Bucket.Site.ChildInsert.Layout.slot j; omega
  have old : j < c i := by unfold j; omega
  have hi := (L.range lo (lt_trans old room)).2.1
  have addr : (w a).toNat = a := by
    rw [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have slot : L.used c (w a) := ⟨i,j,lo,old,lt_trans old room,addr.trans pos.symm⟩
  have sep := (L.used_pool c).separate x used (w a) slot
  rcases sep with rfl | left | right <;> omega

theorem tipPair (lo : 2 ≤ i) (room : c i < L.cap i) (limit : f < 0x104000)
    (e : Entry s p f (L.base i) (c i)) (r : Result q s u t p f (L.base i) (c i))
    (used : L.used c x) : t.getMem (x+16) = s.getMem (x+16) := by
  have valid := (L.used_pool c).entry x used
  have span := L.range lo room
  have pos : (w (L.slot i (c i))).toNat = L.slot i (c i) := by
    rw [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have gap := L.margins lo room pos x used
  rw [pos,LogHeads.Bucket.Site.ChildInsert.Layout.slot] at gap
  unfold Signer.Scan.Stores.OwnerOffer.Entry at valid
  have off : (16 : Word).toNat = 16 := rfl
  have eq : (x+16).toNat = x.toNat+16 := by rw [BitVec.toNat_add_of_lt (by omega),off]
  apply r.frame _ (e.outside _ (by omega)) (by omega) (by omega)
  intro a found
  obtain ⟨base,last,align,_⟩ := search_found found
  rw [eq]
  exact apartFlag lo room used base last align

theorem Slots.tip (a : Slots (AtDepth L c depth) s) (lo : 2 ≤ i)
    (room : c i < L.cap i) (leaf : depth i = 0) (limit : f < 0x104000)
    (e : Entry s p f (L.base i) (c i)) (frozen : Frozen entry s) (cache : CacheOK q entry s) :
    ∃ u t, Leg q s t 49 (7*c i+1838) ∧ Result q s u t p f (L.base i) (c i) ∧
      CacheOK q entry t ∧ Frozen entry t ∧ Retained s t ∧
      Slots (AtDepth L (LogHeads.Bucket.Site.ChildInsert.Layout.bump c i) depth) t := by
  obtain ⟨u,t,leg,_,_,halves,r,ok,keep,silent⟩ := Signer.OwnerMenu.menuPrice e frozen cache
  have span := L.range lo room
  have pos : (w (L.slot i (c i))).toNat = L.slot i (c i) := by
    rw [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨u,t,leg,r,ok,r.frozen e frozen,keep,
    a.bumpAt keep lo room pos (fun _ used => tipPair lo room limit e r used) ?_⟩
  rw [leaf,ChildrenAt]
  apply r.liveTip e
  intro j hj
  rw [silent.flags _ (halves j hj).2.1]
  exact (halves j hj).2.2
end

section
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout physicalEntry frameNumber tipParams)
open Signer.Scan.Stores.OwnerOffer (Tree)
open LogHeads.Bucket.Site (ChildReady)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Retained)
open LogHeads.Bucket.Site.ChildInsert.Layout (bump)
variable {h : Height} {s t entry : MachineState} {c : Nat → Nat} {j : Nat} {l : Tree} {q : Hash}

theorem Store.leaf (a : Store h s c) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (pc : s.pc = TopSeek.loc l.seek 65) (ptr : s.getReg .x4 = framePtr j)
    (room : c j < (childLayout h).cap j) (ready : ChildReady s)
    (fr : Frozen entry s) (cache : CacheOK q entry s) (tab : Signer.Scan.Stores.Menu.Table entry)
    (degree : ∀ k < 2, Signer.MenuMiss.degree entry k ≤ 7) :
    ∃ u t, Leg q s t 49 (7*c j+1838) ∧
      Signer.OwnerMenu.Result q s u t (TopSeek.loc l.seek 65) (frameNumber j)
        ((childLayout h).base j) (c j) ∧
      CacheOK q entry t ∧ Frozen entry t ∧ Retained s t ∧
      Heap.Update s t j 1 ∧ Store h t (bump c j) := by
  have count : 2 ≤ h.count := by cases h <;> decide
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  have lo : 2 ≤ j := by omega
  have e := physicalEntry a leaf hi pc ptr room ready fr tab degree
  obtain ⟨u,t,leg,r,ct,ft,keep,next⟩ := a.slots.tip lo room (tipParams leaf hi).1
    (by unfold frameNumber; omega) e fr cache
  have update := Heap.menu_update small e r
  exact ⟨u,t,leg,r,ct,ft,keep,update,a.save lo hi room update next⟩
end

end Alias29.U2752.LogCap.OwnerWalk

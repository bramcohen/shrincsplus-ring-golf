import SignLogCapWalkPool2752
import SignLogCapWalkTip2752
import SignLogCapChildExtend2752

/-! The twin store can change the word at offset 24 of any earlier
record in this row. It misses the child links at offset 16 of every
occupied slot. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.OwnerTip (w search_found)
open Signer.OwnerMenu (Entry Result args)
open LogHeads.Bucket.Site.ChildInsert (Layout Retained CacheOK Frozen)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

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
    (e : Entry s p f (L.base i) (c i)) (frozen : Frozen entry s)
    (act : (args s f (L.base i) (c i)).owner.toNat < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s) :
    ∃ u t, Leg q s t 49 (7*c i+1838) ∧ Result q s u t p f (L.base i) (c i) ∧
      CacheOK q entry t ∧ Frozen entry t ∧ Retained s t ∧
      Slots (AtDepth L (LogHeads.Bucket.Site.ChildInsert.Layout.bump c i) depth) t := by
  obtain ⟨u,t,leg,_,_,halves,r,ok,keep,silent⟩ := Signer.OwnerMenu.menuPrice e frozen act cache
  have span := L.range lo room
  have pos : (w (L.slot i (c i))).toNat = L.slot i (c i) := by
    rw [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨u,t,leg,r,ok,r.frozen e frozen,keep,
    a.bumpAt keep lo room pos (fun _ used => tipPair lo room limit e r used)
      ((r.frozen e frozen 4376 (.inl (by decide))).trans (frozen 4376 (.inl (by decide))).symm) ?_⟩
  rw [leaf,ChildrenAt]
  apply r.liveTip e (by rw [r.frozen e frozen 4376 (.inl (by decide))]; exact act)
  intro j hj
  rw [silent.flags _ (halves j hj).2.1]
  exact (halves j hj).2.2

#print axioms apartFlag
#print axioms tipPair
#print axioms Slots.tip
end Alias29.U2752.LogCap.OwnerWalk

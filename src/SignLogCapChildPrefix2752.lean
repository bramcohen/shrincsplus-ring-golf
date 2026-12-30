import SignLogCapChildWrites2752
import SignLogCapChildTipHeld2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Entry)
open Signer.OwnerTip (w)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure SlotData (P : Word → Prop) (s : MachineState) (d m : Nat)
    (z : Word) (x : RowLabel) : Prop where
  held : Held P s d z
  data : Record s z x
  tag : (TopSeek.label s z).toNat = x.val % m

variable {s t entry : MachineState} {P Q : Word → Prop} {z x : Word}
  {d m i j H : Nat} {y : RowLabel} {h : Hash}

theorem SlotData.move (a : SlotData P s d m x y) (writes : ExtensionMemory s t z)
    (small : (s.getReg .x4).toNat < 0x104000)
    (apart : x.toNat+32 ≤ z.toNat ∨ z.toNat+32 ≤ x.toNat)
    (keep : OccupiedFrame P s t) (inc : ∀ v, P v → Q v)
    (ok : CacheOK h entry t) (choices : Signer.OwnerMenu.Choices entry) (fr : Frozen entry t) :
    SlotData Q t d m x y := by
  have root := a.held.2.1.root
  refine ⟨keepHeld keep inc ok choices fr a.held,?_,?_⟩
  · rw [Record,keep.first _ root,keep.second _ root]
    exact a.data
  · rw [writes.label small a.held.1.basic.1 apart]
    exact a.tag

namespace Layout

def Filled (L : Layout H) (count depth modulus : Nat → Nat) (value : Nat → Nat → RowLabel)
    (s : MachineState) : Prop :=
  ∀ i, 2 ≤ i → ∀ j, j < count i →
    SlotData (L.used count) s (depth i) (modulus i) (w (L.slot i j)) (value i j)

variable {L : Layout H} {count depth modulus : Nat → Nat} {value : Nat → Nat → RowLabel}

theorem Filled.extend (a : L.Filled count depth modulus value s)
    (hi : 2 ≤ i) (room : count i < L.cap i)
    (pos : z.toNat = L.slot i (count i)) (writes : ExtensionMemory s t z)
    (small : (s.getReg .x4).toNat < 0x104000)
    (keep : OccupiedFrame (L.used count) s t)
    (ok : CacheOK h entry t) (choices : Signer.OwnerMenu.Choices entry) (fr : Frozen entry t)
    (fresh : SlotData (L.used (bump count i)) t (depth i) (modulus i) z (value i (count i))) :
    L.Filled (bump count i) depth modulus value t := by
  intro k hk r hr
  by_cases old : r < count k
  · have slot := a k hk r old
    exact slot.move writes small (L.margins hi room pos _ slot.held.2.1.root)
      keep (L.used_bump i) ok choices fr
  · have eq : k = i := by
      by_contra ne
      simp only [bump,if_neg ne,Nat.add_zero] at hr
      exact old hr
    subst k
    have last : r = count i := by simp [bump] at hr; omega
    subst r
    have addr : w (L.slot i (count i)) = z := by
      rw [← pos,w,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [addr]
    exact fresh

end Layout
end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

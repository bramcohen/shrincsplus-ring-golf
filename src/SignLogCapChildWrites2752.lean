import SignLogCapPairSharp2752
import SignLogCapChildDeep2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Entry)
open Signer.OwnerTip (w)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def ExtensionMemory (s t : MachineState) (slot : Word) : Prop :=
  ∀ z : Word, 0x100000 ≤ z.toNat → z ≠ s.getReg .x4 →
    z.toNat < slot.toNat ∨ slot.toNat+32 ≤ z.toNat → t.getMem z = s.getMem z

variable {s t u : MachineState} {p x : Word} {f a n m : Nat}
  {q : Hash} {v : BitVec 256} {tw : Option Nat}

theorem tipWrites (e : Signer.OwnerMenu.Entry s p f a n)
    (r : Signer.OwnerMenu.Result q s u t p f a n) (zero : t.getReg .x26 = 0) :
    ExtensionMemory s t (w (a+32*n)) := by
  intro z lo ne gap
  have bound := e.list_hi
  rw [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at gap
  apply r.frame z (e.outside z lo) _ gap
  · intro j found
    have conflict := r.twins
    rw [found,Signer.OwnerTip.flag,zero] at conflict
    exact False.elim ((by decide : (0 : Word) ≠ 1) conflict)
  · intro eq
    apply ne
    rw [e.ptr,← eq,w,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem deepWrites (r : LogHeap.Logical.Stored s t v n m tw)
    (zero : t.getReg .x26 = 0) : ExtensionMemory s t (TopHash.slot s) := by
  intro z lo ne gap
  apply r.keep _ (by omega) ne gap
  intro i found
  have conflict := r.veto
  rw [found,zero] at conflict
  exact False.elim ((by decide : (0 : Word) ≠ 1) conflict)

theorem ExtensionMemory.frames (a : ExtensionMemory s t p) (slot : Entry p)
    (z : Word) (lo : 0x100000 ≤ z.toNat) (hi : z.toNat < 0x104000)
    (ne : z ≠ s.getReg .x4) : t.getMem z = s.getMem z :=
  a z lo ne (.inl (hi.trans_le slot.1))

theorem ExtensionMemory.old (a : ExtensionMemory s t p)
    (small : (s.getReg .x4).toNat < 0x104000) (valid : Entry x)
    (sep : x.toNat+32 ≤ p.toNat ∨ p.toNat+32 ≤ x.toNat)
    (off : Word) (lt : off.toNat < 32) : t.getMem (x+off) = s.getMem (x+off) := by
  unfold Entry at valid
  have pos := BitVec.toNat_add_of_lt (show x.toNat + off.toNat < 2^64 by omega)
  exact a _ (by omega) (by intro eq; rw [eq] at pos; omega) (by omega)

theorem ExtensionMemory.label (a : ExtensionMemory s t p)
    (small : (s.getReg .x4).toNat < 0x104000) (valid : Entry x)
    (sep : x.toNat+32 ≤ p.toNat ∨ p.toNat+32 ≤ x.toNat) :
    TopSeek.label t x = TopSeek.label s x := by
  unfold TopSeek.label TopSeek.word
  rw [a.old small valid sep _ (by decide)]

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

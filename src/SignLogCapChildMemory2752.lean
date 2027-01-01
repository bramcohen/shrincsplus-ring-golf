import SignLogCapChildMatched2752
import SignLogCapChildExtend2752
import SignLogCapChildControl2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Entry)
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure PairMemory (s t : MachineState) : Prop where
  valid : Entry (TopHash.slot s)
  mem : ∀ z : Word, (z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat) →
    (z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat+32 ≤ z.toNat) → t.getMem z = s.getMem z

variable {s t u entry : MachineState} {a : BitVec 256} {n m : Nat} {P : Word → Prop}

theorem pairMemory (fresh : HT3.Matched.Fresh s u a n m) (mem : t.mem = u.mem)
    (valid : Entry (TopHash.slot s)) : PairMemory s t := by
  obtain ⟨v,data,pos,out⟩ := fresh.saved
  refine ⟨valid,?_⟩
  intro z hp hs
  have eq : t.getMem z = u.getMem z := by unfold MachineState.getMem; rw [mem]
  exact eq.trans ((out.mem z (by rw [pos]; exact hs)).trans (data.mem z hp))

theorem PairMemory.silent (same : PairMemory s t) : Silent s t := by
  have lo := same.valid.1
  apply Silent.outside
  intro z low high
  exact same.mem z (by omega) (by omega)

theorem PairMemory.frozen (same : PairMemory s t) (fr : Frozen entry s) : Frozen entry t := by
  have lo := same.valid.1
  have hi := same.valid.2.1
  intro z hz
  exact (same.mem z (by omega) (by omega)).trans (fr z hz)

private theorem controlRange {z : Word} (hz : controlAddr z) :
    z.toNat < 0x1928 ∨ (0x28200 ≤ z.toNat ∧ z.toNat < 0x40000) ∨
    (0x70000 ≤ z.toNat ∧ z.toNat < 0x80000) ∨ 0xff6000 ≤ z.toNat ∨
    z.toNat = 0x100000 ∨ z.toNat = 0x100010 := by
  rcases hz with h|h|h|h|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · decide
  · decide

theorem PairMemory.controls (same : PairMemory s t) : ControlMemory s t := by
  have lo := same.valid.1
  have hi := same.valid.2.1
  intro z hz
  have rangeCtrl := controlRange hz
  apply same.mem <;> omega

theorem PairMemory.occupied (same : PairMemory s t)
    (prior : ∀ x, P x → Entry x ∧ (x.toNat+32 ≤ (TopHash.slot s).toNat ∨
      (TopHash.slot s).toNat+32 ≤ x.toNat)) : OccupiedFrame P s t := by
  have mem (x : Word) (hx : P x) (i : Word) (hi : i.toNat ≤ 16) :
      t.getMem (x+i) = s.getMem (x+i) := by
    obtain ⟨valid,sep⟩ := prior x hx
    unfold Entry at valid
    have pos := BitVec.toNat_add_of_lt (show x.toNat + i.toNat < 2^64 by omega)
    exact same.mem _ (by omega) (by omega)
  refine ⟨same.frozen (entry := s) (fun _ _ => rfl) 4376 (.inl (by decide)),same.silent.keep,?_,fun x hx => mem x hx 8 (by decide),fun x hx => mem x hx 16 (by decide)⟩
  intro x hx
  simpa only [add_zero] using mem x hx 0 (by decide)

theorem tipControls {p : Word} {q : Hash} {f base : Nat}
    (r : Signer.OwnerMenu.Result q s u t p f base n) (e : Signer.OwnerMenu.Entry s p f base n) :
    ControlMemory s t := by
  intro z hz
  have lo := e.frame_lo
  have sep := e.apart
  have start := e.list_lo
  have stop := e.list_hi
  have own := e.owner
  have rangeCtrl := controlRange hz
  apply r.frame
  · unfold Signer.OwnerMenu.Outside Signer.MenuMiss.Safe Signer.MenuMiss.menu
    omega
  · omega
  · omega
  · intro i eq
    have range := Signer.OwnerTip.search_found eq
    omega

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

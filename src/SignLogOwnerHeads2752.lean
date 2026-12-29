import SignLogHeadClear2752
import SignOwnerInventory
import SignSaltMenus

/-! Apply the shared indexed head clear to the owner frame table.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads (Valid Cleared field slot)
open TopSeek (word)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {h : Height} {s t : MachineState} {c : Nat → Nat} {i n : Nat}

def headPtr (s : MachineState) (i : Nat) := word s (framePtr i) 8

theorem Bounds.head_range (b : Bounds h s i n) :
    0x104000 ≤ (headPtr s i).toNat ∧ (headPtr s i).toNat ≤ 0x800000 ∧
      (headPtr s i).toNat % 8 = 0 := by
  change 0x104000 ≤ limitAt s i ∧ limitAt s i ≤ 0x800000 ∧ limitAt s i % 8 = 0
  obtain ⟨_,_,eq,_⟩ := b.capacity
  have low := b.low
  have high := b.high
  have align := b.align
  omega

theorem Bounds.head_valid (b : Bounds h s i n) : Valid (headPtr s i) := by
  obtain ⟨_,hi,align⟩ := b.head_range
  apply LogHeads.valid align
  unfold MEMORY_BYTES
  omega

theorem Inventory.head_layout (inv : Inventory h s c) (root : s.getReg .x6 = 0x101040) :
    LogHeads.Layout s (headPtr s 2) (headPtr s 3) := by
  have size : 1 < h.count := by cases h <;> decide
  have ptr : field s (s.getReg .x6) 16 = 0x101080 := by
    rw [root]
    exact (inv.cells 1 le_rfl (by omega)).inner size
  refine ⟨by rw [root]; decide,by rw [root]; decide,?_,?_,?_,?_,?_,
    (inv.cells 2 (by decide) (by omega)).head_valid,
    (inv.cells 3 (by decide) (by omega)).head_valid⟩
  all_goals rw [ptr] <;> first | rfl | decide

theorem Bounds.slot_range (b : Bounds h s i n) (j : Nat) (hj : j < 64) :
    0x104000 ≤ (slot (headPtr s i) j).toNat ∧ (slot (headPtr s i) j).toNat < 0x800200 := by
  obtain ⟨lo,hi,_⟩ := b.head_range
  simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Inventory.after_clear (inv : Inventory h s c)
    (out : Cleared (headPtr s 2) (headPtr s 3) 64 s t) :
    Inventory h t c ∧ Attached.Route.OwnerInputs s t := by
  have size : 1 < h.count := by cases h <;> decide
  have mem (x : Word) (hx : x.toNat < 0x104000 ∨ 0x800200 ≤ x.toNat) :
      t.getMem x = s.getMem x := by
    apply out.other
    intro j hj
    have l := (inv.cells 2 (by decide) (by omega)).slot_range j hj
    have r := (inv.cells 3 (by decide) (by omega)).slot_range j hj
    constructor <;> intro e <;> rw [e] at hx <;> omega
  have head := mem (framePtr 1) (by decide)
  have update : Update s t 1 0 := by
    refine ⟨by decide,?_,?_,fun x _ _ _ _ => mem x (by omega)⟩
    · rw [TopSeek.first,TopSeek.first,head]
    · rw [endAt,endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
        BitVec.add_zero,head,Nat.mul_zero,Nat.add_zero]
  have eq : bump c 1 0 = c := by funext j; simp [bump]
  refine ⟨?_,fun x hx => mem x (by omega)⟩
  rw [← eq]
  exact inv.move update (by simpa using (inv.cells 1 le_rfl (by omega)).size)

theorem Inventory.clear_heads {im : Image} (inv : Inventory h s c)
    (atCode : CodeAt im 0x3be8 LogHeads.code) (pc : s.pc = 0x3be8)
    (root : s.getReg .x6 = 0x101040) :
    ∃ t, Steps im s 390 390 t ∧ Cleared (headPtr s 2) (headPtr s 3) 64 s t ∧
      Inventory h t c ∧ Attached.Route.OwnerInputs s t ∧
      RegsPreserved LogHeads.changed s t ∧ t.getReg .x26 = 0 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 := by
  obtain ⟨t,run,out,regs,flag,back,_⟩ := LogHeads.clear atCode pc (inv.head_layout root)
  obtain ⟨next,keep⟩ := inv.after_clear out
  exact ⟨t,run,out,next,keep,regs,flag,back⟩

#print axioms Inventory.after_clear
#print axioms Inventory.clear_heads
#print axioms Bounds.head_range
#print axioms Bounds.head_valid
#print axioms Inventory.head_layout
#print axioms Bounds.slot_range
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap

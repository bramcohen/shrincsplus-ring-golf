import SignOwnerInventory

/-! Derive the actual matched-table preconditions for a nonroot,
nonfull inner frame. The insertion advances just this list's END,
even when the twin scan marks an earlier record. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
variable {a : BitVec 256} {b : Word}

theorem slot_eq (ptr : s.getReg .x4 = framePtr j) :
    (TopHash.slot s).toNat = endAt s j := by
  rw [endAt,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero,
    TopHash.slot,ptr]
  rfl

theorem start_eq (ptr : s.getReg .x4 = framePtr j) :
    (TopHash.start s).toNat = beginAt s j := by
  rw [TopHash.start,ptr]
  rfl

private theorem span (hi : j < 128) : TopHash.Span (framePtr j) 64 :=
  ⟨by rw [frame_nat hi]; omega,(frame_span hi).2,(frame_span hi).1⟩

theorem Inventory.table (v : Inventory h s c) (lo : 1 < j) (hi : j < h.count)
    (ptr : s.getReg .x4 = framePtr j) (room : endAt s j < limitAt s j) :
    ∃ m, HT3.Matched.Table s (c j) m := by
  have size := width h
  have f := v.cells j (by omega) (by omega)
  have low := f.low
  have high := f.high
  have count := f.count
  have align := f.align
  have slot := slot_eq ptr
  have start := start_eq ptr
  have parent : TopHash.parent s = framePtr (j/2) := by
    rw [TopHash.parent,ptr]
    exact f.parent
  have avail := f.room room
  have x := frame_nat (j := j) (by omega)
  have y := frame_nat (j := j/2) (by omega)
  obtain ⟨m,fit,eq⟩ := v.moduli (j/2) (by omega) (by omega)
  refine ⟨m,⟨?_,?_,?_,?_,?_⟩,?_,by omega,by omega,fit,?_⟩
  · rw [ptr]; exact span (by omega)
  · rw [parent]; exact span (by omega)
  · constructor <;> try unfold MEMORY_BYTES
    all_goals omega
  · rw [ptr]; omega
  · rw [parent]; omega
  · rw [ptr]; omega
  · rw [TopHash.modulus,parent]
    exact eq

/-- The preserved interval covers the walk control block, every
other frame, and all saved STEP/CUR words. -/
theorem insert_keep (v : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (ptr : s.getReg .x4 = framePtr j) (room : endAt s j < limitAt s j)
    (table : HT3.Matched.Table s (c j) m) (out : OwnerMatched.Inserted b i s t a (c j) m)
    (x : Word) (away : x.toNat < 0x2000 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x104000) ∨
      0x800000 ≤ x.toNat) (ne : x ≠ framePtr j) : t.getMem x = s.getMem x := by
  have f := v.cells j lo hi
  have low := f.low
  have high := f.high
  have slot := slot_eq ptr
  have start := start_eq ptr
  have avail := f.room room
  apply OwnerLoop.beyond table out _ (by omega) (by rw [ptr]; exact ne)
  omega

theorem insert_update (v : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (ptr : s.getReg .x4 = framePtr j) (room : endAt s j < limitAt s j)
    (table : HT3.Matched.Table s (c j) m) (out : OwnerMatched.Inserted b i s t a (c j) m) :
    Update s t j 1 := by
  have width := width h
  have next := (out.regs .x4 (by decide)).trans ptr
  refine ⟨by omega,?_,?_,fun x low high ne _ =>
    insert_keep v lo hi ptr room table out x (by omega) ne⟩
  · have start := out.startEq
    rw [TopHash.start,TopHash.start,next,ptr] at start
    exact start
  · rw [← slot_eq next,← slot_eq ptr,out.endEq]

#print axioms Inventory.table
#print axioms insert_update
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap

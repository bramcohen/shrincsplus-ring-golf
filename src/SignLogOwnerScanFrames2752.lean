import SignLogOwnerPairedScan2752
import SignLogOwnerInventory2752

/-! Transfer paired live records through the root cursor store.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Heap (PairedInventory)
open PathWire (Occupied words)
open Alias29.U2752.LogHeads.Scan (cur)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t u v : MachineState} {h : Height} {c : Nat → Nat} {xs : List Word}

def OffCursor (s u : MachineState) : Prop :=
  ∀ x : Word, x ≠ 0x101058 → u.getMem x = s.getMem x

theorem off_store {w : BitVec 32} (root : s.getReg .x4 = 0x101040)
    (mem : u.mem = (t.setWord32 (cur s) w).mem) : OffCursor t u := by
  intro x ne
  have eq : u.getMem x = (t.setWord32 (cur s) w).getMem x := congrFun mem x
  rw [eq,WordMem.setWord32_eq,cur,root]
  exact MachineState.getMem_setMem_ne (by intro e; apply ne; first | exact e | exact e.symm)

theorem Scanned.off (run : Scanned s t u v xs) (root : s.getReg .x4 = 0x101040) :
    OffCursor s u ∧ OffCursor t v := by
  cases xs with
  | nil =>
    obtain ⟨l,r⟩ := run.empty rfl
    exact ⟨fun x _ => congrFun l x,fun x _ => congrFun r x⟩
  | cons x xs =>
    obtain ⟨_,_,l,r⟩ := run.next x xs rfl
    exact ⟨off_store root l,off_store root r⟩

theorem OffCursor.start (a : OffCursor s u) (i : Nat) (hi : i < 128) :
    TopSeek.first u (framePtr i) = TopSeek.first s (framePtr i) := by
  have ne : framePtr i ≠ 0x101058 := by
    intro eq
    have n := Lazy.frame_nat hi
    rw [eq,show (0x101058 : Word).toNat = 0x101058 from rfl] at n
    omega
  rw [TopSeek.first,TopSeek.first,a _ ne]

theorem off_frames (l : OffCursor s u) (r : OffCursor t v)
    (f : PairedInventory h c s t) : PairedInventory h c u v := by
  have width := Heap.width h
  have live (x : Word) (used : Occupied h c u x) : Occupied h c s x := by
    obtain ⟨i,j,lo,hi,lt,eq⟩ := used
    rw [Lazy.record,l.start i (by omega)] at eq
    exact ⟨i,j,lo,hi,lt,eq⟩
  have away (x : Word) (used : Occupied h c s x) :
      x ≠ 0x101058 ∧ x+8 ≠ 0x101058 ∧ x+16 ≠ 0x101058 := by
    have low := (used.entry f.left).1
    have high := (used.entry f.left).2.1
    have z : (0x101058 : Word).toNat = 0x101058 := rfl
    have eight : (8 : Word).toNat = 8 := rfl
    have sixteen : (16 : Word).toNat = 16 := rfl
    refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [← eq] at z <;>
      (try rw [BitVec.toNat_add_of_lt (by omega)] at z) <;> omega
  refine ⟨f.left.same (j := 1) le_rfl (by omega) l,
    f.right.same (j := 1) le_rfl (by omega) r,?_,?_,?_⟩
  · intro i lo hi
    rw [r.start i (by omega),l.start i (by omega),f.starts i lo hi]
  · intro x used
    obtain ⟨a,b,_⟩ := away x (live x used)
    rw [words,words,r _ a,r _ b,l _ a,l _ b]
    exact f.live.label x (live x used)
  · intro x used
    have ne := (away x (live x used)).2.2
    rw [r _ ne,l _ ne]
    exact f.live.child x (live x used)

theorem Scanned.frames (run : Scanned s t u v xs) (root : s.getReg .x4 = 0x101040)
    (f : PairedInventory h c s t) : PairedInventory h c u v :=
  off_frames (run.off root).1 (run.off root).2 f

#print axioms off_frames
#print axioms off_store
#print axioms Scanned.off
#print axioms OffCursor.start
#print axioms Scanned.frames
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

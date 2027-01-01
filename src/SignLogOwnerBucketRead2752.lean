import SignLogOwnerEmptyChains2752
import SignLogOwnerScanTail2752

/-! Address the shared tables from both indexed instructions.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain pointer parent bucket)
open Alias29.U2752.LogHeads.Scan (firstSlot selected saved label)
open Heap (Bounds headPtr)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s : MachineState} {h : Height} {n j : Nat} {k : Fin 128}
  {q : Word} {xs : List Word}

theorem cell_address (s : MachineState) (hj : j < 128) (k : Fin 128) :
    pointer s (framePtr j + 8) + (BitVec.ofNat 64 k.val <<< (2 : Nat)) =
      cells (headPtr s j) k := by
  have addr : pointer s (framePtr j + 8) = headPtr s j :=
    (TopSeek.word_eq_getWord32 (Lazy.frame_span hj).1 s 8).symm
  rw [addr,cells,cell]
  apply congrArg (headPtr s j + ·)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

theorem index_at (b : Bounds h s j n) (child : j = 2 ∨ j = 3)
    (pc : s.pc = 0x3c54) (node : s.getReg .x4 = framePtr j)
    (root : s.getReg .x6 = framePtr 1) (index : s.getReg .x16 = BitVec.ofNat 64 k.val)
    (chain : Chain s (cells (headPtr s j) k) xs q) : Indexed s xs q := by
  have hj : j < 128 := by omega
  have span := Lazy.frame_span hj
  refine ⟨pc,?_,?_,?_,?_⟩
  · rw [node]
    exact span.load 20 (by decide) (by decide)
  · rw [node]
    exact span.load 8 (by decide) (by decide)
  · rw [parent,node,root]
    have eq : j/2 = 1 := by omega
    exact (TopSeek.word_eq_getWord32 span.1 s 20).symm.trans
      (b.parent.trans (congrArg framePtr eq))
  · rw [bucket,node,index,cell_address s hj k]
    exact chain

theorem scan_at (hj : j < 128) (node : s.getReg .x8 = framePtr j)
    (start : Alias29.U2752.LogHeads.Scan.saved s = 0) (tag : label s = BitVec.ofNat 64 k.val)
    (chain : Chain s (cells (headPtr s j) k) xs q) :
    Chain s (selected s) xs q := by
  rw [selected,if_pos start,firstSlot,node,tag,cell_address s hj k]
  exact chain

#print axioms cell_address
#print axioms index_at
#print axioms scan_at
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

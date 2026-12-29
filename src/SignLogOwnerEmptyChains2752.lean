import SignLogOwnerSearchPair2752
import SignLogOwnerBuckets2752

/-! Turn the doubleword clears into paired empty 32-bit buckets.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.LogHeads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
def cell (p : Word) (k : Nat) := p + BitVec.ofNat 64 (4*k)

theorem cleared_cell {s : MachineState} {p : Word} {k : Nat}
    (hi : p.toNat ≤ 0x800000) (align : p.toNat % 8 = 0)
    (hk : k < 128) (zero : s.getMem (slot p (k/2)) = 0) :
    accessValid (cell p k) 4 = true ∧ s.getWord32 (cell p k) = 0 := by
  have num : (cell p k).toNat = p.toNat + 4*k := by
    rw [cell,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have base : alignToDword (cell p k) = slot p (k/2) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,num,slot,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (show p.toNat + 8*(k/2) < 2^64 by omega)]
    omega
  constructor
  · apply accessValid_of_nat <;> rw [num] <;> (try unfold MEMORY_BYTES) <;> omega
  · rw [WordMem.getWord32_eq,base,zero]
    have bound := WordMem.byteOffset_lt_8 (cell p k)
    rcases show byteOffset (cell p k) / 4 = 0 ∨ byteOffset (cell p k) / 4 = 1 by omega with a|a
    all_goals rw [a]; rfl

def cells (p : Word) (i : Fin 128) : Word := cell p i.val

theorem distinct_cells {p : Word} (_hi : p.toNat ≤ 0x800000) (i j : Fin 128)
    (ne : i ≠ j) : cells p i ≠ cells p j := by
  intro eq
  apply ne
  apply Fin.ext
  have same := congrArg BitVec.toNat eq
  simp only [cells,cell,BitVec.toNat_add,BitVec.toNat_ofNat] at same
  omega

theorem empty_chain {s : MachineState} {p : Word} (hi : p.toNat ≤ 0x800000)
    (align : p.toNat % 8 = 0) (zero : ∀ i, i < 64 → s.getMem (slot p i) = 0)
    (k : Fin 128) : Append.Chain s (cells p k) [] (cells p k) := by
  obtain ⟨valid,read⟩ := cleared_cell hi align k.isLt (zero (k.val/2) (by omega))
  exact .nil valid (by unfold Append.pointer cells; rw [read]; rfl)

#print axioms cleared_cell
#print axioms distinct_cells
#print axioms empty_chain
end Alias29.U2752.LogHeads

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Owner.Heap (headPtr)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows (Buckets)
open Alias29.U2752.LogHeads (cells empty_chain distinct_cells)
set_option autoImplicit false

theorem InitialPair.buckets {d : Height} {u v : MachineState} (a : InitialPair d u v)
    (j : Nat) (hj : j = 2 ∨ j = 3) :
    Buckets u v (cells (headPtr u j)) (fun _ => []) (cells (headPtr u j)) := by
  have size : 1 < d.count := by cases d <;> decide
  have lo : 1 ≤ j := by omega
  have hi : j < 2*d.count := by omega
  obtain ⟨_,bound,align⟩ := (a.frames.left.cells j lo hi).head_range
  refine ⟨empty_chain bound align (fun i h => (a.heads j hj i h).1),?_,distinct_cells bound⟩
  apply empty_chain bound align
  intro i h
  rw [← a.limits j lo hi]
  exact (a.heads j hj i h).2

#print axioms InitialPair.buckets
end Alias29.U2752.SignerLog.Scan.TargetStages

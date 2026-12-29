import Top2752ScanFinishedGap
import Top2752ScanUseStep

/-! Facts used by a parent about a finished child. The node describes
all records, while COMPLETE counts the prefix before fresh insertions
and the output list contains the pointers retained by the filter. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

variable {s t : MachineState} {i j : Nat} {v : NodeB} {H H' : Heap}

structure FinishedFrame (s : MachineState) (i : Nat) (v : NodeB) : Prop where
  kid : Kid s i v.es (if 412 ≤ i then tipLR else joinLR i)
    (if 412 ≤ i then 5 else 2 * capacity i) v.use
  complete : compOf s i = (lists i).toNat + 32 * v.done
  bound : v.done ≤ min (capacity i) v.es.length
  filled : 412 ≤ i → v.done = 5

def FinishedFrames (s : MachineState) (H : Heap) (j : Nat) : Prop :=
  ∀ i, j < i → i < 824 → FinishedFrame s i (H i)

theorem FinishedFrames.empty (s : MachineState) (H : Heap) : FinishedFrames s H 823 :=
  fun _ above hi => False.elim (by omega)

/-- The aligned load containing an output pointer is at or above the
child's list, including when the pointer occupies the high half. -/
private theorem pointer_kept (hi : i < 824)
    (same : ∀ p : Word, (lists i).toNat ≤ p.toNat → t.getMem p = s.getMem p)
    (k : Nat) (lt : k < capacity i) :
    TopBatch.read t (outAt i + 4 * k) = TopBatch.read s (outAt i + 4 * k) := by
  obtain ⟨_, al, _, hi', _⟩ := out_facts i hi
  have base := out_eq i hi
  apply read_keep (by omega) (by omega)
  apply same
  rw [TopBatch.small (by omega)]
  omega

/-- The two physical regions needed by a finished frame are its own
header and the list and output storage from its first slot onward. -/
theorem FinishedFrame.keep (h : FinishedFrame s i v) (hi : i < 824)
    (frame : ∀ off : Nat, off + 8 ≤ 64 →
      t.getMem (frameAt i off) = s.getMem (frameAt i off))
    (same : ∀ p : Word, (lists i).toNat ≤ p.toNat → t.getMem p = s.getMem p) :
    FinishedFrame t i v := by
  refine ⟨h.kid.keep ?_ (frame 48 (by decide))
      (fun k lt => pointer_kept hi same k (lt_of_lt_of_le lt h.kid.size)), ?_, h.bound, h.filled⟩
  · rintro p (rfl | rfl | ⟨k, hk, n, hn, rfl⟩)
    · exact frame 0 (by decide)
    · exact frame 24 (by decide)
    apply same
    have cap := h.kid.cap
    have wide := wideL i hi
    rw [slot_nat (by omega) (by omega)]
    omega
  · rw [compOf, half, frame 40 (by decide)]
    exact h.complete

/-- Move the descending boundary one step. A lower frame only needs
to leave later headers and memory above its own output untouched. -/
theorem FinishedFrames.advance (prev : FinishedFrames s H j)
    (here : FinishedFrame t j (H' j)) (other : ∀ i, j < i → i < 824 → H' i = H i)
    (frame : ∀ i, j < i → i < 824 → ∀ off : Nat, off + 8 ≤ 64 →
      t.getMem (frameAt i off) = s.getMem (frameAt i off))
    (after : ∀ p : Word, outAt j + 4 * capacity j ≤ p.toNat → t.getMem p = s.getMem p) :
    FinishedFrames t H' (j - 1) := by
  intro i above hi
  by_cases eq : i = j
  · subst i; exact here
  have lt : j < i := by omega
  rw [other i lt hi]
  have gap := out_before_lists lt hi
  exact (prev i lt hi).keep hi (frame i lt hi) (fun p hp => after p (by omega))

#print axioms FinishedFrames.empty
#print axioms FinishedFrame.keep
#print axioms FinishedFrames.advance
end Alias29.U2752.Top.Mem

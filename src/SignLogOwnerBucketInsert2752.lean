import SignLogOwnerFreshLink2752

/-! Use the actual END address and the two zero links to advance a
paired bucket table. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogHeads (cells)
open Alias29.U2752.LogHeads.Append (Accept pointer)
open Heap (Bounds headPtr endAt limitAt)
open Lazy (record)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t u v : MachineState} {h : Height} {n j : Nat} {k : Fin 128}
  {ends : Fin 128 → Word} {items : Fin 128 → List Word}

theorem Buckets.accepted (b : Buckets s t (cells (headPtr s j)) items ends)
    (bounds : Bounds h s j n) (room : endAt s j < limitAt s j)
    (used : ∀ i, ∀ x ∈ items i, ∃ r, r < n ∧ x = record s j r)
    (addr : s.getReg .x8 = record s j n)
    (left : pointer s (s.getReg .x8+28) = 0) (right : pointer t (t.getReg .x8+28) = 0)
    (a : Candidates s t (items k)) (out : Appended s t u v (ends k) (items k))
    (ok : Accept s (items k) 256) :
    Buckets u v (cells (headPtr s j))
      (fun i => if i = k then items k ++ [s.getReg .x8] else items i)
      (fun i => if i = k then s.getReg .x8+28 else ends i) := by
  have fresh (i : Fin 128) : ends i ≠ s.getReg .x8+28 := by
    rw [addr]
    exact link_fresh bounds room i (b.left i) (used i)
  have entry := next_entry bounds room
  rw [← addr] at entry
  refine b.insert out a (pending_link entry (fresh k) left) ?_ ok fresh
  rw [a.address] at right ⊢
  exact pending_link entry (fresh k) right

#print axioms Buckets.accepted
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

import SignLogOwnerSlots2752
import SignPathPointers

/-! Compare only physical cells used on the final owner path.
See SignLogOwnerSlots2752.md. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Lower (children)
open Stores.OwnerOffer (Entry Pair regs)
open OwnerPath (top chosen sibling)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

structure OwnerCells (k : Fin 4) (r : ℕ) (s t : MachineState) : Prop where
  left : t.getReg .x17 = s.getReg .x17
  right : t.getReg .x18 = s.getReg .x18
  link : ∀ j, j < top (owner k) →
    t.getMem (chosen r (j+1) (observed k r s) + 16) =
      s.getMem (chosen r (j+1) (observed k r s) + 16)
  payload : ∀ j, j ≤ top (owner k) →
    words t (sibling r j (observed k r s)) = words s (sibling r j (observed k r s))

variable {s t : MachineState} {k : Fin 4} {r : ℕ}

theorem OwnerCells.pairs (c : OwnerCells k r s t) :
    observed k r t = observed k r s := by
  have eq (i : ℕ) (hi : i ≤ top (owner k)) : follow k r t i = follow k r s i := by
    induction i with
    | zero => simp only [follow,c.left,c.right]
    | succ i ih =>
      let j := top (owner k) - (i+1)
      have hj : j < top (owner k) := by unfold j; omega
      have atBit : top (owner k) - i = j+1 := by unfold j; omega
      have here : follow k r s i = observed k r s (j+1) := by
        rw [observed,show top (owner k) - (j+1) = i by omega]
      rw [follow,follow,ih (by omega),here,atBit]
      change children t (chosen r (j+1) (observed k r s)) =
        children s (chosen r (j+1) (observed k r s))
      simp only [children,c.link j hj]
  funext j
  exact eq _ (Nat.sub_le (top (owner k)) j)

theorem OwnerCells.linked (c : OwnerCells k r s t) (links : Linked k r s) : Linked k r t := by
  unfold Linked
  rw [c.pairs]
  exact links

theorem OwnerCells.pair (c : OwnerCells k r s t) (pair : Pair (regs s)) : Pair (regs t) := by
  change Entry (t.getReg .x17) ∧ Entry (t.getReg .x18)
  rw [c.left,c.right]
  exact pair

theorem OwnerCells.nodes (c : OwnerCells k r s t) (q : ℕ) (_ : q ≤ top (owner k)) :
    ownerNode k r (observed k r t) t q = ownerNode k r (observed k r s) s q := by
  rw [c.pairs]
  exact c.payload _ (Nat.sub_le _ q)

#print axioms OwnerCells.pairs
#print axioms OwnerCells.linked
#print axioms OwnerCells.pair
#print axioms OwnerCells.nodes
end Alias29.U2752.Signer.Scan.PathWire

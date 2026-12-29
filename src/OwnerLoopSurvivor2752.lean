import OwnerLoopBatchLinks2752
import SignRouteBatchLists

/-! Classify the child pointers of a record actually printed by the
filter. A zero twin flag by itself does not identify an allocation. -/

namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items survivors w)
open Signer.Scan.Lower (children)
open Signer.Scan.Attached.Route.LowerCall.Batch (allocated survivor_mem)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {b x : Word} {r : Nat} {s t : MachineState} {g : HT3.Loop.Layout}
  {p m blocks cycles : Nat} {ys : Items} {q : Hash}

theorem Batch.survivor_children (batch : Batch q b r g p m s t ys blocks cycles)
    (trace : ChildTrace g s t g.r blocks) (mem : x.toNat ∈ survivors ys) :
    (∃ k < g.r, x.toNat = g.a+32*k ∧ children t x = children s x) ∨
    (∃ k, g.r ≤ k ∧ k < g.r+blocks ∧ x.toNat = g.a+32*k ∧ FromLists g s (children t x)) := by
  obtain ⟨_,_,_,run,_⟩ := batch.trace
  have slots := allocated run le_rfl (fun _ h => by cases h)
  obtain ⟨k,lt,pos⟩ := slots _ (survivor_mem mem)
  have addr : w (g.a+32*k) = x := by rw [← pos]; simp [w]
  rcases Nat.lt_or_ge k g.r with old|fresh
  · exact .inl ⟨k,old,pos,by rw [← addr]; exact trace.previous k old⟩
  exact .inr ⟨k,fresh,lt,pos,by rw [← addr]; exact trace.fresh k fresh lt⟩

#print axioms Batch.survivor_children

end Alias29.U2752.OwnerLoop

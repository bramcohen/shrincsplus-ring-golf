import HT3LoopFull2752
import SignRouteMemory

/-! A full batch preserves the memory function outside the packet,
frame and output pools, including keys that no instruction may write. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items)
open Signer.Scan.Attached.Route.LowerCall.Batch (InMemory steps_outside hash_outside mem_of_halves)
set_option maxRecDepth 8500
set_option maxHeartbeats 1500000

variable {im : Image} {b : Word} {s t u : MachineState} {g : Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost}

theorem History.outside (tr : History im b g p m n s xs t ys c)
    (q : Word) (out : ¬ InMemory q) : t.getMem q = s.getMem q := by
  induction tr with
  | finish _ _ _ run _ => exact steps_outside run out
  | turn _ _ run _ _ ih => exact ih.trans (steps_outside run out)
  | insert _ _ _ call a reply _ _ _ ih =>
    exact ((ih.trans (steps_outside reply out)).trans
      (hash_outside call.valid a out)).trans (steps_outside call.prep out)

theorem Batch.outside (batch : Batch im b g p m s t ys c)
    (q : Word) (out : ¬ InMemory q) : t.getMem q = s.getMem q := by
  obtain ⟨_,_,st,tr,_⟩ := batch.trace
  exact (tr.outside q out).trans (steps_outside st out)

/-- The aligned case uses the two preserved halves. For every other key
use instruction validity along the actual trace. -/
theorem Batch.memory (batch : Batch im b g p m s t ys c) (h : Bounds g p m)
    (q : Word) (pkt : q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat)
    (frame : q.toNat < g.f ∨ g.f+64 ≤ q.toNat)
    (away : q.toNat < g.a ∨ g.d+4*g.cap ≤ q.toNat) :
    t.getMem q = s.getMem q := by
  by_cases ok : InMemory q
  · have := h.aligned.1
    have := h.aligned.2
    refine mem_of_halves ok ?_ ?_
    all_goals
      obtain ⟨al,hi⟩ := ok
      exact batch.unchanged _ ⟨by omega,by omega⟩ (by omega) (by omega)
        (by omega) (by omega) (by omega)
  exact batch.outside q ok

#print axioms History.outside
#print axioms Batch.outside
#print axioms Batch.memory
end Alias29.U2752.HT3.Loop

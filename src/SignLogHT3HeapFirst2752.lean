import SignLogCapMeterFirst2752

namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle)
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (loc)
set_option autoImplicit false

variable {im : Image} {b : Word}
theorem root_indexed (c : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) (T : Leaves)
    {s : MachineState} {x : Half}
    (init : HalfIndexed 1 rootShapes.1 rootShapes.2 x)
    (a : At (TopCombine.loc b 141) T 1 rootShapes.1 rootShapes.2 false s x) :
    SimRun im s (fillP 1 (nextP T rootShapes.1) (nextP T rootShapes.2)
        (rootShapes.1.cap + rootShapes.2.cap) x >>= fun y => pure (decide1 y.2)) rootBound
      (fun t o _ => RootOut b T s t o ∧ Extra t o) := by
  exact (root_metered c rc T init a).conseq le_rfl (fun _ _ _ h _ => h.1)

theorem first_indexed (c : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) (T : Leaves)
    {s : MachineState}
    (a : At (TopCombine.loc b 141) T 1 rootShapes.1 rootShapes.2 false s
      ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩) :
    SimRun im s (firstPass T) rootBound (fun t o _ => RootOut b T s t o ∧ Extra t o) :=
  (first_metered c rc T a).conseq le_rfl (fun _ _ _ h _ => h.1)

#print axioms root_indexed
#print axioms first_indexed
end Alias29.U2752.Top.Mem.SignerHeap

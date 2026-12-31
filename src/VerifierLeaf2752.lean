import VerifierLeafDispatch
import VerifierLeafReduce
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Ends src)
open LeafDispatch (Answer Ports Block)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1450000
open OracleComp
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open LeafDispatch (ordinary)
variable {s u v : MachineState} {l : Fin 4} {xs : Ends} {k : Fin 4} {sig : Wire.Sig2752 k}
 {p : Packet}
def residual (l : Fin 4) := 34 + (ordinary l + 14)
theorem Entry.segment (e : Entry s u l xs) (fields : FixedWire.Fields u sig) :
  Segment image (fun z => ∃ a, Done s u z l a) u (candidate.leaf l) (residual l) := by
 refine .steps e.steps ((e.ready fields).segment.bind (b' := 0) (o' := 14) ?_)
 rintro t ⟨a,out⟩
 obtain ⟨st,done⟩ := e.finish out
 exact .steps st (.next ⟨a,done⟩)
#print axioms Entry.segment
end Alias29.U2752.Verifier.Leaf

import SignLogA5LeafGroupsTrace2752

namespace Alias29.U2752.Signer.HT3Marks.Ordered
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.FieldTree
open Alias29.Images.Tree (seed128)
open Uniform2752.Asked (calls calls_bind calls_pure)
open HT3.Launch.Group (CallTrace)
open LeafMark (Mode)
open HT3Coeff (coefs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {s t : MachineState} {g i k : Nat} {h : Hash} {sk : SecretKey}

theorem builderCalls (q : LeafAll.Returned .sign h (seed128 sk) s t) :
    CallTrace .sign h s t (LeafAll.treeSteps .sign) (calls h (Top.leaves sk)) := by
  obtain ⟨u,setup,groups⟩ := q.trace
  rw [← (LeafAll.tree_prices .sign).1]
  exact (CallTrace.steps setup).trans (groupsTrace groups [])

#print axioms builderCalls
end Alias29.U2752.Signer.HT3Marks.Ordered

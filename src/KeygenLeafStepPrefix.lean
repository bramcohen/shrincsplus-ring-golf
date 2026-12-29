import HT3KeygenSimStep
import HT3CoeffFrame
import KeygenLeafBodyEarlier

/-! Statement and proofs; built by the lead before landing.

One branchwise keygen leaf step keeps every earlier exported triple, with the same body and exact price. -/
namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark LeafAll Signer.HT3Coeff
open Signer.HT3Marks (Triple)
set_option autoImplicit false

theorem leafStep_prefix {s : MachineState} {g j X : Nat}
    (entry : LeafAll.Entry .keygen s g j) (hj : j < LeafMark.size g) (table : Table s g X)
    (bound : 12*g+j < 412) (ts : Nat → Node × Node × Node)
    (old : ∀ i, i < 12*g+j → Triple s i (ts i)) :
    SimRun Image2752.image s
      (Top.leafMarks (12*g+j) (coefsOf (digits g) X)) (leafSteps .keygen g j)
      (fun t lf c => Body s t g j lf ∧ c = cost g j ∧ ∀ i, i < 12*g+j → Triple t i (ts i)) := by
  refine (leafStep entry hj table).conseq le_rfl ?_
  rintro t lf c ⟨b, hc⟩ _
  exact ⟨b, hc, fun i hi => earlier_triple (old i hi) b.earlier hi (by omega)⟩

#print axioms leafStep_prefix
end Alias29.U2752.Keygen.LeafSim

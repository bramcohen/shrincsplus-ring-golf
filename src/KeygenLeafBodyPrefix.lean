import HT3LeafSimBody
import HT3CoeffFrame
import KeygenLeafBodyEarlier

/-! Statement and proofs; built by the lead before landing.

The branchwise keygen leaf body carries every earlier exported triple and adds the current one. -/
namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
open Signer.HT3Coeff (Earlier earlier_triple)
open Signer.HT3Marks (Triple)
set_option autoImplicit false

theorem Body.prefix {s t : MachineState} {g j : Nat} {lf : Top.Leaf}
    {ts : Nat → Node × Node × Node}
    (b : Body s t g j lf) (bound : 12*g+j < 412)
    (old : ∀ i, i < 12*g+j → Triple s i (ts i))
    (cur : ts (12*g+j) = Top.triple lf) :
    ∀ i, i < 12*g+j+1 → Triple t i (ts i) := by
  intro i hi
  rcases Nat.lt_or_ge i (12*g+j) with lt | ge
  · exact earlier_triple (old i lt) b.earlier lt (by omega)
  · have eq : i = 12*g+j := by omega
    subst eq
    rw [cur]
    exact b.triple

#print axioms Body.prefix
end Alias29.U2752.Keygen.LeafSim

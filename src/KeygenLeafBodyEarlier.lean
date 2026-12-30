import HT3LeafSimBody
import HT3CoeffFrame

/-! Statement and proofs; built by the lead before landing.

The branchwise keygen leaf body leaves every word below the current triple unchanged. -/
namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
open Signer.HT3Coeff (Earlier)
set_option autoImplicit false

theorem Body.earlier {s t : MachineState} {g j : Nat} {lf : Top.Leaf}
    (b : Body s t g j lf) : Earlier s t (12*g+j) := by
  intro p lo hi
  apply b.frame
  unfold LeafAll.OutsideLeaf LeafAll.OutsideLoop Outside
  exact ⟨⟨⟨by omega,by simp⟩,by omega⟩,.inl hi⟩

#print axioms Body.earlier
end Alias29.U2752.Keygen.LeafSim

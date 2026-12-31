import TopReturn2752
import Top2752KeygenTie
import SignSelectedSetup

/-! Statement and proofs; built by the lead before landing.

The machine's pair of two-word nodes is the narrowing of the chosen pair of tokens. -/
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem chosen_pair_narrow (s : MachineState) :
    TopCall.pair s = KeygenTie.narrow (Signer.Scan.chosenPair s) := by
  unfold TopCall.pair TopCall.node KeygenTie.narrow Signer.Scan.chosenPair Signer.TopTokens.child
  refine Prod.ext ?_ ?_ <;> dsimp only <;>
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

#print axioms chosen_pair_narrow
end Alias29.U2752

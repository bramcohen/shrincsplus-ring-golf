import VerifyDigestInput
namespace Alias29.U2752.VerifyDigest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest.SaltWire
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
variable {im : Image} {z s : MachineState} {r : Salt} {input : Input size .verify}
 {k c : ℕ}
theorem Ready.execute (ready : Ready im input r s) (pre : Steps im z k c s) (h : Hash) :
  let a := h (msg r input.1)
  let u := after s a
  Post input s a u ∧ ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel + 18 + k) z) =
   (evalWithAnswerFn h (Riscv.execute im fuel u)).charge (c + 147) 1 := by
 refine ⟨ready.post _, ?_⟩
 intro fuel
 rw [pre.execute (fuel + 18), evalWithAnswerFn_map, show fuel + 18 = fuel + 1 + 17 from rfl,
  ready.call.execute, charge_charge]
 rfl
#print axioms Ready.execute
end Alias29.U2752.VerifyDigest

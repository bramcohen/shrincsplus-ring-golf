import SignLogHT3LeafLift2752
import SignLogHT3LeafWalk2752
import HT3Coeff2752

/-! See SignLogHT3LeafSeek2752. Retain the endpoint, bound and ordered
call list of the very same legacy execution. -/
namespace Alias29.U2752.SignerLog.LeafSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.Tree (seed128)
open Uniform2752.Asked (calls)
open HT3Return (Path topCut)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

variable {s t : MachineState} {h : Hash} {sk : SecretKey}

theorem body (stay : Stay Signer.image h s 31165283)
    (r : LeafMark.Runs .sign h s t 31165283 88986548 380723)
    (out : LeafAll.Returned .sign h (seed128 sk) s t) :
    Path h topCut s t 31165283 (calls h (Top.leaves sk)) ∧
    FixedSegment image h (Eq t) s 380723 88986548 := by
  have e : evalWithAnswerFn h (Riscv.execute Signer.image 31165283 s) =
      ⟨.unfinished,t,88986548,380723⟩ := by
    have ex := r 0
    rw [Nat.zero_add] at ex
    exact ex
  have tr := transport stay
  dsimp only at tr
  rw [e] at tr
  rw [← leaf_trace r out]
  exact tr rfl

theorem triples_at (out : LeafAll.Returned .sign h (seed128 sk) s t) (i : Nat) (hi : i < 412) :
    Signer.HT3Marks.Triple t i ((Top.triples (evalWithAnswerFn h (Top.leaves sk))).getD i default) := by
  have lt : i < (evalWithAnswerFn h (Top.leaves sk)).length := by
    rw [(Top.leaves_shape h sk).1]
    exact hi
  apply Signer.HT3Coeff.triple_get lt
  rw [Signer.HT3Coeff.leaf_eq h sk hi]
  exact (Signer.HT3Coeff.returned out hi).triple

#print axioms body
#print axioms triples_at
end Alias29.U2752.SignerLog.LeafSeek

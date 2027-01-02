import SignLogHT3SliceEntry2752
import SignLogHT3LeafWalk2752
import HT3Coeff2752

set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace Alias29.U2752.SignerLog.LeafSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open HT3Return (Path topCut)
section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Asked (calls calls_bind calls_pure)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
def Good (im : Image) (s : MachineState) :=
  fetch image s = fetch im s ∧ s.pc ≠ 0x1010 ∧ ¬ topCut s

def Stay (im : Image) (h : Hash) (s : MachineState) (k : Nat) :=
  ∀ j < k, Good im (evalWithAnswerFn h (Riscv.execute im j s)).state

variable {im : Image} {s t : MachineState} {h : Hash} {k : Nat} {i : Instruction}

private theorem stay_hash (stay : Stay im h s (k+1))
    (op : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
    (valid : hashArgumentsValid s = true) :
    Stay im h (writeHash s (h (hashInput s))) k := by
  intro j hj
  have a := stay (j+1) (Nat.succ_lt_succ hj)
  rw [execute_hash j op mode valid,evalWithAnswerFn_bind,evalWithAnswerFn_map] at a
  exact a

private theorem stay_step (stay : Stay im h s (k+1))
    (op : fetch im s = some i) (step : ordinaryStep s i = some t) :
    Stay im h t k := by
  intro j hj
  have a := stay (j+1) (Nat.succ_lt_succ hj)
  rw [execute_ordinary j op step,evalWithAnswerFn_map] at a
  exact a

theorem transport (stay : Stay im h s k) :
    let r := evalWithAnswerFn h (Riscv.execute im k s)
    r.exit = .unfinished →
      Path h topCut s r.state k (calls h (Riscv.execute im k s)) ∧
      FixedSegment image h (Eq r.state) s r.compressions r.cycles := by
  induction k generalizing s with
  | zero => intro _ _; exact ⟨⟨.refl,.refl,.refl⟩,.next rfl⟩
  | succ k ih =>
    have good : Good im s := stay 0 (Nat.zero_lt_succ _)
    obtain ⟨same,away,go⟩ := good
    dsimp only
    rw [Riscv.execute]
    split
    · intro e; contradiction
    next op =>
      split
      next ok =>
        obtain ⟨mode,valid⟩ : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true := by simpa using ok
        simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,calls_bind,calls_pure,List.append_nil]
        intro e
        obtain ⟨tail,price⟩ := ih (stay_hash stay op mode valid) e
        have f := same.trans op
        refine ⟨⟨.hash away f mode valid tail.live,?_,?_⟩,?_⟩
        · rw [Nat.add_comm k 1]
          exact (Prefix.hash go f mode valid).trans tail.observed
        · rw [Nat.add_comm k 1]
          exact (TracePrefix.hash go f mode valid).trans tail.trace
        · exact (FixedSegment.hash f mode valid price).weaken le_rfl (Nat.le_add_left _ _)
      · split
        · intro e
          change (if _ then Exit.success else Exit.failure) = .unfinished at e
          split at e <;> contradiction
        · intro e; contradiction
    next i _ op =>
      split
      · intro e; contradiction
      next t step =>
        simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,calls_bind,calls_pure,List.append_nil]
        intro e
        obtain ⟨tail,price⟩ := ih (stay_step stay op step) e
        have f := same.trans op
        refine ⟨⟨.step away f step tail.live,?_,?_⟩,?_⟩
        · rw [Nat.add_comm k 1]
          exact (Prefix.ordinary go f step).trans tail.observed
        · rw [Nat.add_comm k 1]
          exact (TracePrefix.ordinary go f step).trans tail.trace
        · simp only [Execution.charge,Nat.zero_add]
          exact .steps (.step f step (.refl t)) price
end
section
open Alias29.Images.Tree (seed128)
open Uniform2752.Asked (calls)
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
end
#print axioms body
#print axioms triples_at
end Alias29.U2752.SignerLog.LeafSeek

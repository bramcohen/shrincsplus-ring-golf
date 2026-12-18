import Alias29SignRun
namespace Alias29.Images.Startup
open OracleComp OracleSpec ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
noncomputable section
set_option maxRecDepth 3200
set_option maxHeartbeats 115000

def result (e : Execution) : RunResult Loop.Sig := ⟨output e,e.cycles,e.compressions⟩
theorem byExecution (oracle : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn oracle (candidate.run .sign (sk,msg)) =
      result (evalWithAnswerFn oracle (Riscv.execute Sign.image CYCLE_LIMIT
        (initialState candidate .sign (sk,msg)))) := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind]
  rfl

theorem due {e : Execution} {a : Option Loop.Sig} {b c : Nat} (h : agreement e a b c) :
    (result e).output = a ∧ (result e).compressions = b ∧ c ≤ (result e).compressions ∧
    (result e).compressions ≤ 491160+2^26+26*7431667 ∧
    (result e).cycles ≤ 130*(result e).compressions + 104772528 + 118*2^26 + 26*992066495 ∧
    (result e).cycles < CYCLE_LIMIT := by
  obtain ⟨hv,hc,hq,hb,hy,hl⟩ := h
  rw [← hc] at hq hb hy
  exact ⟨hv,hc,hq,hb,hy,hl⟩

variable {A : Type} {d : Plan A} {top : A → MachineState → Prop} {P : A → BitVec 256 → Loop.Guard}
theorem run {sk : SecretKey} {msg : Message}
    (h : Links d (initialState candidate .sign (sk,msg)) top P) (oracle : Hash) :
    let actual := evalWithAnswerFn oracle (candidate.run .sign (sk,msg))
    let ideal := d.program (initialState candidate .sign (sk,msg))
    actual.output = evalWithAnswerFn oracle ideal ∧
    actual.compressions = compBlocks oracle ideal ∧
    hashCalls oracle ideal ≤ actual.compressions ∧ actual.compressions ≤ 491160+2^26+26*7431667 ∧
    actual.cycles ≤ 130*actual.compressions + 104772528 + 118*2^26 + 26*992066495 ∧
    actual.cycles < CYCLE_LIMIT := by
  rw [byExecution]
  exact due ((execute (valid sk msg) h).eval oracle)
#print axioms run
end
end Alias29.Images.Startup

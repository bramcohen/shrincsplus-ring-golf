import Alias29SignPhysical

/-! UNTESTED. The strict cycle limit of the candidate sign run under the existing `Links` premise:
the last conjunct of `Startup.run`, which `due` takes from `agreement`, projected out so a
termination assembly can cite it directly. No new premise and no duplication of `due`. -/

namespace Alias29.Images.Startup
open OracleComp OracleSpec ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme

theorem candidate_sign_cycles_lt {A : Type} {d : Plan A} {top : A → MachineState → Prop}
    {P : A → BitVec 256 → Loop.Guard} {sk : SecretKey} {msg : Message}
    (h : Links d (initialState candidate .sign (sk, msg)) top P) (oracle : Hash) :
    (evalWithAnswerFn oracle (candidate.run .sign (sk, msg))).cycles < CYCLE_LIMIT :=
  (run h oracle).2.2.2.2.2

#print axioms candidate_sign_cycles_lt
end Alias29.Images.Startup

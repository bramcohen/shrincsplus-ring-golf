import SignLogCapMomentNativeQueryTrace2752
import SignLogCapMomentSharedNativeReplay2752

/-! The actual signer footprint supplies the timed trace's domain premise. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Asked (calls)
set_option autoImplicit false
noncomputable section

theorem shared_timed_query_trace_complete {D : Finset Query} {S : Finset D}
    (sk : SecretKey) (m : Message) (v : S → BitVec 256)
    (z : Unread S → BitVec 256) (done : images2752.Termination)
    (cover : FreshCut.Covered (D := D) sk m)
    (a : ℕ) (t : MachineState) (qs : List Query)
    (opened : runOpen sub sk (m, mergeCyl S v z) a)
    (tape : TimedCalls (hashOf ((m, mergeCyl S v z) : Sample D)) image
      (runState sub sk (m, mergeCyl S v z) a) t qs) :
    let h := hashOf ((m, mergeCyl S v z) : Sample D)
    let start := runState sub sk (m, mergeCyl S v z) a
    ∃ (n : ℕ) (order : List (Unread S × Query)) (known : KnownAnswers),
      ((evalWithAnswerFn h (execute image n start)).exit = .unfinished ∧
        (evalWithAnswerFn h (execute image n start)).state = t) ∧
      calls h (execute image n start) = qs ∧
      CausalOrdinalTrace (execute image n start) (fun _ q => some q) z
        (cylinderKnown S v) order known ∧
      nextUnread known (execute image n start) = none ∧
      order.map (fun p => p.1.val.val) =
        freshRequests h (cylinderKnown S v) qs ∧
      order.length ≤ qs.length := by
  intro h start
  have domain : ∀ q ∈ qs, q ∈ D :=
    native_timed_queries_in_domain sk m (mergeCyl S v z) done cover opened tape
  exact timed_query_trace_complete m v z image start t qs tape domain

#print axioms shared_timed_query_trace_complete
end
end Alias29.U2752.LogCap.Price

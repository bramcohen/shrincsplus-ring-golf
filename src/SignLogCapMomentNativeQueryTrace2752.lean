import SignLogCapMomentCylinderExhaust2752
import SignLogCapMomentTimedCallsCore2752

/-! Exhaust the first reads of an actual timed native segment. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
noncomputable section

theorem timed_query_trace_complete {D : Finset Query} {S : Finset D}
    (m : Message) (v : S → BitVec 256) (z : Unread S → BitVec 256)
    (im : Image) (s t : MachineState) (qs : List Query)
    (tape : TimedCalls (hashOf ((m, mergeCyl S v z) : Sample D)) im s t qs)
    (domain : ∀ q ∈ qs, q ∈ D) :
    let h := hashOf ((m, mergeCyl S v z) : Sample D)
    ∃ (n : ℕ) (order : List (Unread S × Query)) (known : KnownAnswers),
      ((evalWithAnswerFn h (execute im n s)).exit = .unfinished ∧
        (evalWithAnswerFn h (execute im n s)).state = t) ∧
      Uniform2752.Asked.calls h (execute im n s) = qs ∧
      CausalOrdinalTrace (execute im n s) (fun _ q => some q) z
        (cylinderKnown S v) order known ∧
      nextUnread known (execute im n s) = none ∧
      order.map (fun p => p.1.val.val) =
        freshRequests h (cylinderKnown S v) qs ∧
      order.length ≤ qs.length := by
  intro h
  obtain ⟨n,atEnd,reads⟩ := tape
  have empty : Uniform2752.Asked.calls h (execute im 0 t) = [] := rfl
  have callsEq : Uniform2752.Asked.calls h (execute im n s) = qs := by
    have eq0 := reads 0
    simpa only [Nat.zero_add,empty,List.append_nil] using eq0
  have covered : ∀ q ∈ Uniform2752.Asked.calls h (execute im n s), q ∈ D := by
    intro q member
    rw [callsEq] at member
    exact domain q member
  obtain ⟨order,known,trace,done,projection,bound⟩ :=
    cylinder_query_trace_complete m v z (execute im n s) covered
  refine ⟨n,order,known,atEnd,callsEq,trace,done,?_,?_⟩
  · simpa only [callsEq] using projection
  · simpa only [callsEq] using bound

#print axioms timed_query_trace_complete
end
end Alias29.U2752.LogCap.Price

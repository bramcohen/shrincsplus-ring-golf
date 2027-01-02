import SignLogCapMomentTotalPacketSite2752
import SignLogCapMomentNativeQueryTrace2752
import SignLogCapMomentNativeQueryDomain2752

/-! Exhaust a timed native segment with completed and auxiliary packet sites. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (image sub)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Shortage (Ans)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical (Inputs)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Uniform2752.Digest (Place)
open Uniform2752.Asked (calls)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (model number)
set_option autoImplicit false
noncomputable section

theorem timed_total_installed_trace_complete {D : Finset Query} {S : Finset D}
    (m : Message) (v : S → BitVec 256) (z : Unread S → BitVec 256)
    (im : Image) (s t : MachineState) (qs : List Query)
    (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (tape : TimedCalls (hashOf ((m, mergeCyl S v z) : Sample D)) im s t qs)
    (domain : ∀ q ∈ qs, q ∈ D) :
    let h := hashOf ((m, mergeCyl S v z) : Sample D)
    ∃ (n : ℕ) (order : List (Unread S ×
        ((Fin (model (layerNumber l) (number (layerNumber l))).T ⊕ Index) ⊕ Query)))
      (known : KnownAnswers),
      ((evalWithAnswerFn h (execute im n s)).exit = .unfinished ∧
        (evalWithAnswerFn h (execute im n s)).state = t) ∧
      calls h (execute im n s) = qs ∧
      CausalOrdinalTrace (execute im n s)
        (fun _ q => totalInstalledPacketSite l I p words q) z
        (cylinderKnown S v) order known ∧
      nextUnread known (execute im n s) = none ∧
      order.map (fun item => item.1.val.val) =
        freshRequests h (cylinderKnown S v) qs ∧
      order.length ≤ qs.length := by
  intro h
  obtain ⟨n,atEnd,reads⟩ := tape
  have empty : calls h (execute im 0 t) = [] := rfl
  have callsEq : calls h (execute im n s) = qs := by
    have eq0 := reads 0
    simpa only [Nat.zero_add,empty,List.append_nil] using eq0
  have covered : ∀ q ∈ calls h (execute im n s), q ∈ D := by
    intro q member
    rw [callsEq] at member
    exact domain q member
  obtain ⟨order,known,trace,done,projection,bound⟩ :=
    cylinder_total_installed_trace_complete m v z (execute im n s)
      l I p words covered
  refine ⟨n,order,known,atEnd,callsEq,trace,done,?_,?_⟩
  · simpa only [callsEq] using projection
  · simpa only [callsEq] using bound

theorem shared_timed_total_installed_trace_complete {D : Finset Query} {S : Finset D}
    (sk : SecretKey) (m : Message) (v : S → BitVec 256)
    (z : Unread S → BitVec 256) (done : images2752.Termination)
    (cover : FreshCut.Covered (D := D) sk m)
    (a : ℕ) (t : MachineState) (qs : List Query)
    (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (opened : runOpen sub sk (m, mergeCyl S v z) a)
    (tape : TimedCalls (hashOf ((m, mergeCyl S v z) : Sample D)) image
      (runState sub sk (m, mergeCyl S v z) a) t qs) :
    let h := hashOf ((m, mergeCyl S v z) : Sample D)
    let start := runState sub sk (m, mergeCyl S v z) a
    ∃ (n : ℕ) (order : List (Unread S ×
        ((Fin (model (layerNumber l) (number (layerNumber l))).T ⊕ Index) ⊕ Query)))
      (known : KnownAnswers),
      ((evalWithAnswerFn h (execute image n start)).exit = .unfinished ∧
        (evalWithAnswerFn h (execute image n start)).state = t) ∧
      calls h (execute image n start) = qs ∧
      CausalOrdinalTrace (execute image n start)
        (fun _ q => totalInstalledPacketSite l I p words q) z
        (cylinderKnown S v) order known ∧
      nextUnread known (execute image n start) = none ∧
      order.map (fun item => item.1.val.val) =
        freshRequests h (cylinderKnown S v) qs ∧
      order.length ≤ qs.length := by
  intro h start
  have domain : ∀ q ∈ qs, q ∈ D :=
    native_timed_queries_in_domain sk m (mergeCyl S v z) done cover opened tape
  exact timed_total_installed_trace_complete m v z image start t qs
    l I p words tape domain

#print axioms timed_total_installed_trace_complete
#print axioms shared_timed_total_installed_trace_complete
end
end Alias29.U2752.LogCap.Price

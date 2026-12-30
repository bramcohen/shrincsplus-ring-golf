import ReaderMeasureProposal2752
import ReaderMeasurePrefix2752

/-! The proposed placement and every read guard replay on the original trace.
See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage OracleComp
open Uniform2752.Reader.Program (queryList queryList_cons)
open Alias29.U2752.Coupled (fillFree)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

theorem same_reads {β : Type} (p : OracleComp HashSpec β) {h g : Query → Ans}
    (same : ∀ q ∈ queryList h p, h q = g q) :
    queryList h p = queryList g p := by
  induction p using OracleComp.inductionOn with
  | pure b => rfl
  | query_bind q f ih =>
    rw [queryList_cons] at same
    have head := same q (by simp)
    rw [queryList_cons,queryList_cons,← head]
    exact congrArg (List.cons q) (ih (h q) fun a ha => same a (List.mem_cons_of_mem _ ha))

namespace Proposal
variable {D : Finset Query} (p : OracleComp HashSpec (Proposal D))

def input (x : D → Ans) := fillFree (N := D) (fun _ => 0) x
def report (x : D → Ans) := evalWithAnswerFn (input x) p
def trace (x : D → Ans) := queryList (input x) p
def route (x : D → Ans) := (report p x).send (trace p x)

theorem stable (x y : D → Ans) (keep : ∀ d, route p x d = none → y d = x d) :
    route p y = route p x ∧ (report p y).free = (report p x).free := by
  have eq : ∀ q ∈ queryList (input x) p, input x q = input y q := by
    intro q hq
    unfold input
    by_cases e : q ∈ D
    · simp only [fillFree,dif_pos e]
      exact (keep ⟨q,e⟩ ((report p x).observed (trace p x) _ hq)).symm
    · simp [fillFree,e]
  have result : report p x = report p y := Owner.replay p eq
  have reads : trace p x = trace p y := same_reads p eq
  rw [route,route,result,reads] <;> exact ⟨rfl,rfl⟩

#print axioms stable
end Proposal
#print axioms same_reads
end
end Uniform2752.Reader.Prep.Measure

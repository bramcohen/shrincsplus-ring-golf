import Uniform2752AskedReads
import Uniform2752KeyTreeSep

/-! The paid path receives its digest as input. A trace bound under
each fixed hash need not imply QAll because inconsistent replies
to the same query can reach other branches.

Keep allowed queries and answer each other query locally with zero.
Structural induction gives QAll on the new tree and identifies the
result with the original program on the projected hash. On an allowed
run the proof also preserves the ordered call list, with no change in
its query count or result. For an address-dependent predicate, transport
replay identities only after proving the two projections agree on the
relevant inputs. -/

namespace Uniform2752.Asked
open ShrincsGolf OracleComp
open Uniform2752.KeyTreeSep (QAll)
attribute [local semireducible] QAll
open scoped Classical
set_option autoImplicit false
noncomputable section
variable {α : Type} (P : Query → Prop)

/-- Answer blocked queries locally, without issuing an oracle call. -/
def restrict (p : OracleComp HashSpec α) : OracleComp HashSpec α :=
  OracleComp.construct (fun a => pure a) (fun q _ next =>
    if P q then (HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= next else next 0) p

theorem restrict_all (p : OracleComp HashSpec α) : QAll P (restrict P p) := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih =>
    change QAll P (if P q then (HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>=
      fun v => restrict P (k v) else restrict P (k 0))
    split
    · exact ⟨by assumption, ih⟩
    · exact ih 0

def projected (h : Hash) : Hash := fun q => if P q then h q else 0

theorem restrict_eval (h : Hash) (p : OracleComp HashSpec α) :
    evalWithAnswerFn h (restrict P p) = evalWithAnswerFn (projected P h) p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change evalWithAnswerFn h (if P q then (HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>=
      fun v => restrict P (k v) else restrict P (k 0)) =
      evalWithAnswerFn (projected P h) (k (projected P h q))
    by_cases ok : P q
    · rw [if_pos ok, show projected P h q = h q by simp [projected, ok]]
      exact ih (h q)
    · rw [if_neg ok, show projected P h q = 0 by simp [projected, ok]]
      exact ih 0

theorem restrict_trace (h : Hash) (p : OracleComp HashSpec α)
    (good : ∀ q ∈ calls h p, P q) :
    evalWithAnswerFn h (restrict P p) = evalWithAnswerFn h p ∧
      calls h (restrict P p) = calls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => exact ⟨rfl, rfl⟩
  | query_bind q k ih =>
    have ok : P q := good q (List.mem_cons_self ..)
    have e : restrict P ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= k) =
        ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun v => restrict P (k v)) :=
      if_pos ok
    rw [e]
    obtain ⟨ev, cs⟩ := ih (h q) (fun r hr => good r (List.mem_cons_of_mem _ hr))
    exact ⟨ev, congrArg (List.cons q) cs⟩
#print axioms restrict_all
#print axioms restrict_eval
#print axioms restrict_trace
end
end Uniform2752.Asked

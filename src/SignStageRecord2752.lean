import SignRowsRun2752
import Uniform2752KeygenLaunch

/-! Save exactly the answers requested during a machine stage.
See docs/reduction/SignAddressStages2752.md. -/
namespace Uniform2752.SignRows
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open Alias29.U2752.KeygenPath (queryTrace)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Record
variable {α β : Type}

/-- The additional state holds the answers seen so far. -/
def run (p : OracleComp HashSpec α) : Hash → OracleComp HashSpec (α × Hash) :=
  OracleComp.construct (fun a g => pure (a,g)) (fun q _ next g =>
    hQuery q >>= fun a => next a (Function.update g q a)) p

theorem value (h : Hash) (p : OracleComp HashSpec α) (g : Hash) :
    (evalWithAnswerFn h (run p g)).1 = evalWithAnswerFn h p := by
  induction p using OracleComp.inductionOn generalizing g with
  | pure a => rfl
  | query_bind q k ih => exact ih (h q) (Function.update g q (h q))

theorem blocks (h : Hash) (p : OracleComp HashSpec α) (g : Hash) :
    compBlocks h (run p g) = compBlocks h p := by
  induction p using OracleComp.inductionOn generalizing g with
  | pure a => rfl
  | query_bind q k ih =>
    exact congrArg (q.blocks + ·) (ih (h q) (Function.update g q (h q)))

theorem within {S : Set Query} {h : Hash} {p : OracleComp HashSpec α}
    (w : Within S h p) (g : Hash) : Within S h (run p g) := by
  induction p using OracleComp.inductionOn generalizing g with
  | pure a => trivial
  | query_bind q k ih =>
    obtain ⟨hq,wk⟩ := (show q ∈ S ∧ Within S h (k (h q)) from w)
    exact show q ∈ S ∧ Within S h (run (k (h q)) (Function.update g q (h q))) from
      ⟨hq,by apply ih (h q); exact wk⟩

theorem saved (h : Hash) (p : OracleComp HashSpec α) (g : Hash) (x : Query)
    (hx : x ∈ queryTrace h p ∨ g x = h x) :
    (evalWithAnswerFn h (run p g)).2 x = h x := by
  induction p using OracleComp.inductionOn generalizing g with
  | pure a =>
    exact hx.resolve_left (show x ∉ ([] : List Query) from List.not_mem_nil)
  | query_bind q k ih =>
    change x ∈ q :: queryTrace h (k (h q)) ∨ g x = h x at hx
    change (evalWithAnswerFn h (run (k (h q)) (Function.update g q (h q)))).2 x = h x
    apply ih
    by_cases e : x = q
    · subst x
      exact .inr (Function.update_self _ _ _)
    rw [Function.update_of_ne e]
    simpa only [List.mem_cons, e, false_or] using hx

theorem replay (h : Hash) (p : OracleComp HashSpec α) (g : Hash)
    (next : OracleComp HashSpec β)
    (w : Within {q | q ∈ queryTrace h p} h next) :
    evalWithAnswerFn (evalWithAnswerFn h (run p g)).2 next = evalWithAnswerFn h next :=
  (within_agree (g := (evalWithAnswerFn h (run p g)).2)
    (fun q hq => (saved h p g q (.inl hq)).symm) next w).1.symm

end Record
end
end Uniform2752.SignRows

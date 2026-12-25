import HonestQueryExtension

/-! Section 3.2. What a run of a computation under a fixed hash actually asks. The static
footprint contains every branch; the calls of one run contain only the queries on the path that
the answers select. Agreement on those calls fixes the whole run. -/

namespace Uniform2752.Asked
open OracleComp ShrincsGolf
set_option autoImplicit false

/-- Hash calls of `p` under `h`, in order. -/
def calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p

@[simp] theorem calls_pure {α : Type} (h : Hash) (a : α) :
    calls h (pure a : OracleComp HashSpec α) = [] := rfl

theorem calls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    calls h (p >>= f) = calls h p ++ calls h (f (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: calls h (k (h q) >>= f) =
      q :: (calls h (k (h q)) ++ calls h (f (evalWithAnswerFn h (k (h q)))))
    rw [ih (h q)]

/-- Two hashes that agree on the calls of one run give the same result. -/
theorem eval_on_calls {α : Type} (h t : Hash) (p : OracleComp HashSpec α)
    (agree : ∀ q ∈ calls h p, t q = h q) :
    evalWithAnswerFn t p = evalWithAnswerFn h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    have hq : t q = h q := agree q (List.mem_cons_self ..)
    change evalWithAnswerFn t (k (t q)) = evalWithAnswerFn h (k (h q))
    rw [hq]
    exact ih (h q) fun r hr => agree r (List.mem_cons_of_mem _ hr)

#print axioms eval_on_calls
end Uniform2752.Asked

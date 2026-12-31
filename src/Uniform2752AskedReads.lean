import HonestRetryBound
import HonestSignCutoff
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Embedding.Basic
namespace Uniform2752.Asked
open OracleComp ShrincsGolf
set_option autoImplicit false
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
end Uniform2752.Asked

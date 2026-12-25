import Uniform2753Source
import Uniform2753Installed
namespace Uniform2753.Bridge.Tree
open Alias29.Shortage (Ans)
open ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def reference : ∀ i : Fin 3, Source (layout i) (offers (i.val+1)) := by
  refine Fin.cases Levels.first.source ?_
  refine Fin.cases Levels.middle.source ?_
  refine Fin.cases Levels.last.source ?_
  exact fun i => Fin.elim0 i

namespace Source
variable {i : Fin 3} (s : Source (layout i) (offers (i.val+1)))
theorem trace : Run (s.J → Ans) (layout i) s.xs :=
  s.replay (show (s.J → Ans) ≃ Unit × (s.J → Ans) from ⟨fun v => ((),v),Prod.snd,fun _ => rfl,fun _ => rfl⟩)

def physical (e : Uniform2753.Fold.Row.Ranking i.succ)
    (t : ℕ) (ht : t < newCT (i.val+1)) : Physical i (s.J → Ans) s.A :=
  ⟨s.A,s.xs,s.trace,Function.Embedding.refl _,e,t,ht⟩

def parseAll : ((s.J ⊕ s.A) → Ans) ≃ (s.J → Ans) × (s.A → Ans) :=
  Equiv.sumArrowEquivProdArrow _ _ _

theorem checked (e : Uniform2753.Fold.Row.Ranking i.succ) (t : ℕ)
    (ht : t < newCT (i.val+1)) :
    let _ := s.jf
    let _ := s.af
    pr (fun v => (s.physical e t ht).search.failed (s.parseAll v)) ≤
      (Alt131.pL (i.val+1):ℝ) := by
  let _ := s.jf
  let _ := s.af
  exact (pr_equiv s.parseAll (s.physical e t ht).search.failed).le.trans
    (Search.bound _ i.succ.isLt)
#print axioms checked
end Source
#print axioms reference
end
end Uniform2753.Bridge.Tree

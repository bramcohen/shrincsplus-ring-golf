import Alias29ColumnWeave
namespace Alias29.Shortage.Replay
open ShrincsGolf OracleSpec OracleComp OracleComp.EvalDist Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.External.Projection
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Final
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book frame msg
variable {D : Finset Query}
def restrict (D : Finset Query) (h : Hash) : D → Ans := fun j => h j.val
theorem restrict_table (x : D → Ans) : restrict D (table x) = x := funext (table_at x)
theorem restrict_splice (x : D → Ans) (g : Hash) :
    restrict D (splice (table x) g) = weave x g := by
  funext d
  unfold restrict splice stitch weave
  have e := table_at x d
  dsimp only
  rw [e]

variable {γ : Type}
theorem retable (f : (D → Ans) → ProbComp γ) :
    𝒮[tableDraw D >>= f] =
    𝒮[tableDraw D >>= fun x => tableDraw D >>= fun u => f (weave x (table u))] := by
  let k := fun h => f (restrict D h)
  have hk : ∀ h h' : Hash, (∀ q ∈ D, h q = h' q) → 𝒮[k h] = 𝒮[k h'] := by
    intro h h' e
    unfold k
    rw [show restrict D h = restrict D h' from funext (fun d => e d d.property)]
  have e := absorbs_unique (absorbs_tableDraw D) (absorbs_double (absorbs_tableDraw D)) k hk
  change 𝒮[(tableDraw D >>= fun x => pure (table x)) >>= k] =
    𝒮[doubled (tableDraw D >>= fun x => pure (table x)) >>= k] at e
  simpa only [doubled,k,bind_assoc,pure_bind,restrict_table,restrict_splice] using e

open _root_.Alias29.Digest (Answer)
theorem redrawn (f : (D → Ans) → ProbComp γ) (x : D → Ans)
    (dec : BitVec 256 → Option Answer) :
    𝒮[tableDraw D >>= fun u => f (weave x (table u))] =
    𝒮[SF dec >>= fun fib => ST dec >>= fun T =>
      f (weave x (mergeH (table x) fib T))] := by
  let k := fun h => f (restrict D h)
  have hk : ∀ h h' : Hash, (∀ q ∈ D, h q = h' q) → 𝒮[k h] = 𝒮[k h'] := by
    intro h h' e
    unfold k
    rw [show restrict D h = restrict D h' from funext (fun d => e d d.property)]
  have e := adapted (fun _ => dec) D (table x) k hk
  simp only [k,restrict_splice] at e
  refine e.trans ?_
  apply evalSPMF_bind_congr'
  intro fib
  apply evalSPMF_bind_congr'
  intro T
  rw [←restrict_splice,splice_merge]
#print axioms redrawn
#print axioms retable
end
end Alias29.Shortage.Replay

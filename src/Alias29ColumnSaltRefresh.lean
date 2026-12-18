import Alias29ColumnSaltPatchRule
import Alias29ColumnSaltLoop
import Alias29ColumnLiveAgain
import Alias29ColumnLocalAvg
namespace Alias29.Shortage.Replay.Salted
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 150000
set_option maxRecDepth 1800
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book msg frame secretAt
variable {D : Finset Query}
def Contains (D : Finset Query) := ∀ sk m, secretAt sk m ∈ D
variable (ok : Contains D) (sk : SecretKey)
def index (m : Message) : D := ⟨secretAt sk m,ok sk m⟩
theorem validIndex : Function.Injective (index ok sk) := by
  intro m n e
  exact secretInj sk (congrArg Subtype.val e)

def fill (x : D → Ans) (t : Starts) := insertSalts (index ok sk) x t
theorem atIndex (x : D → Ans) (t : Starts) (m : Message) :
    start (fill ok sk x t (index ok sk m)) = t m :=
  reindexInside _ (validIndex ok sk) _ _ _ (allOf_nodup _) _ (mem_allOf _)
theorem away (x : D → Ans) (t : Starts) (j : D) (e : qLow j.val ≠ 2) :
    fill ok sk x t j = x j := by
  apply reindexOther
  intro m _ h
  subst j
  exact e (secretTag _ _)
theorem fill_eq (x : D → Ans) (t : Starts) :
    fill ok sk x t = weave x (table (fill ok sk x t)) := by
  funext j
  by_cases h : qLow j.val = 2
  · simp only [weave,saltFrame,h,ite_true,Option.isSome_some,table_at]
  simp only [weave,plain h,Option.isSome_none,Bool.false_eq_true,if_false]
  exact away ok sk x t j h
theorem fill_law {γ : Type} (f : (D → Ans) → ProbComp γ) :
    𝒮[tableDraw D >>= f] =
    𝒮[tableDraw D >>= fun x => startTable Message >>= fun t => f (fill ok sk x t)] := by
  letI : SampleableType (D → Ans) := tableSampler D
  exact insertLaw (index ok sk) f
#print axioms fill_law
#print axioms atIndex
end
end Alias29.Shortage.Replay.Salted

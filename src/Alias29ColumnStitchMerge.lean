import Alias29ColumnStitchFn
import Alias29ColumnReply
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 95000
set_option maxRecDepth 1400
set_option exponentiation.threshold 10000
attribute [local irreducible] frame msg tab

theorem splice_merge (g h : Hash) (fib : FibTab) (T : DigTab) :
    splice g (mergeH h fib T) = mergeH g fib T :=
  by
    funext q
    cases e : frame q with
    | none =>
      rw [otherReply _ _ _ _ e]
      unfold splice stitch
      rw [e]
      rfl
    | some key =>
      rw [rawReply _ _ _ _ e]
      unfold splice stitch
      rw [e]
      exact rawReply h fib T q e
#print axioms splice_merge
end
end Short2755.Primary.RootGame.Alias29.External.Projection

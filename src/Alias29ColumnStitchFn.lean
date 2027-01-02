import Alias29ColumnSplit
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
noncomputable section
set_option exponentiation.threshold 10000
attribute [local irreducible] frame msg tab
set_option maxHeartbeats 120000
set_option maxRecDepth 1500
section
def stitch {Q A Y : Type} (read : Q → Option A) (g h : Q → Y) (q : Q) :=
  if (read q).isSome then h q else g q

theorem stitch_merge {Q A X Y : Type} (read : Q → Option A) (g h : Q → Y)
    (fib : A × X → Y) (T : A → X) :
    stitch read g (overlay read h fib T) = overlay read g fib T := by
  funext q
  unfold stitch overlay
  cases read q <;> rfl

theorem stitch_left {Q A Y : Type} [DecidableEq Q] (read : Q → Option A) (g h : Q → Y)
    {q : Q} (e : read q = none) (v : Y) :
    Function.update (stitch read g h) q v = stitch read (Function.update g q v) h := by
  funext p
  by_cases d : p = q
  · subst p
    simp [stitch,e]
  · simp only [Function.update_of_ne d,stitch]

theorem stitch_right {Q A Y : Type} [DecidableEq Q] (read : Q → Option A) (g h : Q → Y)
    {q : Q} (e : read q ≠ none) (v : Y) :
    Function.update (stitch read g h) q v = stitch read g (Function.update h q v) := by
  funext p
  by_cases d : p = q
  · subst p
    simp [stitch,e,Option.isSome_iff_ne_none]
  · simp only [Function.update_of_ne d,stitch]

#print axioms stitch_right
end

def splice (g h : Hash) : Hash := @stitch Query (Counter92.Salt × Message) (BitVec 256)
  frame (fun q => g q) (fun q => h q)
#print axioms splice
end
end Short2755.Primary.RootGame.Alias29.External.Projection

import Alias29ColumnDraws
/- Independent tables and private coins, adapted from S2795.RedProjGen and RedProjGame.
Regenerate via alias29_column_projection.py. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

section
variable {Q A X Y : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq X]
def overlay (read : Q → Option A) (g : Q → Y) (fib : A × X → Y) (T : A → X) (q : Q) :=
  match read q with
  | some a => fib (a,T a)
  | none => g q
theorem update_o (read : Q → Option A) (g : Q → Y) (fib : A × X → Y) (T : A → X)
    (q : Q) (h : read q = none) (y : Y) :
    Function.update (overlay read g fib T) q y = overlay read (Function.update g q y) fib T := by
  funext j
  by_cases e : j = q
  · subst j
    simp only [Function.update_self,overlay,h]
  · simp only [Function.update_of_ne e,overlay]
theorem update_i (read : Q → Option A) (g : Q → Y) (fib : A × X → Y) (T : A → X)
    (q : Q) (a : A) (h : ∀ j, read j = some a ↔ q = j) (x : X) (y : Y) :
    Function.update (overlay read g fib T) q y =
      overlay read g (Function.update fib (a,x) y) (Function.update T a x) := by
  funext j
  by_cases e : j = q
  · subst j
    simp only [Function.update_self,overlay,(h q).mpr rfl]
  rw [Function.update_of_ne e]
  unfold overlay
  cases hj : read j with
  | none => rfl
  | some b =>
    have ne : b ≠ a := fun eq => e ((h j).mp (eq ▸ hj)).symm
    simp only [Function.update_of_ne ne,Function.update_of_ne
      (show (b,T b) ≠ (a,x) from fun t => ne (congrArg Prod.fst t))]
end

#print axioms update_i
end Short2755.Primary.RootGame.Alias29.External.Projection

import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticReducedCore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced

def rankRows (L : List RankAtom) (n : ℕ) : List ℕ :=
  (List.range (n+1)).flatMap fun c =>
    (List.range (n+1)).map fun f =>
      if c+f ≤ n then readRanks L c f (2^width n) else 0

theorem book_agree (B C : Book) (p : Pattern) (c f i : ℕ) :
    getK B p c f i = getK C p c f i :=
  (getK_eq B p c f i).trans (getK_eq C p c f i).symm

#print axioms book_agree
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced

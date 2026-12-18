import Alias29FastTerminal
import Alias29ContactsPairTapeMemo
namespace Alias29.PairLite.Tape
theorem fastEndEq (k : ℕ) (i : Bool) (L : List ℕ) (r : ℕ) :
    fastEnd k i L r = chargeInt k i L r := by
  induction L generalizing r with
  | nil => rfl
  | cons j L ih => simp only [fastEnd,canonEq,chargeInt,ih]

theorem fastFinishEq (q : ℕ) : fastFinish q = finish q := by
  funext w f k x y z
  simp only [fastFinish,finish,fastEndEq]
#print axioms fastFinishEq
end Alias29.PairLite.Tape

import Uniform2754PairedLowMixed
import Uniform2754PairedLowCacheEq
import Alias29PairedShareEq
namespace Alias29.PairLite.Tape.P1
open FastRows Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
theorem jointEq (u b q D : ℕ) (B : Rates) :
    jointStep u b q D B = step registered u b q D B := by
  rw [jointStep,memoEq]
  funext w f k x y z
  have high (d : ℕ) : sharing registered u b B false true f k 0 0 d =
      charge registered u b B false true f k 0 0 d :=
    funext (sharingEq registered registered_ok u b B false true f k 0 0 d)
  simp only [step,mixed,canonEq,skipEq,sparseEq,sharingEq registered registered_ok,ite_self,
    price,tailCost,high]
#print axioms jointEq
end Alias29.PairLite.Tape.P1

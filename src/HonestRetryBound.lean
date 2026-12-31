import HonestRetryTape
import RetryBudget
namespace Alias29.SignRetry
open scoped BigOperators
open Short2755.Primary.RootGame.RetryBudget (R D loss)
open Short2755.Primary.RootGame.RetryBudget.Absolute
 (extremal extremal_lower extremal_bounds slots_iff slots_iff_395 ratio)
variable {S A : Type}
inductive RateForm where
 | envelope
 | absolute
variable [Fintype A] (visit : Visit S A)
def retried : Decision S → ℚ
 | .retry _ => 1
 | _ => 0
variable [Nonempty A] {visit : Visit S A} {safe : S → Prop} {fuel slots : Nat}
 {form : RateForm}
omit [Nonempty A] in
end Alias29.SignRetry

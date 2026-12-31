import Alias29HeaderWindow
import Alias29HeaderJoin
import Alias29ContactsMixCounts
namespace Alias29.Header.Price
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
open Short2755.Primary.RootGame.Alias29 (Site)
open Short2755.Primary.RootGame.Alias29.PhysicalRanks (mixZero mixOne mixTwo mixThree)
abbrev ChoiceAt (k : Fin 3) := Fin (16*2^k.val) × Bool × Site
def conditionalBill (k : Fin 3) (j : ℕ) (w : ChoiceAt k) : ℚ :=
 if j ≤ 98 then priceAt k j w.1 w.2.1 w.2.2 else 1
theorem every (k : Fin 3) (j : ℕ) (w : ChoiceAt k) : conditionalBill k j w ≤ debit k j := by
 unfold conditionalBill debit
 split
 · exact joint k j (by assumption) _ _ _ mixZero mixOne mixTwo mixThree
 · exact le_rfl
variable (d : ∀ k : Fin 3, ℕ → ChoiceAt k → ℚ)
def TargetLaw := ∀ k j, (∀ w, 0 ≤ d k j w) ∧ ∑ w, d k j w = 1
end
end Alias29.Header.Price

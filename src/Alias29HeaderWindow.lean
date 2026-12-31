import Alias29HeaderLoad
namespace Alias29.Header.Price
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
def debit (k : Fin 3) (j : ℕ) : ℚ := if j ≤ 98 then raw k j else 1
theorem nonnegD (k : Fin 3) (j : ℕ) : 0 ≤ debit k j := by
 unfold debit;split
 · exact rawNN _ _
 · exact zero_le_one
end
end Alias29.Header.Price

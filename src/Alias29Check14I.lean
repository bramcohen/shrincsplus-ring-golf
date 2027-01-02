import Alias29SizeTest
import Alias29Check14G
namespace Alias29.Integer.Alias29Check14
set_option maxRecDepth 75000
set_option maxHeartbeats 95000000
set_option exponentiation.threshold 1400000
theorem sizeAll : SZ 16 14 10 1 ∧ SZ 16 14 9 2 ∧ SZ 16 14 8 3 ∧ SZ 16 14 7 4 ∧ SZ 16 14 6 5 ∧ SZ 16 14 5 6 ∧ SZ 16 14 4 7 ∧ SZ 16 14 3 8 ∧ SZ 16 14 2 9 ∧ SZ 16 14 1 10 ∧ SZ 32 14 1 10 ∧ SZ 64 14 1 10 :=
  ⟨szOf C1 V1 (by decide +kernel), szOf C2 V2 (by decide +kernel), szOf C3 V3 (by decide +kernel), szOf C4 V4 (by decide +kernel), szOf C5 V5 (by decide +kernel), szOf C6 V6 (by decide +kernel), szOf C7 V7 (by decide +kernel), szOf C8 V8 (by decide +kernel), szOf C9 V9 (by decide +kernel), szOf C10 V10 (by decide +kernel), szOf W32.FH W32.GH (by decide +kernel), szOf W64.FH W64.GH (by decide +kernel)⟩
end Alias29.Integer.Alias29Check14

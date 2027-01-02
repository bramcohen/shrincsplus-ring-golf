import Alias29SizeTest
import Alias29Check18G
namespace Alias29.Integer.Alias29Check18
set_option maxRecDepth 75000
set_option maxHeartbeats 95000000
set_option exponentiation.threshold 1400000
theorem sizeAll : SZ 16 18 10 1 ∧ SZ 16 18 9 2 ∧ SZ 16 18 8 3 ∧ SZ 16 18 7 4 ∧ SZ 16 18 6 5 ∧ SZ 16 18 5 6 ∧ SZ 16 18 4 7 ∧ SZ 16 18 3 8 ∧ SZ 16 18 2 9 ∧ SZ 16 18 1 10 ∧ SZ 32 18 1 10 ∧ SZ 64 18 1 10 :=
  ⟨szOf C1 V1 (by decide +kernel), szOf C2 V2 (by decide +kernel), szOf C3 V3 (by decide +kernel), szOf C4 V4 (by decide +kernel), szOf C5 V5 (by decide +kernel), szOf C6 V6 (by decide +kernel), szOf C7 V7 (by decide +kernel), szOf C8 V8 (by decide +kernel), szOf C9 V9 (by decide +kernel), szOf C10 V10 (by decide +kernel), szOf W32.FH W32.GH (by decide +kernel), szOf W64.FH W64.GH (by decide +kernel)⟩
end Alias29.Integer.Alias29Check18

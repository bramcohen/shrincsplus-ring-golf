import Alias29SizeTest
import Alias29Check16G
namespace Alias29.Integer.Alias29Check16
set_option maxRecDepth 75000
set_option maxHeartbeats 95000000
set_option exponentiation.threshold 1400000
theorem sizeAll : SZ 16 16 10 1 ∧ SZ 16 16 9 2 ∧ SZ 16 16 8 3 ∧ SZ 16 16 7 4 ∧ SZ 16 16 6 5 ∧ SZ 16 16 5 6 ∧ SZ 16 16 4 7 ∧ SZ 16 16 3 8 ∧ SZ 16 16 2 9 ∧ SZ 16 16 1 10 ∧ SZ 32 16 1 10 ∧ SZ 64 16 1 10 :=
  ⟨szOf C1 V1, szOf C2 V2, szOf C3 V3, szOf C4 V4, szOf C5 V5, szOf C6 V6, szOf C7 V7, szOf C8 V8, szOf C9 V9, szOf C10 V10, szOf W32.FH W32.GH, szOf W64.FH W64.GH⟩
end Alias29.Integer.Alias29Check16

import Uniform2754PairedLowRun8B2
namespace Alias29.PairLite.Tape.P1.Compact.Run8B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 8 8 result ≤ 122076069040553093851 * 16^8 := by decide +kernel
theorem at32 : opening 32 8 8 result ≤ 28897089601446604082 * 32^8 := by decide +kernel
theorem at64 : opening 64 8 8 result ≤ 7940904227216025418 * 64^8 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run8B2

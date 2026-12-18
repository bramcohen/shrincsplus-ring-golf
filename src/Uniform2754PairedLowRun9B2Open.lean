import Uniform2754PairedLowRun9B2
namespace Alias29.PairLite.Tape.P1.Compact.Run9B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 9 8 result ≤ 325946827647861056077 * 16^9 := by decide +kernel
theorem at32 : opening 32 9 8 result ≤ 75965713743600042149 * 32^9 := by decide +kernel
theorem at64 : opening 64 9 8 result ≤ 20630613142305512681 * 64^9 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run9B2

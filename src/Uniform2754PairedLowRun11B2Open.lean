import Uniform2754PairedLowRun11B2
namespace Alias29.PairLite.Tape.P1.Compact.Run11B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 11 8 result ≤ 1829151520226718329433 * 16^11 := by decide +kernel
theorem at32 : opening 32 11 8 result ≤ 415341579790836685594 * 32^11 := by decide +kernel
theorem at64 : opening 64 11 8 result ≤ 110819360133013704746 * 64^11 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run11B2

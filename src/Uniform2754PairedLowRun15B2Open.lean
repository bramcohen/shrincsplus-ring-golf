import Uniform2754PairedLowRun15B2
namespace Alias29.PairLite.Tape.P1.Compact.Run15B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 15 8 result ≤ 31259412338731354984516 * 16^15 := by decide +kernel
theorem at32 : opening 32 15 8 result ≤ 6765307123458885638616 * 32^15 := by decide +kernel
theorem at64 : opening 64 15 8 result ≤ 1763671543783178284353 * 64^15 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run15B2

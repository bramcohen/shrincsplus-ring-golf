import Uniform2754PairedLowRun18B2
namespace Alias29.PairLite.Tape.P1.Compact.Run18B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 18 8 result ≤ 189021514716937587785056 * 16^18 := by decide +kernel
theorem at32 : opening 32 18 8 result ≤ 39121110225791391848144 * 32^18 := by decide +kernel
theorem at64 : opening 64 18 8 result ≤ 10059586999653014638613 * 64^18 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run18B2

import Uniform2754PairedLowRun23B2
namespace Alias29.PairLite.Tape.P1.Compact.Run23B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 23 8 result ≤ 2639654191387938388689417 * 16^23 := by decide +kernel
theorem at32 : opening 32 23 8 result ≤ 489203933856576043950502 * 32^23 := by decide +kernel
theorem at64 : opening 64 23 8 result ≤ 123020898730809292234319 * 64^23 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run23B2

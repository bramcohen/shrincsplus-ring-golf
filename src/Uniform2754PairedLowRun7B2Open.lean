import Uniform2754PairedLowRun7B2
namespace Alias29.PairLite.Tape.P1.Compact.Run7B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 7 8 result ≤ 40926278667237361655 * 16^7 := by decide +kernel
theorem at32 : opening 32 7 8 result ≤ 9868594418877929369 * 32^7 := by decide +kernel
theorem at64 : opening 64 7 8 result ≤ 2754030940138199445 * 64^7 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run7B2

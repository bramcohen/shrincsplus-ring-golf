import Uniform2754PairedLowRun13B2
namespace Alias29.PairLite.Tape.P1.Compact.Run13B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 13 8 result ≤ 8187193787793620884060 * 16^13 := by decide +kernel
theorem at32 : opening 32 13 8 result ≤ 1815098637025370928555 * 32^13 := by decide +kernel
theorem at64 : opening 64 13 8 result ≤ 477811877240823613519 * 64^13 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run13B2

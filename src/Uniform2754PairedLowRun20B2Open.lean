import Uniform2754PairedLowRun20B2
namespace Alias29.PairLite.Tape.P1.Compact.Run20B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 20 8 result ≤ 566437163820129619955500 * 16^20 := by decide +kernel
theorem at32 : opening 32 20 8 result ≤ 112941064988399826446073 * 32^20 := by decide +kernel
theorem at64 : opening 64 20 8 result ≤ 28800669652783350977961 * 64^20 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run20B2

import Uniform2754PairedLowRun14B2
namespace Alias29.PairLite.Tape.P1.Compact.Run14B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 14 8 result ≤ 16268503960072780838645 * 16^14 := by decide +kernel
theorem at32 : opening 32 14 8 result ≤ 3565191121716042243856 * 32^14 := by decide +kernel
theorem at64 : opening 64 14 8 result ≤ 933783594913294896225 * 64^14 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run14B2

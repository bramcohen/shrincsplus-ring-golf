import Uniform2754PairedLowRun17B2
namespace Alias29.PairLite.Tape.P1.Compact.Run17B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 17 8 result ≤ 106180550152374117735121 * 16^17 := by decide +kernel
theorem at32 : opening 32 17 8 result ≤ 22339635881544586560644 * 32^17 := by decide +kernel
theorem at64 : opening 64 17 8 result ≤ 5770657797253465656780 * 64^17 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run17B2

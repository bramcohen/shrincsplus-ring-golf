import Uniform2754PairedLowRun21B2
namespace Alias29.PairLite.Tape.P1.Compact.Run21B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 21 8 result ≤ 957931848783187779537242 * 16^21 := by decide +kernel
theorem at32 : opening 32 21 8 result ≤ 186880016633323913852995 * 32^21 := by decide +kernel
theorem at64 : opening 64 21 8 result ≤ 47439624163223409758640 * 64^21 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run21B2

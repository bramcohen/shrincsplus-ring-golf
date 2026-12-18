import Uniform2754PairedLowRun19B2
namespace Alias29.PairLite.Tape.P1.Compact.Run19B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 19 8 result ≤ 330007429150988624473691 * 16^19 := by decide +kernel
theorem at32 : opening 32 19 8 result ≤ 67107273569471554996336 * 32^19 := by decide +kernel
theorem at64 : opening 64 19 8 result ≤ 17187106248018010795218 * 64^19 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run19B2

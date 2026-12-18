import Uniform2754PairedLowRun12B2
namespace Alias29.PairLite.Tape.P1.Compact.Run12B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 12 8 result ≤ 3960792428557748586089 * 16^12 := by decide +kernel
theorem at32 : opening 32 12 8 result ≤ 888650420868822413780 * 32^12 := by decide +kernel
theorem at64 : opening 64 12 8 result ≤ 235369402269627438661 * 64^12 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run12B2

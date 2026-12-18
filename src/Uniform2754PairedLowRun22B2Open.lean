import Uniform2754PairedLowRun22B2
namespace Alias29.PairLite.Tape.P1.Compact.Run22B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 22 8 result ≤ 1599083399733989092328807 * 16^22 := by decide +kernel
theorem at32 : opening 32 22 8 result ≤ 304543444775922198376947 * 32^22 := by decide +kernel
theorem at64 : opening 64 22 8 result ≤ 76974485289885978483391 * 64^22 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run22B2
